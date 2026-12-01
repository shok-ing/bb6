// engine7 (engine6 + --slice: the base split across the GPUs, see make_engine7.py)
// engine6 (engine5 + --gpus N, see make_engine6.py)
// engine2: exact GPU counter engine (stage model of the six-state machine's counter).
//
// Stages B..B+G-1 on the GPU, B+G.. on the CPU. Base word W(B) fed once per period
// (4^B bounces). Each GPU kernel fuses F stages over tiles of TILE positions:
//   - codes 2-bit packed in registers, dead positions become 'none' (no compaction inside)
//   - per stage: thread permutation summary (one byte_perm per 4 codes), block scan,
//     warp-parallel decoupled look-back over permutations only, single-lane re-run
//   - after the last fused stage: survivors -> per-tile staging, tile-count scan, compaction
// Kernel group 0 reads the base directly (byte codes or folded walk bits) and appends its
// survivors for S slabs into one buffer; later groups then run once per S slabs.
// Codes: 0 = O0, 1 = O1, 2 = E, 3 = none.

#include <cstdio>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#define BB_FSEEK _fseeki64
#define BB_FTELL _ftelli64
#else
#include <unistd.h>
#define BB_FSEEK fseeko
#define BB_FTELL ftello
#endif
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <algorithm>
#include <cmath>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(1);} } while (0)

static const int THREADS = 256;
#ifndef PT_V
#define PT_V 128
#endif
static const int PT = PT_V;
static const int NW = PT / 16;
static const int TILE = THREADS * PT;
static const int MAXF = 16;
#ifndef MINBLOCKS
#define MINBLOCKS 3
#endif

__host__ __device__ inline void stage_rule(int s, int c, int &ns, int &o) {
  int x = s >> 1, y = s & 1;
  if (c == 2) { if (x) { ns = 2 + (1 - y); o = y ? 2 : 3; } else { ns = s; o = 2; } }
  else if (c == 0) { ns = s; o = y ? 1 : 0; }
  else if (c == 1) { ns = 2 * (1 - x) + y; o = x ? (y ? 1 : 0) : 3; }
  else { ns = s; o = 3; }
}

__constant__ uint16_t c_sel4[256];   // 4 codes -> byte_perm selector (new slot i <- old slot sel_i)
__constant__ uint16_t c_r4[1024];    // (state, 4 codes) -> out byte | exit << 8 | nout << 10

#define SEL_ID 0x3210u
#define SLOT_ID 0x03020100u
// selector form <-> slot word
__device__ __forceinline__ uint32_t slot2sel(uint32_t w) {
  return (w & 3) | ((w >> 4) & 0x30) | ((w >> 8) & 0x300) | ((w >> 12) & 0x3000);
}
__device__ __forceinline__ uint32_t sel_compose(uint32_t a, uint32_t b) {   // a then b, selector form
  return slot2sel(__byte_perm(a & 3 | ((a & 0x30) << 4) | ((a & 0x300) << 8) | ((a & 0x3000) << 12), 0, b));
}
__device__ __forceinline__ int sel_apply(uint32_t q, int s) {   // exit state of entry state s
  int r = 0;
#pragma unroll
  for (int j = 0; j < 4; j++) if (((q >> (4 * j)) & 3) == (uint32_t)s) r = j;
  return r;
}

struct BaseView {
  int mode;                 // 0 byte codes, 1 walk bits
  const uint8_t *codes;
  const uint32_t *bits;
  const uint32_t *head;     // the first HEADW words of the walk (a sliced base keeps them apart)
  long long half;
  long long period_len;
};
#define HEADW_MAX (1 << 20)
__constant__ long long c_headw;   // words held in BaseView::head (0: head unused)
__device__ __forceinline__ uint32_t bw(const BaseView &b, long long wi) {
  return wi < c_headw ? __ldg(&b.head[wi]) : __ldg(&b.bits[wi]);
}
__device__ __forceinline__ int walk_bit(const BaseView &b, long long g) {
  if (g >= 2 * b.half) g -= 2 * b.half;
  if (g < b.half) return (bw(b, g >> 5) >> (g & 31)) & 1;
  long long h = g - b.half;
  return 1 - ((bw(b, h >> 5) >> (h & 31)) & 1);
}
__device__ __forceinline__ uint32_t walk_bits32(const BaseView &b, long long g) {
  long long P2 = 2 * b.half;
  if (g >= P2) g -= P2;
  if (g + 32 <= b.half) {
    int sh = (int)(g & 31); long long wi = g >> 5;
    if (sh == 0) return bw(b, wi);
    uint64_t lo = bw(b, wi), hi = bw(b, wi + 1);
    return (uint32_t)(((hi << 32) | lo) >> sh);
  }
  if (g >= b.half && g + 32 <= P2) {
    long long h = g - b.half; int sh = (int)(h & 31); long long wi = h >> 5;
    uint64_t lo = bw(b, wi);
    uint64_t hi = ((wi + 1) * 32 < b.half) ? bw(b, wi + 1) : 0;
    return ~(uint32_t)(((hi << 32) | lo) >> sh);
  }
  uint32_t r = 0;
  for (int i = 0; i < 32; i++) r |= (uint32_t)walk_bit(b, g + i) << i;
  return r;
}
__device__ __forceinline__ uint32_t spread16(uint32_t x) {
  x &= 0xffff;
  x = (x | (x << 8)) & 0x00ff00ffu;
  x = (x | (x << 4)) & 0x0f0f0f0fu;
  x = (x | (x << 2)) & 0x33333333u;
  x = (x | (x << 1)) & 0x55555555u;
  return x;
}
__device__ __forceinline__ uint32_t pack4(uint32_t x) {
  x &= 0x03030303u;
  x = (x | (x >> 6)) & 0x000f000fu;
  x = (x | (x >> 12)) & 0xffu;
  return x;
}

struct KParams {
  int from_base;
  BaseView base;
  long long base_start;
  const uint8_t *in;
  long long n_in;                      // used when n_dev == nullptr
  const unsigned long long *n_dev;     // device-side input length (later groups)
  const uint32_t *in_packed;           // dense 2-bit packed input (fast-path back end)
  long long in_off;                    // first event of this launch within in_packed
  uint8_t *stage;                      // staging: tile t's survivors at stage[t*TILE]
  unsigned int *tile_cnt;
  int F;
  uint8_t *st;
  unsigned long long *status;          // F * maxTiles
  long long maxTiles;
  unsigned int *tile_counter;
  unsigned long long *out_total;       // F totals
};

__global__ void __launch_bounds__(THREADS, MINBLOCKS) fused_kernel(KParams P) {
  __shared__ uint16_t s_sel4[256];
  __shared__ uint16_t s_r4[1024];
  __shared__ uint32_t s_wsel[THREADS / 32];
  __shared__ uint32_t s_wpre[THREADS / 32];
  __shared__ unsigned int s_wcnt[THREADS / 32];
  __shared__ long long s_tile;
  __shared__ int s_in_state;

  const int tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
  const long long n_in = P.n_dev ? (long long)*P.n_dev : P.n_in;
  const long long numTiles = (n_in + TILE - 1) / TILE;
  if (tid == 0) s_tile = (long long)atomicAdd(P.tile_counter, 1u);
  for (int i = tid; i < 256; i += THREADS) s_sel4[i] = c_sel4[i];
  for (int i = tid; i < 1024; i += THREADS) s_r4[i] = c_r4[i];
  __syncthreads();
  const long long t = s_tile;
  if (t >= numTiles) return;
  const long long start = t * (long long)TILE;
  const int n = (int)min((long long)TILE, n_in - start);
  const int my0 = tid * PT;

  uint32_t r[NW];
#pragma unroll
  for (int q = 0; q < NW; q++) r[q] = 0xffffffffu;
  if (P.in_packed) {
    if (my0 < n) {
      const uint32_t *src = P.in_packed + ((P.in_off + start + my0) >> 4);
#pragma unroll
      for (int q = 0; q < NW; q++) r[q] = src[q];
      int valid = n - my0;
      for (int i = valid; i < PT; i++) r[i >> 4] |= 3u << (2 * (i & 15));
    }
  } else if (!P.from_base || P.base.mode == 0) {
    const uint8_t *g = P.from_base ? P.base.codes + P.base_start + start : P.in + start;
    if (my0 + PT <= n && ((((uintptr_t)(g + my0)) & 15) == 0)) {
      const uint4 *g4 = reinterpret_cast<const uint4 *>(g + my0);
#pragma unroll
      for (int q = 0; q < NW; q++) {
        uint4 a = g4[q];
        r[q] = pack4(a.x) | (pack4(a.y) << 8) | (pack4(a.z) << 16) | (pack4(a.w) << 24);
      }
    } else if (my0 < n) {
      for (int i = 0; i < PT; i++) {
        uint32_t c = (my0 + i < n) ? (uint32_t)(g[my0 + i] & 3) : 3u;
        uint32_t &rq = r[i >> 4];
        rq = (rq & ~(3u << (2 * (i & 15)))) | (c << (2 * (i & 15)));
      }
    }
  } else if (my0 < n) {
    long long g0 = P.base_start + start + my0;
    uint32_t bprev = walk_bits32(P.base, g0);
#pragma unroll
    for (int h = 0; h < PT / 32; h++) {
      uint32_t bnext = walk_bits32(P.base, g0 + 32 * (h + 1));
      uint32_t nb = (bprev >> 1) | (bnext << 31);
      uint32_t x = bprev ^ nb;
      r[2 * h] = spread16(nb) | (spread16(x) << 1);
      r[2 * h + 1] = spread16(nb >> 16) | (spread16(x >> 16) << 1);
      bprev = bnext;
    }
    int valid = n - my0;
    for (int i = valid; i < PT; i++) r[i >> 4] |= 3u << (2 * (i & 15));
  }

  for (int f = 0; f < P.F; f++) {
    // ---- thread summary: slot word, one byte_perm per 4 codes
    uint32_t w = SLOT_ID;
#pragma unroll
    for (int q = 0; q < NW; q++) {
#pragma unroll
      for (int k = 0; k < 4; k++) w = __byte_perm(w, 0, s_sel4[(r[q] >> (8 * k)) & 0xff]);
    }
    uint32_t qsel = slot2sel(w);
    uint32_t inc = qsel;
#pragma unroll
    for (int d = 1; d < 32; d <<= 1) { uint32_t o = __shfl_up_sync(0xffffffffu, inc, d); if (lane >= d) inc = sel_compose(o, inc); }
    uint32_t excl = __shfl_up_sync(0xffffffffu, inc, 1);
    if (lane == 0) excl = SEL_ID;
    if (lane == 31) s_wsel[warp] = inc;
    __syncthreads();
    if (warp == 0) {
      uint32_t vi = (lane < THREADS / 32) ? s_wsel[lane] : SEL_ID;
#pragma unroll
      for (int d = 1; d < THREADS / 32; d <<= 1) { uint32_t o = __shfl_up_sync(0xffffffffu, vi, d); if (lane >= d) vi = sel_compose(o, vi); }
      uint32_t ve = __shfl_up_sync(0xffffffffu, vi, 1);
      if (lane == 0) ve = SEL_ID;
      if (lane < THREADS / 32) s_wpre[lane] = ve;
      uint32_t agg = __shfl_sync(0xffffffffu, vi, THREADS / 32 - 1);
      volatile unsigned long long *stat = P.status + (long long)f * P.maxTiles;
      if (lane == 0 && t > 0) stat[t] = (1ULL << 62) | agg;
      int in_state = 0;
      if (t == 0) in_state = P.st[f];
      else {
        uint32_t acc = SEL_ID;
        long long top = t - 1;
        while (true) {
          long long j = top - lane;
          unsigned int fl = 1u; uint32_t lp = SEL_ID; int ist = 0;
          if (j >= 0) {
            unsigned long long wv;
            while (((wv = stat[j]) >> 62) == 0) __nanosleep(20);
            fl = (unsigned int)(wv >> 62);
            if (fl == 2u) ist = (int)(wv & 3); else lp = (uint32_t)(wv & 0xffff);
          }
          unsigned int m = __ballot_sync(0xffffffffu, fl == 2u);
          int k = m ? (__ffs(m) - 1) : 32;
          if (lane >= k) lp = SEL_ID;
          uint32_t rp = lp;
#pragma unroll
          for (int d = 1; d < 32; d <<= 1) {
            uint32_t o = __shfl_down_sync(0xffffffffu, rp, d);
            if (lane + d < 32) rp = sel_compose(o, rp);
          }
          acc = sel_compose(rp, acc);
          if (k < 32) {
            int sj = __shfl_sync(0xffffffffu, ist, k);
            in_state = sel_apply(acc, sj);
            break;
          }
          top -= 32;
        }
      }
      if (lane == 0) {
        int out_state = sel_apply(agg, in_state);
        stat[t] = (2ULL << 62) | (unsigned long long)out_state;
        if (t == numTiles - 1) P.st[f] = (uint8_t)out_state;
        s_in_state = in_state;
      }
    }
    __syncthreads();
    // ---- re-run from the actual entry state (in place)
    uint32_t pre = sel_compose(s_wpre[warp], excl);
    int e = sel_apply(pre, s_in_state);
    unsigned int cnt = 0;
#pragma unroll
    for (int q = 0; q < NW; q++) {
      uint32_t nw = 0;
#pragma unroll
      for (int k = 0; k < 4; k++) {
        uint32_t v = s_r4[e * 256 + ((r[q] >> (8 * k)) & 0xff)];
        nw |= (v & 0xff) << (8 * k); e = (v >> 8) & 3; cnt += v >> 10;
      }
      r[q] = nw;
    }
    unsigned int cw = __reduce_add_sync(0xffffffffu, cnt);
    if (lane == 0) atomicAdd(&P.out_total[f], (unsigned long long)cw);
    if (f == P.F - 1) {
      unsigned int ci = cnt;
#pragma unroll
      for (int d = 1; d < 32; d <<= 1) { unsigned int o = __shfl_up_sync(0xffffffffu, ci, d); if (lane >= d) ci += o; }
      if (lane == 31) s_wcnt[warp] = ci;
      __syncthreads();
      unsigned int wbase = 0, tot = 0;
      for (int w2 = 0; w2 < THREADS / 32; w2++) { unsigned int c2 = s_wcnt[w2]; if (w2 < warp) wbase += c2; tot += c2; }
      unsigned int off = wbase + ci - cnt;
      uint8_t *dst = P.stage + t * (long long)TILE;
#pragma unroll
      for (int q = 0; q < NW; q++) {
#pragma unroll
        for (int i = 0; i < 16; i++) { uint32_t c = (r[q] >> (2 * i)) & 3; if (c != 3) dst[off++] = (uint8_t)c; }
      }
      if (tid == 0) P.tile_cnt[t] = tot;
    }
  }
}

// exclusive scan of tile counts; appends to *append (device running length)
__global__ void scan_kernel(const unsigned int *cnt, unsigned long long *off, const unsigned long long *n_in_dev,
                            long long n_in_host, unsigned long long *append, unsigned long long *last_total) {
  __shared__ unsigned long long s_part[1024];
  const long long n_in = n_in_dev ? (long long)*n_in_dev : n_in_host;
  const long long numTiles = (n_in + TILE - 1) / TILE;
  const int tid = threadIdx.x, nt = blockDim.x;
  long long per = (numTiles + nt - 1) / nt;
  long long a = tid * per, b = min(numTiles, a + per);
  unsigned long long sum = 0;
  for (long long i = a; i < b; i++) sum += cnt[i];
  s_part[tid] = sum;
  __syncthreads();
  if (tid == 0) {
    unsigned long long run = *append;
    for (int i = 0; i < nt; i++) { unsigned long long v = s_part[i]; s_part[i] = run; run += v; }
    *last_total = run - *append;
  }
  __syncthreads();
  unsigned long long run = s_part[tid];
  for (long long i = a; i < b; i++) { off[i] = run; run += cnt[i]; }
  __syncthreads();
  if (tid == 0) *append += *last_total;
}
__global__ void compact_kernel(const uint8_t *stage, const unsigned int *tile_cnt, const unsigned long long *tile_off,
                               uint8_t *out, const unsigned long long *n_in_dev, long long n_in_host) {
  const long long n_in = n_in_dev ? (long long)*n_in_dev : n_in_host;
  const long long numTiles = (n_in + TILE - 1) / TILE;
  long long t = blockIdx.x;
  if (t >= numTiles) return;
  unsigned int c = tile_cnt[t];
  unsigned long long o = tile_off[t];
  const uint8_t *src = stage + t * (long long)TILE;
  for (unsigned int i = threadIdx.x; i < c; i += blockDim.x) out[o + i] = src[i];
}

// ================================================================ bit-sliced front end, v2
// One thread walks one long tile (GT base positions) sequentially. A word holds 32 consecutive
// positions as three masks (E, O1, O0). One counter stage with known entry state (x, y):
//   X = x before each position = x_in XOR prefix-parity(O1)
//   G = E & X                   (evens arriving while x = 1 toggle y)
//   Y = y before each position = y_in XOR prefix-parity(G)
//   E' = E & (~X | Y);  pass = O0 | (O1 & X);  O1' = pass & Y;  O0' = pass & ~Y
// The whole action of a tile on the NEXT stage's state is three bits (p, q0, e):
//   x' = x ^ p,  y' = y ^ q0 ^ (x & e)
// with p = parity(#O1), q0 = parity(#E arriving while x = 1, if x started at 0), e = parity(#E).
// Those bits depend only on the period index mod 4^k (k = stage offset above the base), so they
// are computed once ("summary" mode) and stored; the entry state of every tile then follows from
// a prefix scan on the host, as bit planes. Survivors go to a fixed-capacity slot per tile (two
// bit planes L, H per 32 codes; code = 2H + L; padded with "none" = 3), so no counts, offsets or
// atomics are needed.
__device__ __forceinline__ uint32_t pfx32(uint32_t m) {   // inclusive prefix xor
  m ^= m << 1; m ^= m << 2; m ^= m << 4; m ^= m << 8; m ^= m << 16; return m;
}
struct F2Params {
  BaseView base; long long base_start; long long n;   // positions covered by this launch
  int GT, k;                   // tile length in positions; number of bit-sliced stages
  int write, want_sum;         // write survivors to slots / compute the summary of stage k
  const uint32_t *xpl, *ypl;   // entry-state bit planes: stage d, tile t -> bit t of plane d
  long long Wt;                // 32-bit words per plane
  long long t0;                // global tile index of the launch's first tile
  uint32_t *dense; int capp;   // slotted output: capp word pairs (L, H bit planes of 32 codes) per tile
  unsigned int *bad;           // count of tiles whose exit states differ from the next tile's entry states
  uint8_t *sum;                // per tile: p | q0 << 1 | e << 2 of stage k
  uint8_t *st;                 // device stage states, written by the last tile (nullable)
  unsigned long long *vsum;    // total outputs of the k stages (nullable)
  unsigned int *maxcnt;        // largest per-tile survivor count seen
  long long numTiles;
};
// sequential reader of walk bits for one tile: 128-bit loads when the tile lies in one half
struct BitReader {
  const uint32_t *bits; long long idx; uint4 buf; int sh; uint32_t comp; uint32_t w0;
#ifdef TRANSPOSE_TEST
  // timing experiment: tile-transposed layout (word j of the 32 tiles of a warp are adjacent)
  const uint32_t *tb; long long tj;
  __device__ __forceinline__ uint32_t next_word() { return __ldg(tb + 32 * (tj++)); }
  __device__ __forceinline__ void init_t(const uint32_t *b, long long tileWords, long long t, uint32_t c) {
    tb = b + (t / 32) * 32 * tileWords + (t & 31); tj = 0; comp = c; sh = 0; w0 = next_word();
  }
#else
  __device__ __forceinline__ uint32_t next_word() {
    if ((idx & 3) == 0) buf = __ldg(reinterpret_cast<const uint4 *>(bits + idx));
    int k = (int)(idx & 3); idx++;
    return k == 0 ? buf.x : (k == 1 ? buf.y : (k == 2 ? buf.z : buf.w));
  }
#endif
  __device__ __forceinline__ void init(const uint32_t *b, long long h, uint32_t c) {
    bits = b; comp = c; sh = (int)(h & 31); idx = h >> 5;
    if (idx & 3) buf = __ldg(reinterpret_cast<const uint4 *>(bits + (idx & ~3LL)));
    w0 = next_word();
  }
  __device__ __forceinline__ uint32_t next32() {       // next 32 walk bits
    uint32_t w1 = next_word();
    uint32_t r = sh ? ((w0 >> sh) | (w1 << (32 - sh))) : w0;
    w0 = w1;
    return r ^ comp;
  }
};
template <int K> __global__ void __launch_bounds__(256, 4) bs_front2(F2Params P) {
  const long long t = (long long)blockIdx.x * blockDim.x + threadIdx.x;
  if (t >= P.numTiles) return;
  const long long p0 = t * (long long)P.GT;
  const int len = (int)min((long long)P.GT, P.n - p0);
  const int k = K;                           // stages are unrolled; each keeps its state in two registers
  const long long tg = P.t0 + t;
  uint32_t cx[K > 0 ? K : 1], cy[K > 0 ? K : 1];   // state bits replicated over the word (0 or ~0)
#pragma unroll
  for (int d = 0; d < K; d++) {
    cx[d] = 0u - ((P.xpl[(long long)d * P.Wt + (tg >> 5)] >> (tg & 31)) & 1u);
    cy[d] = 0u - ((P.ypl[(long long)d * P.Wt + (tg >> 5)] >> (tg & 31)) & 1u);
  }
  const bool wr = P.write != 0, ws = P.want_sum != 0;
  const int capp = P.capp;
  uint32_t *dst = P.dense + 2 * t * (long long)capp;
  int nacc = 0, outp = 0;
  uint64_t accL = 0, accH = 0; uint32_t cnt = 0; unsigned long long vs = 0;
  uint32_t sp = 0, sq = 0, se = 0;          // summary of stage k, x hypothesized 0 at tile entry
  const long long g0 = P.base_start + p0;
  // fast reader when the tile and its lookahead stay inside one half of the period walk
  const long long half = P.base.half;
  const bool in1 = g0 + len + 64 <= half, in2 = g0 >= half && g0 + len + 64 <= 2 * half;
  const bool fastrd = in1 || in2;
  BitReader R;
  uint32_t b0;
#ifdef TRANSPOSE_TEST
  if (fastrd) { R.init_t(P.base.bits, P.GT / 32, tg % ((half / P.GT / 32 - 1) * 32), in1 ? 0u : 0xffffffffu); b0 = R.next32(); }
#else
  if (fastrd) { R.init(P.base.bits, in1 ? g0 : g0 - half, in1 ? 0u : 0xffffffffu); b0 = R.next32(); }
#endif
  else b0 = walk_bits32(P.base, g0);
  for (int pos = 0; pos < len; pos += 32) {
    uint32_t b1 = fastrd ? R.next32() : walk_bits32(P.base, g0 + pos + 32);
    uint32_t bn = (b0 >> 1) | (b1 << 31);
    uint32_t E = b0 & ~bn, O1 = b0 & bn, O0 = ~b0 & ~bn;
    int valid = len - pos;
    if (valid < 32) { uint32_t m = (1u << valid) - 1; E &= m; O1 &= m; O0 &= m; }
    uint32_t vw = 0;
#pragma unroll
    for (int d = 0; d < K; d++) {
      uint32_t px = pfx32(O1);
      uint32_t X = (px << 1) ^ cx[d];
      cx[d] = (uint32_t)((int32_t)(px ^ cx[d]) >> 31);
      uint32_t Gm = E & X;
      uint32_t py = pfx32(Gm);
      uint32_t Y = (py << 1) ^ cy[d];
      cy[d] = (uint32_t)((int32_t)(py ^ cy[d]) >> 31);
      uint32_t pass = O0 | (O1 & X);
      E = E & (~X | Y);
      O1 = pass & Y;
      O0 = pass & ~Y;
      vw += __popc(E | O1 | O0);
    }
    vs += vw;
    uint32_t m = E | O1 | O0;
    const int nb = __popc(m);
    cnt += nb;
    if (ws) {
      uint32_t px = pfx32(O1);
      uint32_t Xh = (px << 1) ^ (0u - sp);
      sq ^= (uint32_t)__popc(E & Xh) & 1u; se ^= (uint32_t)__popc(E) & 1u; sp ^= px >> 31;
    }
    if (wr) {
      // branch-free compress of the E and O1 bits of the surviving positions (Hacker's Delight 7-4)
      uint32_t mk = ~m << 1, mm = m, xe = E, xo = O1;
#pragma unroll
      for (int i = 0; i < 5; i++) {
        uint32_t mp = mk ^ (mk << 1); mp ^= mp << 2; mp ^= mp << 4; mp ^= mp << 8; mp ^= mp << 16;
        uint32_t mv = mp & mm;
        mm = (mm ^ mv) | (mv >> (1 << i));
        uint32_t t1 = xe & mv; xe = (xe ^ t1) | (t1 >> (1 << i));
        uint32_t t2 = xo & mv; xo = (xo ^ t2) | (t2 >> (1 << i));
        mk &= ~mp;
      }
      accL |= (uint64_t)xo << nacc; accH |= (uint64_t)xe << nacc; nacc += nb;
      if (nacc >= 32) {
        if (outp < capp) { dst[2 * outp] = (uint32_t)accL; dst[2 * outp + 1] = (uint32_t)accH; }
        outp++; accL >>= 32; accH >>= 32; nacc -= 32;
      }
    }
    b0 = b1;
  }
  if (wr) {
    if (nacc) { uint32_t fill = ~0u << nacc; if (outp < capp) { dst[2 * outp] = (uint32_t)accL | fill; dst[2 * outp + 1] = (uint32_t)accH | fill; } outp++; }
    for (int w = outp; w < capp; w++) { dst[2 * w] = 0xffffffffu; dst[2 * w + 1] = 0xffffffffu; }   // pad the slot with "none"
  }
  uint32_t xs = 0, ys = 0;
#pragma unroll
  for (int d = 0; d < K; d++) { xs |= (cx[d] & 1u) << d; ys |= (cy[d] & 1u) << d; }
  atomicMax(P.maxcnt, cnt);                   // cnt > 32 * capp would be an overflow: the host checks
  // self-check: this tile's exit states must be the next tile's entry states (bit T of a plane
  // holds the state after the period's last tile)
  {
    uint32_t nx = 0, ny = 0; const long long tn = tg + 1;
    for (int d = 0; d < k; d++) {
      nx |= ((P.xpl[(long long)d * P.Wt + (tn >> 5)] >> (tn & 31)) & 1u) << d;
      ny |= ((P.ypl[(long long)d * P.Wt + (tn >> 5)] >> (tn & 31)) & 1u) << d;
    }
    if (nx != xs || ny != ys) atomicAdd(P.bad, 1u);
  }
  if (ws) P.sum[t] = (uint8_t)(sp | (sq << 1) | (se << 2));
  if (P.st && t == P.numTiles - 1) for (int d = 0; d < k; d++) P.st[d] = (uint8_t)((((xs >> d) & 1) << 1) | ((ys >> d) & 1));
  if (P.vsum) atomicAdd(P.vsum, vs);
}

// ================================================================ bit-sliced fused scan kernel
// Same job as fused_kernel (F stages over one 32768-position tile, entry states unknown), but the
// events are three bit masks per 32 positions and a stage is a handful of register operations:
// no tables, no shared-memory lookups. The action of any stretch of events on a stage's state is
// the affine map m = p | q << 1 | e << 2:  x' = x ^ p,  y' = y ^ q ^ (x & e).
// Per stage: each thread summarizes its positions as such a map, a warp/block scan and the
// tile look-back give its entry state, and a second pass produces the stage's outputs.
// Input: the slotted survivor stream of the front end as bit-plane pairs (L, H per 32 codes,
// code = 2H + L, 3 = none), or the folded base walk directly.
#ifndef BS_T
#define BS_T 128
#endif
static const int BSW = TILE / BS_T / 32;      // 32-position words per thread
__device__ __forceinline__ uint32_t aff_compose(uint32_t a, uint32_t b) {   // a then b
  return ((a ^ b) & 5u) | ((((a >> 1) ^ (b >> 1) ^ (a & (b >> 2))) & 1u) << 1);
}
__device__ __forceinline__ int aff_apply(uint32_t m, int s) {
  int x = s >> 1, y = s & 1;
  return ((x ^ (int)(m & 1)) << 1) | (y ^ (int)((m >> 1) & 1) ^ (x & (int)((m >> 2) & 1)));
}
__global__ void __launch_bounds__(BS_T, MINBLOCKS) fused_bs(KParams P) {
  __shared__ uint32_t s_wagg[BS_T / 32];
  __shared__ uint32_t s_wpre[BS_T / 32];
  __shared__ unsigned int s_wcnt[BS_T / 32];
  __shared__ long long s_tile;
  __shared__ int s_in_state;

  const int tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
  const int PTB = 32 * BSW;
  const long long n_in = P.n_dev ? (long long)*P.n_dev : P.n_in;
  const long long numTiles = (n_in + TILE - 1) / TILE;
  if (tid == 0) s_tile = (long long)atomicAdd(P.tile_counter, 1u);
  __syncthreads();
  const long long t = s_tile;
  if (t >= numTiles) return;
  const long long start = t * (long long)TILE;
  const int n = (int)min((long long)TILE, n_in - start);
  const int my0 = tid * PTB;

  uint32_t E[BSW], O1[BSW], O0[BSW];
#pragma unroll
  for (int q = 0; q < BSW; q++) { E[q] = 0; O1[q] = 0; O0[q] = 0; }
  if (my0 < n) {
    if (P.in_packed) {
      const uint4 *src = reinterpret_cast<const uint4 *>(P.in_packed + 2 * ((P.in_off + start + my0) >> 5));
#pragma unroll
      for (int q = 0; q < BSW; q += 2) {
        uint4 a = __ldg(src + (q >> 1));          // L0 H0 L1 H1
        E[q] = a.y & ~a.x; O1[q] = ~a.y & a.x; O0[q] = ~a.y & ~a.x;
        E[q + 1] = a.w & ~a.z; O1[q + 1] = ~a.w & a.z; O0[q + 1] = ~a.w & ~a.z;
      }
    } else {
      const long long g0 = P.base_start + start + my0;
      uint32_t b0 = walk_bits32(P.base, g0);
#pragma unroll
      for (int q = 0; q < BSW; q++) {
        uint32_t b1 = walk_bits32(P.base, g0 + 32 * (q + 1));
        uint32_t bn = (b0 >> 1) | (b1 << 31);
        E[q] = b0 & ~bn; O1[q] = b0 & bn; O0[q] = ~b0 & ~bn;
        b0 = b1;
      }
    }
    const int valid = n - my0;
    if (valid < PTB) {
#pragma unroll
      for (int q = 0; q < BSW; q++) {
        int v = valid - 32 * q;
        uint32_t m = v >= 32 ? 0xffffffffu : (v <= 0 ? 0u : ((1u << v) - 1));
        E[q] &= m; O1[q] &= m; O0[q] &= m;
      }
    }
  }

  for (int f = 0; f < P.F; f++) {
    // ---- thread summary (x hypothesized 0 at the thread's first position)
    uint32_t px[BSW];
    uint32_t sp = 0, sq = 0, se = 0;
#pragma unroll
    for (int q = 0; q < BSW; q++) {
      uint32_t pq = pfx32(O1[q]);
      px[q] = pq;
      uint32_t Xh = (pq << 1) ^ (0u - sp);
      sq ^= (uint32_t)__popc(E[q] & Xh); se ^= (uint32_t)__popc(E[q]); sp ^= pq >> 31;
    }
    uint32_t inc = sp | ((sq & 1u) << 1) | ((se & 1u) << 2);
#pragma unroll
    for (int d = 1; d < 32; d <<= 1) { uint32_t o = __shfl_up_sync(0xffffffffu, inc, d); if (lane >= d) inc = aff_compose(o, inc); }
    uint32_t excl = __shfl_up_sync(0xffffffffu, inc, 1);
    if (lane == 0) excl = 0;
    if (lane == 31) s_wagg[warp] = inc;
    __syncthreads();
    if (warp == 0) {
      uint32_t vi = (lane < BS_T / 32) ? s_wagg[lane] : 0u;
#pragma unroll
      for (int d = 1; d < BS_T / 32; d <<= 1) { uint32_t o = __shfl_up_sync(0xffffffffu, vi, d); if (lane >= d) vi = aff_compose(o, vi); }
      uint32_t ve = __shfl_up_sync(0xffffffffu, vi, 1);
      if (lane == 0) ve = 0;
      if (lane < BS_T / 32) s_wpre[lane] = ve;
      uint32_t agg = __shfl_sync(0xffffffffu, vi, BS_T / 32 - 1);
      volatile unsigned long long *stat = P.status + (long long)f * P.maxTiles;
      if (lane == 0 && t > 0) stat[t] = (1ULL << 62) | agg;
      int in_state = 0;
      if (t == 0) in_state = P.st[f];
      else {
        uint32_t acc = 0;
        long long top = t - 1;
        while (true) {
          long long j = top - lane;
          unsigned int fl = 1u; uint32_t lp = 0; int ist = 0;
          if (j >= 0) {
            unsigned long long wv;
            while (((wv = stat[j]) >> 62) == 0) __nanosleep(20);
            fl = (unsigned int)(wv >> 62);
            if (fl == 2u) ist = (int)(wv & 3); else lp = (uint32_t)(wv & 7);
          }
          unsigned int m = __ballot_sync(0xffffffffu, fl == 2u);
          int k = m ? (__ffs(m) - 1) : 32;
          if (lane >= k) lp = 0;
          uint32_t rp = lp;
#pragma unroll
          for (int d = 1; d < 32; d <<= 1) {
            uint32_t o = __shfl_down_sync(0xffffffffu, rp, d);
            if (lane + d < 32) rp = aff_compose(o, rp);
          }
          acc = aff_compose(rp, acc);
          if (k < 32) {
            int sj = __shfl_sync(0xffffffffu, ist, k);
            in_state = aff_apply(acc, sj);
            break;
          }
          top -= 32;
        }
      }
      if (lane == 0) {
        int out_state = aff_apply(agg, in_state);
        stat[t] = (2ULL << 62) | (unsigned long long)out_state;
        if (t == numTiles - 1) P.st[f] = (uint8_t)out_state;
        s_in_state = in_state;
      }
    }
    __syncthreads();
    // ---- outputs from the actual entry state (in place)
    const int e0 = aff_apply(aff_compose(s_wpre[warp], excl), s_in_state);
    uint32_t x = (uint32_t)(e0 >> 1), y = (uint32_t)(e0 & 1);
    unsigned int cnt = 0;
#pragma unroll
    for (int q = 0; q < BSW; q++) {
      uint32_t X = (px[q] << 1) ^ (0u - x);
      uint32_t Gm = E[q] & X;
      uint32_t py = pfx32(Gm);
      uint32_t Y = (py << 1) ^ (0u - y);
      uint32_t pass = O0[q] | (O1[q] & X);
      E[q] = E[q] & (~X | Y);
      O1[q] = pass & Y;
      O0[q] = pass & ~Y;
      x ^= px[q] >> 31; y ^= py >> 31;
      cnt += __popc(E[q] | O1[q] | O0[q]);
    }
    unsigned int cw = __reduce_add_sync(0xffffffffu, cnt);
    if (lane == 0) atomicAdd(&P.out_total[f], (unsigned long long)cw);
    if (f == P.F - 1) {
      unsigned int ci = cnt;
#pragma unroll
      for (int d = 1; d < 32; d <<= 1) { unsigned int o = __shfl_up_sync(0xffffffffu, ci, d); if (lane >= d) ci += o; }
      if (lane == 31) s_wcnt[warp] = ci;
      __syncthreads();
      unsigned int wbase = 0, tot = 0;
      for (int w2 = 0; w2 < BS_T / 32; w2++) { unsigned int c2 = s_wcnt[w2]; if (w2 < warp) wbase += c2; tot += c2; }
      unsigned int off = wbase + ci - cnt;
      uint8_t *dst = P.stage + t * (long long)TILE;
#pragma unroll
      for (int q = 0; q < BSW; q++) {
        uint32_t m = E[q] | O1[q] | O0[q];
        while (m) {
          int i = __ffs(m) - 1; m &= m - 1;
          dst[off++] = (uint8_t)((((E[q] >> i) & 1) << 1) | ((O1[q] >> i) & 1));
        }
      }
      if (tid == 0) P.tile_cnt[t] = tot;
    }
  }
}

// ---------------------------------------------------------------- host side of the front end
static inline uint64_t pfx64(uint64_t m) { m ^= m << 1; m ^= m << 2; m ^= m << 4; m ^= m << 8; m ^= m << 16; m ^= m << 32; return m; }
// Entry state of every tile for one stage, from the tile summaries (bit planes p, q0, e) and the
// stage's state s0 = 2x + y at the start of the period. Returns the state after the last tile.
// Bits at and beyond the tile count are zero in the summaries, so bit T of X / Y is that state too.
static int scan_planes(const uint64_t *Pp, const uint64_t *Qp, const uint64_t *Ep, long long W, int s0, uint64_t *X, uint64_t *Y) {
  uint64_t cx = (s0 & 2) ? ~0ULL : 0ULL, cy = (s0 & 1) ? ~0ULL : 0ULL;
  for (long long w = 0; w < W; w++) {
    uint64_t pi = pfx64(Pp[w]);
    uint64_t x = (pi << 1) ^ cx; if (pi >> 63) cx = ~cx;
    uint64_t di = pfx64(Qp[w] ^ (x & Ep[w]));
    uint64_t y = (di << 1) ^ cy; if (di >> 63) cy = ~cy;
    if (X) { X[w] = x; Y[w] = y; }
  }
  return (int)(((cx & 1) << 1) | (cy & 1));
}
static inline int apply_tot(int s, uint8_t v) {       // v = p | q0 << 1 | e << 2
  int x = s >> 1, y = s & 1;
  return ((x ^ (v & 1)) << 1) | (y ^ ((v >> 1) & 1) ^ (x & ((v >> 2) & 1)));
}
// one file per table level: header {magic, B, GT, T, k}, then 4^k rows of 3 planes of W64 words
static const long long LEVEL_MAGIC = 0x34454E4947364242LL;
static bool load_level(const std::string &fn, long long B, long long GT, long long T, int k, std::vector<uint64_t> &v, size_t n) {
  FILE *f = fopen(fn.c_str(), "rb");
  if (!f) return false;
  long long hdr[5]; bool ok = fread(hdr, 8, 5, f) == 5 && hdr[0] == LEVEL_MAGIC && hdr[1] == B && hdr[2] == GT && hdr[3] == T && hdr[4] == k;
  if (ok) {
    v.resize(n);
    size_t done = 0;
    while (done < n) { size_t c = std::min(n - done, (size_t)1 << 25); if (fread(v.data() + done, 8, c, f) != c) break; done += c; }
    ok = done == n;
    if (!ok) v.clear();
  }
  fclose(f);
  return ok;
}
static void save_level(const std::string &fn, long long B, long long GT, long long T, int k, const std::vector<uint64_t> &v) {
  std::string tmp = fn + ".tmp";
  FILE *f = fopen(tmp.c_str(), "wb");
  if (!f) { fprintf(stderr, "cannot write %s\n", tmp.c_str()); return; }
  long long hdr[5] = {LEVEL_MAGIC, B, GT, T, k}; fwrite(hdr, 8, 5, f);
  size_t done = 0, n = v.size();
  while (done < n) { size_t c = std::min(n - done, (size_t)1 << 25); if (fwrite(v.data() + done, 8, c, f) != c) break; done += c; }
  fclose(f);
  if (done == n) { remove(fn.c_str()); rename(tmp.c_str(), fn.c_str()); }
  else fprintf(stderr, "short write on %s\n", tmp.c_str());
}

// ---------------------------------------------------------------- CPU upper stages
struct Upper {
  std::vector<uint8_t> up;
  int frontier = 0;
  long long visits = 0, V = 0;
  // clock-identity counters for a cut at relative stage index cutrel (absolute stage clock_cut):
  // V_lo = entries into stages below the cut, H_clock = signals passing the last stage below it
  int cutrel = 1 << 30;
  long long V_lo = 0, H_clock = 0;
  int top() const { for (int i = (int)up.size() - 1; i >= 0; i--) if (up[i] != 2) return i + 1; return 0; }
  void process(const uint8_t *codes, long long m) {
    const int nup = (int)up.size();
    for (long long i = 0; i < m; i++) {
      int c = codes[i], j = 0;
      while (true) {
        if (j >= nup) { visits++; break; }
        int s = up[j], x = s >> 1, y = s & 1;
        V++;
        if (j < cutrel) V_lo++;
        if (j == cutrel - 1) {
          // passes the cut stage unless it stops here
          bool stops = (c == 2 && x && !y) || (c == 1 && !x);
          if (!stops) H_clock++;
        }
        E[j]++;
        if (c == 2) {
          if (x) { up[j] = (uint8_t)(2 + (1 - y)); if (!y) { if (j + 1 > frontier) frontier = j + 1; break; } }
          Ps[j]++; j++;
        } else if (c == 0) {
          c = y ? 1 : 0;
          if (s == 2 && c == 0 && j >= frontier) {
            // escapes through fresh stages j+1..nup-1: count their entries below the cut
            if (j + 1 < cutrel) { V_lo += cutrel - (j + 1); if (j + 1 <= cutrel - 1) H_clock++; }
            Ps[j]++; dE[j + 1]++; dE[nup]--; dP[j + 1]++; dP[nup]--;
            j = nup; continue;
          }
          Ps[j]++; j++;
        } else {
          up[j] = (uint8_t)((1 - x) * 2 + y);
          if (j + 1 > frontier) frontier = j + 1;
          if (!x) break;
          c = y ? 1 : 0;
          Ps[j]++; j++;
        }
      }
    }
  }
  // per-stage entry / pass counts (this run): E[j] signals entering CPU stage j, P[j] passing it
  std::vector<long long> E, Ps, dE, dP;
  void init_counts() { size_t n = up.size() + 1; E.assign(n, 0); Ps.assign(n, 0); dE.assign(n, 0); dP.assign(n, 0); }
  void totals(std::vector<long long> &Et, std::vector<long long> &Pt) const {
    size_t n = up.size(); Et.assign(n, 0); Pt.assign(n, 0); long long re = 0, rp = 0;
    for (size_t j = 0; j < n; j++) { re += dE[j]; rp += dP[j]; Et[j] = E[j] + re; Pt[j] = Ps[j] + rp; }
  }
};

// first tail pair (stage index) after v tail visits: exact schedule from the standalone tail
// simulator (research/tail_schedule.json): 165 until v=101, then 164@102, 163@105, 162@110,
// 161@111, and from there one less at every v = 2 or 3 (mod 9).
static int tail_boundary(long long v) {
  if (v <= 101) return 165;
  if (v <= 104) return 164;
  if (v <= 109) return 163;
  if (v == 110) return 162;
  int b = 161;
  for (long long u = 112; u <= v; u++) if (u % 9 == 2 || u % 9 == 3) b--;
  return b;
}
// state file, line 1: B nstates next_period visits V_gpu_upper V_cpu_lo H_clock clock_cut
//  V_gpu_upper = entries into GPU stages B+1.. and into the first CPU stage (not stage B itself:
//  stage B receives 3^B events per period, and stages < B a closed-form count per period)
static long long g_Vgpu = 0, g_Vcpu_lo = 0, g_H = 0; static int g_clock_cut = 140, g_cpu_first = 0;
static std::vector<long long> g_E, g_P;   // cumulative per-stage entry/pass counts of the CPU stages
static void write_state(const std::string &fn, int B, const std::vector<uint8_t> &all, long long next_period, long long visits) {
  std::string tmp = fn + ".tmp";
  FILE *f = fopen(tmp.c_str(), "w");
  fprintf(f, "%d %d %lld %lld %lld %lld %lld %d\n", B, (int)all.size(), next_period, visits, g_Vgpu, g_Vcpu_lo, g_H, g_clock_cut);
  for (size_t i = 0; i < all.size(); i++) fprintf(f, "%d ", all[i]);
  fprintf(f, "\nE %d %d", g_cpu_first, (int)g_E.size());
  for (size_t i = 0; i < g_E.size(); i++) fprintf(f, " %lld", g_E[i]);
  fprintf(f, "\nP %d %d", g_cpu_first, (int)g_P.size());
  for (size_t i = 0; i < g_P.size(); i++) fprintf(f, " %lld", g_P[i]);
  fprintf(f, "\n"); fclose(f);
  remove(fn.c_str()); rename(tmp.c_str(), fn.c_str());
}

// capture: convert the final event stream of one period of W(k) into the folded level walk
struct WalkWriter {
  long long half = 0, step = 0, mismatches = 0, events = 0;
  int lvl = 0;
  std::vector<uint64_t> P;
  void init(long long h) { half = h; P.assign((size_t)(h / 64 + 2), 0ULL); }
  inline void put(int b) {
    if (step < half) { if (b) P[step >> 6] |= 1ULL << (step & 63); }
    else { long long h = step - half; int pb = (int)((P[h >> 6] >> (h & 63)) & 1); mismatches += (b != 1 - pb); }
    step++;
  }
  void feed(const uint8_t *c, long long m) {
    for (long long i = 0; i < m; i++) {
      int code = c[i];
      if (lvl == 0 && code != 0) { put(0); lvl = 1; }
      put(lvl);
      if (code == 2) lvl = 0;
    }
    events += m;
  }
};

static uint32_t sel_compose_h(uint32_t a, uint32_t b) {
  uint32_t r = 0;
  for (int i = 0; i < 4; i++) { uint32_t bi = (b >> (4 * i)) & 3; r |= ((a >> (4 * bi)) & 3) << (4 * i); }
  return r;
}
static void build_tables_host() {
  const uint32_t SEL1[4] = {0x3210u, 0x1032u, 0x2310u, 0x3210u};
  uint16_t sel4[256], r4[1024];
  for (int b = 0; b < 256; b++) {
    uint32_t q = 0x3210u;
    for (int i = 0; i < 4; i++) q = sel_compose_h(q, SEL1[(b >> (2 * i)) & 3]);
    sel4[b] = (uint16_t)q;
    for (int e0 = 0; e0 < 4; e0++) {
      int e = e0; uint32_t ob = 0, no = 0;
      for (int i = 0; i < 4; i++) { int c = (b >> (2 * i)) & 3, ns, o; stage_rule(e, c, ns, o); ob |= (uint32_t)o << (2 * i); no += (o != 3); e = ns; }
      r4[e0 * 256 + b] = (uint16_t)(ob | (e << 8) | (no << 10));
    }
  }
  CK(cudaMemcpyToSymbol(c_sel4, sel4, sizeof(sel4))); CK(cudaMemcpyToSymbol(c_r4, r4, sizeof(r4)));
}

// words [w0, w1) of a walk file into device memory (zero past the end of the file)
static void load_words(const std::string &fn, long long w0, long long w1, uint32_t *dst) {
  FILE *f = fopen(fn.c_str(), "rb");
  if (!f) { fprintf(stderr, "cannot open %s\n", fn.c_str()); exit(1); }
  BB_FSEEK(f, 0, SEEK_END); const long long sz = (long long)BB_FTELL(f);
  CK(cudaMemset(dst, 0, (size_t)(w1 - w0) * 4));
  const long long b0 = w0 * 4, b1 = std::min(w1 * 4, sz);
  const size_t CHB = (size_t)1 << 28;
  uint8_t *buf = nullptr; CK(cudaMallocHost((void **)&buf, CHB));
  BB_FSEEK(f, b0, SEEK_SET);
  for (long long o = b0; o < b1; ) {
    size_t n = (size_t)std::min((long long)CHB, b1 - o);
    if (fread(buf, 1, n, f) != n) { fprintf(stderr, "short read in %s\n", fn.c_str()); exit(1); }
    CK(cudaMemcpy((uint8_t *)dst + (o - b0), buf, n, cudaMemcpyHostToDevice));
    o += (long long)n;
  }
  CK(cudaFreeHost(buf)); fclose(f);
}
static long long file_size(const std::string &fn) {
  FILE *f = fopen(fn.c_str(), "rb");
  if (!f) { fprintf(stderr, "cannot open %s\n", fn.c_str()); exit(1); }
  BB_FSEEK(f, 0, SEEK_END); const long long sz = (long long)BB_FTELL(f); fclose(f);
  return sz;
}
static std::vector<uint8_t> read_file(const std::string &fn) {
  FILE *f = fopen(fn.c_str(), "rb"); if (!f) { fprintf(stderr, "cannot open %s\n", fn.c_str()); exit(1); }
  BB_FSEEK(f, 0, SEEK_END); long long sz = (long long)BB_FTELL(f); BB_FSEEK(f, 0, SEEK_SET);
  std::vector<uint8_t> v(sz); size_t r = fread(v.data(), 1, sz, f); fclose(f);
  if ((long long)r != sz) { fprintf(stderr, "short read\n"); exit(1); }
  return v;
}

struct Group {   // one fused kernel group with its buffers
  int g0, f, bs = 0;
  long long maxIn;
  unsigned long long *status; unsigned int *tc; unsigned long long *tot;
  uint8_t *stage; unsigned int *tcnt; unsigned long long *toff, *lastTot;
  long long maxTiles() const { return (maxIn + TILE - 1) / TILE; }
};
static Group make_group(int g0, int f, long long maxIn) {
  Group g; g.g0 = g0; g.f = f; g.maxIn = maxIn;
  long long mt = g.maxTiles() + 1;
  CK(cudaMalloc(&g.status, 8ULL * MAXF * mt)); CK(cudaMalloc(&g.tc, 4)); CK(cudaMalloc(&g.tot, 8 * MAXF));
  CK(cudaMalloc(&g.stage, (size_t)mt * TILE)); CK(cudaMalloc(&g.tcnt, 4ULL * mt)); CK(cudaMalloc(&g.toff, 8ULL * mt));
  CK(cudaMalloc(&g.lastTot, 8)); CK(cudaMemset(g.tot, 0, 8 * MAXF));
  return g;
}
// launch one group: input either base range (host n) or device buffer with device length
static void launch_group(Group &g, int from_base, const BaseView &bv, long long base_start, const uint8_t *in,
                         long long n_host, const unsigned long long *n_dev, uint8_t *out, unsigned long long *append,
                         uint8_t *d_st, cudaStream_t s, const uint32_t *in_packed, long long in_off) {
  long long mt = (n_dev ? g.maxIn : n_host + TILE - 1) / TILE + (n_dev ? 1 : 0);
  if (!n_dev) mt = (n_host + TILE - 1) / TILE;
  CK(cudaMemsetAsync(g.status, 0, 8ULL * g.f * (g.maxTiles() + 1), s));
  CK(cudaMemsetAsync(g.tc, 0, 4, s));
  KParams kp{};
  kp.from_base = from_base; kp.base = bv; kp.base_start = base_start; kp.in = in; kp.n_in = n_host; kp.n_dev = n_dev;
  kp.in_packed = in_packed; kp.in_off = in_off;
  kp.stage = g.stage; kp.tile_cnt = g.tcnt; kp.F = g.f; kp.st = d_st + g.g0; kp.status = g.status;
  kp.maxTiles = g.maxTiles() + 1; kp.tile_counter = g.tc; kp.out_total = g.tot;
  if (mt > 0) {
    if (g.bs) fused_bs<<<(unsigned)mt, BS_T, 0, s>>>(kp); else fused_kernel<<<(unsigned)mt, THREADS, 0, s>>>(kp);
    scan_kernel<<<1, 1024, 0, s>>>(g.tcnt, g.toff, n_dev, n_host, append, g.lastTot);
    compact_kernel<<<(unsigned)mt, 256, 0, s>>>(g.stage, g.tcnt, g.toff, out, n_dev, n_host);
  }
  CK(cudaGetLastError());
}

// ---- several GPUs: what one chunk leaves behind, written by the device into pinned host memory
static const int SNAP_MAXG = 16, SNAP_MAXST = 512;
struct SnapRec {
  unsigned long long n_out, overflow, vfast;
  unsigned int chk0, chk1;
  unsigned long long tot[SNAP_MAXG][MAXF];
  uint8_t st[SNAP_MAXST];
};
struct SnapArgs {
  const uint8_t *out; const unsigned long long *n_out; uint8_t *h_out; long long cap;
  SnapRec *rec; const uint8_t *st; int G; const unsigned int *chk; const unsigned long long *vfast;
  int ng; const unsigned long long *tot[SNAP_MAXG]; int f[SNAP_MAXG];
};
__global__ void snap_kernel(SnapArgs A) {
  const unsigned long long n = *A.n_out;
  const bool ok = (long long)n <= A.cap;
  const long long i0 = (long long)blockIdx.x * blockDim.x + threadIdx.x, step = (long long)gridDim.x * blockDim.x;
  if (ok) for (long long i = i0; i < (long long)n; i += step) A.h_out[i] = A.out[i];
  if (i0 == 0) {
    A.rec->n_out = n; A.rec->overflow = ok ? 0 : 1; A.rec->vfast = *A.vfast;
    A.rec->chk0 = A.chk[0]; A.rec->chk1 = A.chk[1];
    for (int g = 0; g < A.ng; g++) for (int q = 0; q < A.f[g]; q++) A.rec->tot[g][q] = A.tot[g][q];
    for (int j = 0; j < A.G; j++) A.rec->st[j] = A.st[j];
  }
  __threadfence_system();
}

int main(int argc, char **argv) {
  std::string base_codes, base_walk, state_in, state_out, log_file, capture;
  long long capture_half = 0, ckpt_periods = 0;
  int stop_margin = -1;   // >= 0 enables the contact stop rule
  int clock_cut = 140;    // absolute stage index of the clock-identity cut (inside the fuel)
  int kc = 0, GT = 1 << 19, bootstrap_only = 0; long long fastTiles = 65536, bootTiles = 1 << 20;   // fast front end
  double slack = 0.06; int bs0 = 0, profile = 0, stream = 0, find_class = 0;
  int ngpu = 1, win_rounds = 2, slice_base = 0; long long out_cap = 1LL << 24;
  std::string table_file;
  int B = -1, G = 40, F = 8, NUP = 256, S = 8;
  long long periods = 1, slab = 1LL << 30, walk_half = 0;
  for (int i = 1; i < argc; i++) {
    std::string a = argv[i];
    auto nx = [&]() { return std::string(argv[++i]); };
    if (a == "--base-codes") base_codes = nx();
    else if (a == "--base-walk") base_walk = nx();
    else if (a == "--walk-half") walk_half = atoll(nx().c_str());
    else if (a == "--B") B = atoi(nx().c_str());
    else if (a == "--G") G = atoi(nx().c_str());
    else if (a == "--F") F = atoi(nx().c_str());
    else if (a == "--S") S = atoi(nx().c_str());
    else if (a == "--nup") NUP = atoi(nx().c_str());
    else if (a == "--periods") periods = atoll(nx().c_str());
    else if (a == "--slab") slab = atoll(nx().c_str());
    else if (a == "--state-in") state_in = nx();
    else if (a == "--state-out") state_out = nx();
    else if (a == "--log") log_file = nx();
    else if (a == "--capture") capture = nx();
    else if (a == "--capture-half") capture_half = atoll(nx().c_str());
    else if (a == "--stop-margin") stop_margin = atoi(nx().c_str());
    else if (a == "--clock-cut") clock_cut = atoi(nx().c_str());
    else if (a == "--kc") kc = atoi(nx().c_str());
    else if (a == "--GT") GT = atoi(nx().c_str());
    else if (a == "--fast-tiles") fastTiles = atoll(nx().c_str());
    else if (a == "--verify-fast") { }
    else if (a == "--slack") slack = atof(nx().c_str());
    else if (a == "--boot-tiles") bootTiles = atoll(nx().c_str());
    else if (a == "--bootstrap-only") bootstrap_only = 1;
    else if (a == "--bs0") bs0 = 1;
    else if (a == "--profile") profile = 1;
    else if (a == "--stream") stream = 1;
    else if (a == "--gpus") ngpu = atoi(nx().c_str());
    else if (a == "--slice") slice_base = 1;
    else if (a == "--window") win_rounds = atoi(nx().c_str());
    else if (a == "--out-cap") out_cap = atoll(nx().c_str());
    else if (a == "--find-class") find_class = 1;
    else if (a == "--table") table_file = nx();
    else if (a == "--ckpt-periods") ckpt_periods = atoll(nx().c_str());
    else { fprintf(stderr, "unknown arg %s\n", a.c_str()); return 1; }
  }
  if (B < 0) { fprintf(stderr, "--B required\n"); return 1; }
  FILE *sf = nullptr;
  if (stream) {
    fflush(stdout);
#ifdef _WIN32
    int fd = _dup(1); _setmode(fd, _O_BINARY); sf = _fdopen(fd, "wb"); _dup2(2, 1);
#else
    int fd = dup(1); sf = fdopen(fd, "wb"); dup2(2, 1);
#endif
  }
  std::vector<uint8_t> sbuf;
  if (F > MAXF) F = MAXF;
  slab = (slab / TILE) * TILE;
  build_tables_host();
  { long long z = 0; CK(cudaMemcpyToSymbol(c_headw, &z, sizeof(z))); }

  BaseView bv{}; uint8_t *d_codes = nullptr; uint32_t *d_bits = nullptr; size_t base_words = 0;
  const bool sliced = slice_base && ngpu > 1 && kc > 0 && capture.empty() && base_codes.empty() && !base_walk.empty();
  if (slice_base && !sliced) { fprintf(stderr, "--slice needs --gpus N > 1, --kc and a walk base\n"); return 1; }
  struct Chunk { long long f0, nt; int dev; };
  std::vector<Chunk> CT;                 // with --slice: the period's chunks in order, and their GPU
  long long headW = 0;
  if (!base_codes.empty()) {
    auto v = read_file(base_codes);
    CK(cudaMalloc(&d_codes, v.size() + 64)); CK(cudaMemcpy(d_codes, v.data(), v.size(), cudaMemcpyHostToDevice));
    bv.mode = 0; bv.codes = d_codes; bv.period_len = (long long)v.size();
  } else if (sliced) {
    const long long sz = file_size(base_walk);
    if (walk_half <= 0) walk_half = sz * 8;
    base_words = (size_t)((sz + 71) / 4);
    bv.mode = 1; bv.bits = nullptr; bv.head = nullptr; bv.half = walk_half; bv.period_len = 2 * walk_half;
  } else {
    auto v = read_file(base_walk);
    if (walk_half <= 0) walk_half = (long long)v.size() * 8;
    size_t words = (v.size() + 71) / 4; base_words = words;
    CK(cudaMalloc(&d_bits, words * 4)); CK(cudaMemset(d_bits, 0, words * 4));
    CK(cudaMemcpy(d_bits, v.data(), v.size(), cudaMemcpyHostToDevice));
    bv.mode = 1; bv.bits = d_bits; bv.head = d_bits; bv.half = walk_half; bv.period_len = 2 * walk_half;
  }
  fprintf(stderr, "base: mode %d, %lld positions per period, TILE %d, slab %lld, S %d\n", bv.mode, bv.period_len, TILE, slab, S);

  std::vector<uint8_t> all(G + NUP, 2);
  long long start_period = 0, total_visits = 0;
  if (!state_in.empty()) {
    FILE *f = fopen(state_in.c_str(), "r");
    char line[512]; if (!fgets(line, sizeof line, f)) { fprintf(stderr, "bad state\n"); return 1; }
    int b2 = 0, n2 = 0, cc = 140; long long sp = 0, tv = 0, a = 0, b = 0, h = 0;
    int got = sscanf(line, "%d %d %lld %lld %lld %lld %lld %d", &b2, &n2, &sp, &tv, &a, &b, &h, &cc);
    if (got < 4) { fprintf(stderr, "bad state header\n"); return 1; }
    if (b2 != B) { fprintf(stderr, "state B mismatch\n"); return 1; }
    for (int i = 0; i < n2 && i < (int)all.size(); i++) { int s; if (fscanf(f, "%d", &s) == 1) all[i] = (uint8_t)s; }
    // optional per-stage counts: "E first n v..." and "P first n v..."
    for (int arr = 0; arr < 2; arr++) {
      char tag[4] = {0}; int first = 0, cnt = 0;
      if (fscanf(f, "%3s %d %d", tag, &first, &cnt) != 3) break;
      std::vector<long long> &dst = (tag[0] == 'E') ? g_E : g_P;
      dst.assign(NUP, 0);
      for (int i = 0; i < cnt; i++) {
        long long v; if (fscanf(f, "%lld", &v) != 1) break;
        int j = first + i - (B + G);
        if (v != 0 && (j < 0 || j >= NUP)) { fprintf(stderr, "per-stage counts do not fit this G/NUP\n"); return 1; }
        if (j >= 0 && j < NUP) dst[j] = v;
      }
    }
    fclose(f); start_period = sp; total_visits = tv;
    if (got >= 8) { g_Vgpu = a; g_Vcpu_lo = b; g_H = h; if (cc != clock_cut) { fprintf(stderr, "clock cut mismatch\n"); return 1; } }
    else if (sp != 0) fprintf(stderr, "warning: state has no clock counters; exact step count unavailable\n");
  }
  g_clock_cut = clock_cut;
  g_cpu_first = B + G;
  if (g_E.empty()) g_E.assign(NUP, 0);
  if (g_P.empty()) g_P.assign(NUP, 0);
  const std::vector<long long> E0 = g_E, P0 = g_P;
  uint8_t *d_st; CK(cudaMalloc(&d_st, G)); CK(cudaMemcpy(d_st, all.data(), G, cudaMemcpyHostToDevice));
  Upper U; U.up.assign(all.begin() + G, all.end());
  U.init_counts();
  for (int i = (int)U.up.size() - 1; i >= 0; i--) if (U.up[i] != 2) { U.frontier = i + 1; break; }
  U.cutrel = clock_cut - (B + G);
  if (U.cutrel <= 0) { fprintf(stderr, "clock cut must be above the GPU stages\n"); return 1; }
  const long long Vgpu0 = g_Vgpu, Vcpu0 = g_Vcpu_lo, H0 = g_H;

  // groups: group 0 per slab (appends), groups 1.. per superslab
  std::vector<Group> groups;
  long long cap = slab;                              // group 0 input cap per launch
  long long acc_cap = (long long)(S * (double)slab * pow(0.75, F) * 1.6) + (1 << 24);
  double shrink = pow(0.75, F) * 1.6;
  for (int g0 = 0, gi = 0; g0 < G && !(kc > 0 && bv.mode == 1 && capture.empty()); g0 += F, gi++) {
    int f = std::min(F, G - g0);
    long long mi = (gi == 0) ? cap : std::max((long long)(acc_cap * pow(shrink, gi - 1)), (long long)(1 << 24));
    groups.push_back(make_group(g0, f, mi));
  }
  if (bs0 && !groups.empty() && bv.mode == 1) groups[0].bs = 1;   // bit-sliced scan kernel straight on the base
  // ---- fast front end v2: setup, summary tables, bootstrap
  const bool useFast = kc > 0 && bv.mode == 1 && capture.empty();
  const long long T = (bv.period_len + GT - 1) / GT;        // tiles per period
  const long long W64 = (T + 63) / 64 + 1, Wt = 2 * W64;    // plane size in 64-bit / 32-bit words
  std::vector<std::vector<uint64_t>> sumtab(useFast ? kc : 0);   // level k: 4^k rows x 3 planes x W64 words
  std::vector<std::vector<uint8_t>> rowtot(useFast ? kc : 0);    // level k: whole-period action of each row
  std::vector<Group> groupsB;
  std::vector<uint8_t> cur(kc, 2), nxt(kc, 2);              // period-start states of the cached stages
  uint32_t *d_planes = nullptr, *d_dense = nullptr; uint64_t *h_planes = nullptr;
  uint8_t *d_sum = nullptr, *h_sum = nullptr;
  unsigned int *d_chk = nullptr;                            // [0] largest tile count, [1] failed self-checks
  unsigned long long *d_vfast = nullptr;
  int capp = 0; long long nFast = 0; double t_fast = 0, t_pf = 0, t_pb = 0, t_pr = 0; unsigned int maxSeen = 0;
  long long bufCap = acc_cap;
  cudaStream_t s; CK(cudaStreamCreate(&s));
  auto front_launch = [&](long long f0, long long nt, int k, int write, int want_sum) {
    F2Params fp{};
    fp.base = bv; fp.base_start = f0 * (long long)GT; fp.n = std::min(nt * (long long)GT, bv.period_len - f0 * (long long)GT);
    fp.GT = GT; fp.k = k; fp.write = write; fp.want_sum = want_sum;
    fp.xpl = d_planes; fp.ypl = d_planes + (size_t)kc * Wt; fp.Wt = Wt; fp.t0 = f0;
    fp.dense = d_dense; fp.capp = capp; fp.bad = d_chk + 1; fp.sum = d_sum;
    fp.st = write ? d_st : nullptr; fp.vsum = write ? d_vfast : nullptr; fp.maxcnt = d_chk; fp.numTiles = nt;
    const unsigned nb = (unsigned)((nt + 255) / 256);
    switch (k) {
      case 0: bs_front2<0><<<nb, 256, 0, s>>>(fp); break;
      case 1: bs_front2<1><<<nb, 256, 0, s>>>(fp); break;
      case 2: bs_front2<2><<<nb, 256, 0, s>>>(fp); break;
      case 3: bs_front2<3><<<nb, 256, 0, s>>>(fp); break;
      case 4: bs_front2<4><<<nb, 256, 0, s>>>(fp); break;
      case 5: bs_front2<5><<<nb, 256, 0, s>>>(fp); break;
      case 6: bs_front2<6><<<nb, 256, 0, s>>>(fp); break;
      case 7: bs_front2<7><<<nb, 256, 0, s>>>(fp); break;
      case 8: bs_front2<8><<<nb, 256, 0, s>>>(fp); break;
      default: bs_front2<9><<<nb, 256, 0, s>>>(fp); break;
    }
    CK(cudaGetLastError());
  };
  // entry-state planes of the first k stages for a period with index `row` (mod 4^j per stage)
  auto prep_planes = [&](long long row, int k) {
    for (int j = 0; j < k; j++) {
      long long r = row & ((1LL << (2 * j)) - 1);
      const uint64_t *rp = sumtab[j].data() + (size_t)r * 3 * W64;
      nxt[j] = (uint8_t)scan_planes(rp, rp + W64, rp + 2 * W64, W64, cur[j], h_planes + (size_t)j * W64, h_planes + (size_t)(kc + j) * W64);
    }
    if (k > 0) CK(cudaMemcpyAsync(d_planes, h_planes, (size_t)2 * kc * W64 * 8, cudaMemcpyHostToDevice, s));
  };
  struct DevBase { int phys; cudaStream_t s; BaseView bv; uint32_t *planes; uint8_t *sum; unsigned int *chk; };
  std::vector<DevBase> MD; int nphys = 1, nuse = 1;
  if (ngpu > 1 && !useFast) { fprintf(stderr, "--gpus: no fast path here (needs --kc and a walk base), running on one GPU\n"); ngpu = 1; }
  if (useFast) {
    if (kc > 9 || GT % 32 != 0) { fprintf(stderr, "fast path needs kc <= 9 and GT a multiple of 32\n"); return 1; }
    const long long launchMax = std::max(fastTiles, std::min(bootTiles, T));
    CK(cudaMalloc(&d_planes, (size_t)2 * kc * W64 * 8)); CK(cudaMemset(d_planes, 0, (size_t)2 * kc * W64 * 8));
    CK(cudaMallocHost(&h_planes, (size_t)2 * kc * W64 * 8)); memset(h_planes, 0, (size_t)2 * kc * W64 * 8);
    CK(cudaMalloc(&d_sum, launchMax + 16)); CK(cudaMallocHost(&h_sum, launchMax + 16));
    CK(cudaMalloc(&d_chk, 8)); CK(cudaMemset(d_chk, 0, 8));
    CK(cudaMalloc(&d_vfast, 8)); CK(cudaMemset(d_vfast, 0, 8));
    if (ngpu > 1) {
      CK(cudaGetDeviceCount(&nphys)); nuse = std::min(nphys, ngpu);
      for (int a = 0; a < nuse; a++) for (int b = 0; b < nuse; b++) if (a != b) {
        int can = 0; CK(cudaDeviceCanAccessPeer(&can, a, b));
        if (can) {
          CK(cudaSetDevice(a));
          cudaError_t e = cudaDeviceEnablePeerAccess(b, 0);
          if (e != cudaSuccess && e != cudaErrorPeerAccessAlreadyEnabled) CK(e);
          cudaGetLastError();
        }
      }
      std::vector<uint32_t *> physBits(nphys, nullptr); physBits[0] = d_bits;
      MD.resize(ngpu);
      MD[0].phys = 0; MD[0].s = s; MD[0].bv = bv; MD[0].planes = d_planes; MD[0].sum = d_sum; MD[0].chk = d_chk;
      if (sliced) {
        // tile ranges: GPU d owns first-half tiles [a_d, a_d+1) and the second-half tiles whose walk
        // index starts in the same part of the first half
        const long long half = bv.half, Th = half / GT, s1 = (half % GT) ? Th + 1 : Th;
        std::vector<long long> a(ngpu + 1), bb(ngpu + 1);
        for (int d = 0; d <= ngpu; d++) a[d] = Th * d / ngpu;
        bb[0] = s1; bb[ngpu] = T;
        for (int d = 1; d < ngpu; d++) bb[d] = std::max(s1, (a[d] * GT + half + GT - 1) / GT);
        for (int d = 0; d < ngpu; d++) {                       // first half (the middle tile goes to GPU N-1)
          const long long e = a[d + 1] + ((d == ngpu - 1 && s1 > Th) ? 1 : 0);
          for (long long f0 = a[d]; f0 < e; f0 += fastTiles) CT.push_back({f0, std::min(fastTiles, e - f0), d});
        }
        for (int d = 0; d < ngpu; d++)                          // second half
          for (long long f0 = bb[d]; f0 < bb[d + 1]; f0 += fastTiles) CT.push_back({f0, std::min(fastTiles, bb[d + 1] - f0), d});
        long long cov = 0;
        for (size_t k = 0; k < CT.size(); k++) { if (CT[k].f0 != cov) { fprintf(stderr, "chunk table gap at tile %lld\n", cov); return 1; } cov += CT[k].nt; }
        if (cov != T) { fprintf(stderr, "chunk table covers %lld of %lld tiles\n", cov, T); return 1; }
        headW = GT / 32 + 2048 / 32;
        if (headW > HEADW_MAX || headW > (long long)base_words) { fprintf(stderr, "head too large\n"); return 1; }
        for (int i = 0; i < ngpu; i++) {
          DevBase &d = MD[i]; d.phys = i % nphys;
          CK(cudaSetDevice(d.phys));
          if (i > 0) CK(cudaStreamCreate(&d.s));
          if (i > 0 && !physBits[d.phys]) { build_tables_host(); physBits[d.phys] = (uint32_t *)1; }
          if (i == 0) physBits[0] = (uint32_t *)1;
          CK(cudaMemcpyToSymbol(c_headw, &headW, sizeof(headW)));
          long long w0 = std::max(0LL, a[i] * GT / 32 - 64);
          long long w1 = (i == ngpu - 1) ? (long long)base_words : std::min((long long)base_words, (a[i + 1] + 2) * GT / 32 + 128);
          uint32_t *slice = nullptr, *head = nullptr;
          CK(cudaMalloc(&slice, (size_t)(w1 - w0) * 4)); load_words(base_walk, w0, w1, slice);
          CK(cudaMalloc(&head, (size_t)headW * 4)); load_words(base_walk, 0, headW, head);
          d.bv = bv; d.bv.bits = slice - w0; d.bv.head = head;
          if (i > 0) {
            CK(cudaMalloc(&d.planes, (size_t)2 * kc * W64 * 8)); CK(cudaMemset(d.planes, 0, (size_t)2 * kc * W64 * 8));
            CK(cudaMalloc(&d.sum, launchMax + 16));
            CK(cudaMalloc(&d.chk, 8)); CK(cudaMemset(d.chk, 0, 8));
          }
          fprintf(stderr, "GPU %d (device %d): base words %lld..%lld (%.2f GB)%s\n", i, d.phys, w0, w1, (w1 - w0) * 4 / 1e9,
                  i == 0 ? "" : "");
        }
        fprintf(stderr, "sliced base: %zu chunks per period\n", CT.size());
      } else
      for (int i = 1; i < ngpu; i++) {
        DevBase &d = MD[i]; d.phys = i % nphys;
        CK(cudaSetDevice(d.phys));
        CK(cudaStreamCreate(&d.s));
        if (!physBits[d.phys]) {         // a GPU not used yet: its own constant tables and copy of the base
          build_tables_host();
          CK(cudaMalloc(&physBits[d.phys], base_words * 4));
          CK(cudaMemcpyPeer(physBits[d.phys], d.phys, d_bits, 0, base_words * 4));
        }
        d.bv = bv; d.bv.bits = physBits[d.phys]; d.bv.head = physBits[d.phys];
        CK(cudaMalloc(&d.planes, (size_t)2 * kc * W64 * 8)); CK(cudaMemset(d.planes, 0, (size_t)2 * kc * W64 * 8));
        CK(cudaMalloc(&d.sum, launchMax + 16));
        CK(cudaMalloc(&d.chk, 8)); CK(cudaMemset(d.chk, 0, 8));
      }
      CK(cudaSetDevice(0));
      fprintf(stderr, "multi-GPU: %d logical devices on %d GPUs\n", ngpu, nuse);
    }
    fprintf(stderr, "fast path: kc %d, GT %d, %lld tiles/period, table %.2f GB in RAM\n", kc, GT, T,
            (double)((1LL << (2 * kc)) - 1) / 3 * 3 * W64 * 8 / 1e9);
    // ---- load the levels already on disk, then build the missing ones (each needs all lower levels)
    int have = 0;
    if (!table_file.empty())
      for (; have < kc; have++)
        if (!load_level(table_file + ".L" + std::to_string(have), B, GT, T, have, sumtab[have], (size_t)(1ULL << (2 * have)) * 3 * W64)) break;
    if (have) fprintf(stderr, "loaded table levels 0..%d\n", have - 1);
    for (int k = have; k < kc; k++) {
      const long long rows = 1LL << (2 * k);
      sumtab[k].assign((size_t)rows * 3 * W64, 0ULL);
      std::fill(cur.begin(), cur.end(), (uint8_t)2);
      CK(cudaMemsetAsync(d_chk, 0, 8, s));
      auto tb0 = std::chrono::steady_clock::now();
      const long long bt = std::min(bootTiles, T);
      if (sliced) {
        // bootstrap launches: each GPU's adjacent chunks merged, up to launchMax tiles
        std::vector<Chunk> BT;
        for (const auto &ch : CT) {
          if (!BT.empty() && BT.back().dev == ch.dev && BT.back().f0 + BT.back().nt == ch.f0 && BT.back().nt + ch.nt <= launchMax) BT.back().nt += ch.nt;
          else BT.push_back(ch);
        }
        const int NSB = 2;
        const size_t pw = (size_t)2 * kc * W64;
        std::vector<uint64_t *> hpl(NSB); std::vector<uint8_t *> hsm(NSB); std::vector<long long> rowOf(NSB, -1);
        std::vector<std::vector<cudaEvent_t>> ev(NSB, std::vector<cudaEvent_t>(ngpu));
        for (int b = 0; b < NSB; b++) {
          CK(cudaHostAlloc((void **)&hpl[b], pw * 8, cudaHostAllocPortable)); memset(hpl[b], 0, pw * 8);
          CK(cudaHostAlloc((void **)&hsm[b], T + 16, cudaHostAllocPortable));
          for (int i = 0; i < ngpu; i++) { CK(cudaSetDevice(MD[i].phys)); CK(cudaEventCreateWithFlags(&ev[b][i], cudaEventDisableTiming)); }
        }
        for (int i = 0; i < ngpu; i++) { CK(cudaSetDevice(MD[i].phys)); CK(cudaStreamSynchronize(MD[i].s)); CK(cudaMemset(MD[i].chk, 0, 8)); }
        auto fold = [&](int b) {
          uint64_t *row = sumtab[k].data() + (size_t)rowOf[b] * 3 * W64; const uint8_t *hs = hsm[b];
          for (long long t = 0; t < T; t++) {
            const uint8_t v = hs[t];
            if (v & 1) row[t >> 6] |= 1ULL << (t & 63);
            if (v & 2) row[W64 + (t >> 6)] |= 1ULL << (t & 63);
            if (v & 4) row[2 * W64 + (t >> 6)] |= 1ULL << (t & 63);
          }
          rowOf[b] = -1;
        };
        for (long long r = 0; r < rows; r++) {
          const int b = (int)(r % NSB);
          if (rowOf[b] >= 0) { for (int i = 0; i < ngpu; i++) CK(cudaEventSynchronize(ev[b][i])); fold(b); }
          for (int j = 0; j < k; j++) {
            long long rr = r & ((1LL << (2 * j)) - 1);
            const uint64_t *rp = sumtab[j].data() + (size_t)rr * 3 * W64;
            nxt[j] = (uint8_t)scan_planes(rp, rp + W64, rp + 2 * W64, W64, cur[j], hpl[b] + (size_t)j * W64, hpl[b] + (size_t)(kc + j) * W64);
          }
          for (int j = 0; j < k; j++) cur[j] = nxt[j];
          if (k > 0) for (int i = 0; i < ngpu; i++) { CK(cudaSetDevice(MD[i].phys)); CK(cudaMemcpyAsync(MD[i].planes, hpl[b], pw * 8, cudaMemcpyHostToDevice, MD[i].s)); }
          for (const auto &ch : BT) {
            DevBase &d = MD[ch.dev]; CK(cudaSetDevice(d.phys));
            F2Params fp{};
            fp.base = d.bv; fp.base_start = ch.f0 * (long long)GT; fp.n = std::min(ch.nt * (long long)GT, bv.period_len - ch.f0 * (long long)GT);
            fp.GT = GT; fp.k = k; fp.write = 0; fp.want_sum = 1;
            fp.xpl = d.planes; fp.ypl = d.planes + (size_t)kc * Wt; fp.Wt = Wt; fp.t0 = ch.f0;
            fp.dense = nullptr; fp.capp = 0; fp.bad = d.chk + 1; fp.sum = d.sum;
            fp.st = nullptr; fp.vsum = nullptr; fp.maxcnt = d.chk; fp.numTiles = ch.nt;
            const unsigned nb = (unsigned)((ch.nt + 255) / 256);
            switch (k) {
              case 0: bs_front2<0><<<nb, 256, 0, d.s>>>(fp); break;
              case 1: bs_front2<1><<<nb, 256, 0, d.s>>>(fp); break;
              case 2: bs_front2<2><<<nb, 256, 0, d.s>>>(fp); break;
              case 3: bs_front2<3><<<nb, 256, 0, d.s>>>(fp); break;
              case 4: bs_front2<4><<<nb, 256, 0, d.s>>>(fp); break;
              case 5: bs_front2<5><<<nb, 256, 0, d.s>>>(fp); break;
              case 6: bs_front2<6><<<nb, 256, 0, d.s>>>(fp); break;
              case 7: bs_front2<7><<<nb, 256, 0, d.s>>>(fp); break;
              default: bs_front2<8><<<nb, 256, 0, d.s>>>(fp); break;
            }
            CK(cudaGetLastError());
            CK(cudaMemcpyAsync(hsm[b] + ch.f0, d.sum, ch.nt, cudaMemcpyDeviceToHost, d.s));
          }
          for (int i = 0; i < ngpu; i++) { CK(cudaSetDevice(MD[i].phys)); CK(cudaEventRecord(ev[b][i], MD[i].s)); }
          rowOf[b] = r;
        }
        for (int b = 0; b < NSB; b++) if (rowOf[b] >= 0) { for (int i = 0; i < ngpu; i++) CK(cudaEventSynchronize(ev[b][i])); fold(b); }
        for (int b = 0; b < NSB; b++) { CK(cudaFreeHost(hpl[b])); CK(cudaFreeHost(hsm[b])); for (int i = 0; i < ngpu; i++) CK(cudaEventDestroy(ev[b][i])); }
        CK(cudaSetDevice(0));
      } else if (ngpu > 1) {
        const int ND = ngpu, NS = 2, NB = ND * NS;
        const size_t pw = (size_t)2 * kc * W64;
        std::vector<uint64_t *> hpl(NB); std::vector<uint8_t *> hsm(NB); std::vector<cudaEvent_t> ev(NB); std::vector<long long> rowOf(NB, -1);
        for (int b = 0; b < NB; b++) {
          CK(cudaSetDevice(MD[b / NS].phys));
          CK(cudaHostAlloc((void **)&hpl[b], pw * 8, cudaHostAllocPortable)); memset(hpl[b], 0, pw * 8);
          CK(cudaHostAlloc((void **)&hsm[b], T + 16, cudaHostAllocPortable));
          CK(cudaEventCreateWithFlags(&ev[b], cudaEventDisableTiming));
        }
        for (int i = 1; i < ND; i++) { CK(cudaSetDevice(MD[i].phys)); CK(cudaMemset(MD[i].chk, 0, 8)); }
        auto fold = [&](int b) {
          uint64_t *row = sumtab[k].data() + (size_t)rowOf[b] * 3 * W64; const uint8_t *hs = hsm[b];
          for (long long t = 0; t < T; t++) {
            const uint8_t v = hs[t];
            if (v & 1) row[t >> 6] |= 1ULL << (t & 63);
            if (v & 2) row[W64 + (t >> 6)] |= 1ULL << (t & 63);
            if (v & 4) row[2 * W64 + (t >> 6)] |= 1ULL << (t & 63);
          }
          rowOf[b] = -1;
        };
        for (long long r = 0; r < rows; r++) {
          const int di = (int)(r % ND), b = di * NS + (int)((r / ND) % NS);
          if (rowOf[b] >= 0) { CK(cudaEventSynchronize(ev[b])); fold(b); }
          for (int j = 0; j < k; j++) {
            long long rr = r & ((1LL << (2 * j)) - 1);
            const uint64_t *rp = sumtab[j].data() + (size_t)rr * 3 * W64;
            nxt[j] = (uint8_t)scan_planes(rp, rp + W64, rp + 2 * W64, W64, cur[j], hpl[b] + (size_t)j * W64, hpl[b] + (size_t)(kc + j) * W64);
          }
          for (int j = 0; j < k; j++) cur[j] = nxt[j];
          DevBase &d = MD[di]; CK(cudaSetDevice(d.phys));
          if (k > 0) CK(cudaMemcpyAsync(d.planes, hpl[b], pw * 8, cudaMemcpyHostToDevice, d.s));
          for (long long f0 = 0; f0 < T; f0 += bt) {
            long long nt = std::min(bt, T - f0);
            F2Params fp{};
            fp.base = d.bv; fp.base_start = f0 * (long long)GT; fp.n = std::min(nt * (long long)GT, bv.period_len - f0 * (long long)GT);
            fp.GT = GT; fp.k = k; fp.write = 0; fp.want_sum = 1;
            fp.xpl = d.planes; fp.ypl = d.planes + (size_t)kc * Wt; fp.Wt = Wt; fp.t0 = f0;
            fp.dense = nullptr; fp.capp = 0; fp.bad = d.chk + 1; fp.sum = d.sum;
            fp.st = nullptr; fp.vsum = nullptr; fp.maxcnt = d.chk; fp.numTiles = nt;
            const unsigned nb = (unsigned)((nt + 255) / 256);
            switch (k) {
              case 0: bs_front2<0><<<nb, 256, 0, d.s>>>(fp); break;
              case 1: bs_front2<1><<<nb, 256, 0, d.s>>>(fp); break;
              case 2: bs_front2<2><<<nb, 256, 0, d.s>>>(fp); break;
              case 3: bs_front2<3><<<nb, 256, 0, d.s>>>(fp); break;
              case 4: bs_front2<4><<<nb, 256, 0, d.s>>>(fp); break;
              case 5: bs_front2<5><<<nb, 256, 0, d.s>>>(fp); break;
              case 6: bs_front2<6><<<nb, 256, 0, d.s>>>(fp); break;
              case 7: bs_front2<7><<<nb, 256, 0, d.s>>>(fp); break;
              default: bs_front2<8><<<nb, 256, 0, d.s>>>(fp); break;
            }
            CK(cudaGetLastError());
            CK(cudaMemcpyAsync(hsm[b] + f0, d.sum, nt, cudaMemcpyDeviceToHost, d.s));
          }
          CK(cudaEventRecord(ev[b], d.s)); rowOf[b] = r;
        }
        for (int b = 0; b < NB; b++) if (rowOf[b] >= 0) { CK(cudaEventSynchronize(ev[b])); fold(b); }
        for (int b = 0; b < NB; b++) { CK(cudaFreeHost(hpl[b])); CK(cudaFreeHost(hsm[b])); CK(cudaEventDestroy(ev[b])); }
        CK(cudaSetDevice(0));
      } else
      for (long long r = 0; r < rows; r++) {
        prep_planes(r, k);
        uint64_t *row = sumtab[k].data() + (size_t)r * 3 * W64;
        for (long long f0 = 0; f0 < T; f0 += bt) {
          long long nt = std::min(bt, T - f0);
          front_launch(f0, nt, k, 0, 1);
          CK(cudaMemcpyAsync(h_sum, d_sum, nt, cudaMemcpyDeviceToHost, s));
          CK(cudaStreamSynchronize(s));
          for (long long i = 0; i < nt; i++) {
            const long long t = f0 + i; const uint8_t v = h_sum[i];
            if (v & 1) row[t >> 6] |= 1ULL << (t & 63);
            if (v & 2) row[W64 + (t >> 6)] |= 1ULL << (t & 63);
            if (v & 4) row[2 * W64 + (t >> 6)] |= 1ULL << (t & 63);
          }
        }
        for (int j = 0; j < k; j++) cur[j] = nxt[j];
      }
      unsigned int chk[2]; CK(cudaMemcpy(chk, d_chk, 8, cudaMemcpyDeviceToHost));
      for (int i = 1; i < ngpu; i++) {
        unsigned int c2[2]; CK(cudaSetDevice(MD[i].phys)); CK(cudaMemcpy(c2, MD[i].chk, 8, cudaMemcpyDeviceToHost));
        chk[0] = std::max(chk[0], c2[0]); chk[1] += c2[1];
      }
      CK(cudaSetDevice(0));
      for (int j = 0; j < k; j++) if (cur[j] != 2) { fprintf(stderr, "bootstrap level %d: stage %d did not return to fresh\n", k, j); return 3; }
      if (chk[1]) { fprintf(stderr, "bootstrap level %d: %u tile self-checks failed\n", k, chk[1]); return 3; }
      double tb = std::chrono::duration<double>(std::chrono::steady_clock::now() - tb0).count();
      fprintf(stderr, "bootstrap level %d: %lld passes in %.1f s (%.3f s each); largest tile count %u = %.4f x mean\n",
              k, rows, tb, tb / rows, chk[0], chk[0] / ((double)GT * pow(0.75, k + 1)));
      if (!table_file.empty()) save_level(table_file + ".L" + std::to_string(k), B, GT, T, k, sumtab[k]);
    }
    // ---- whole-period action of every row; each stage must return to fresh after 4^(k+1) periods
    for (int k = 0; k < kc; k++) {
      const long long rows = 1LL << (2 * k);
      rowtot[k].resize((size_t)rows);
      for (long long r = 0; r < rows; r++) {
        const uint64_t *rp = sumtab[k].data() + (size_t)r * 3 * W64;
        int a = scan_planes(rp, rp + W64, rp + 2 * W64, W64, 0, nullptr, nullptr);     // from (0,0): (p, q0)
        int b = scan_planes(rp, rp + W64, rp + 2 * W64, W64, 2, nullptr, nullptr);     // from (1,0): (1^p, q0^e)
        rowtot[k][(size_t)r] = (uint8_t)((a >> 1) | ((a & 1) << 1) | (((a ^ b) & 1) << 2));
      }
      int st = 2;
      for (int rep = 0; rep < 4; rep++) for (long long r = 0; r < rows; r++) st = apply_tot(st, rowtot[k][(size_t)r]);
      if (st != 2) { fprintf(stderr, "table level %d fails the 4^(k+1) cycle check\n", k); return 3; }
    }
    if (bootstrap_only) { fprintf(stderr, "tables ready\n"); return 0; }
    CK(cudaMemset(d_chk, 0, 8));
    // ---- period-start states of the cached stages: from the state file, checked against the tables
    if (find_class) {
      long long found = -1;
      std::vector<std::vector<uint8_t>> seq(kc);   // state of stage j after c periods from fresh, c < 4^(j+1)
      for (int j = 0; j < kc; j++) {
        const long long n = 1LL << (2 * (j + 1)); seq[j].resize((size_t)n); int st = 2;
        for (long long c = 0; c < n; c++) { seq[j][(size_t)c] = (uint8_t)st; st = apply_tot(st, rowtot[j][(size_t)(c & ((1LL << (2 * j)) - 1))]); }
      }
      for (long long q = 0; q < (1LL << (2 * kc)) && found < 0; q++) {
        bool ok = true;
        for (int j = 0; j < kc && ok; j++) ok = (seq[j][(size_t)(q & ((1LL << (2 * (j + 1))) - 1))] == all[j]);
        if (ok) found = q;
      }
      if (found < 0) { fprintf(stderr, "no period class matches the table stages\n"); return 3; }
      fprintf(stderr, "period class %lld matches the table stages\n", found);
      start_period = start_period - (start_period & ((1LL << (2 * kc)) - 1)) + found;
    }
    for (int j = 0; j < kc; j++) {
      int want = 2; const long long cyc = start_period & ((1LL << (2 * (j + 1))) - 1);
      for (long long r = 0; r < cyc; r++) want = apply_tot(want, rowtot[j][(size_t)(r & ((1LL << (2 * j)) - 1))]);
      cur[j] = all[j];
      if (cur[j] != want) { fprintf(stderr, "state file disagrees with the tables at stage B+%d (%d vs %d)\n", j, cur[j], want); return 3; }
    }
    // ---- slotted survivor stream and back-end groups for stages kc .. G-1
    capp = (int)((double)GT * pow(0.75, kc + 1) * (1.0 + slack) / 32) + 2;
    const long long maxDense = fastTiles * 32LL * capp;
    CK(cudaMalloc(&d_dense, (size_t)(fastTiles * 2LL * capp + 64) * 4));
    long long chunkB = std::min((long long)(1LL << 30), ((maxDense + TILE - 1) / TILE) * TILE);
    long long accB = (long long)(maxDense * pow(0.75, std::min(F, G - kc)) * 1.6) + (1 << 24);
    for (int g0 = kc, gi = 0; g0 < G; g0 += F, gi++) {
      int f = std::min(F, G - g0);
      long long mi = (gi == 0) ? chunkB : std::max((long long)(accB * pow(shrink, gi - 1)), (long long)(1 << 24));
      groupsB.push_back(make_group(g0, f, mi));
    }
    groupsB[0].bs = 1;                      // bit-sliced scan kernel reads the slotted planes
    if (accB > bufCap) bufCap = accB;
    fprintf(stderr, "slots: %d codes per tile (mean %.0f), %lld tiles/launch, survivor buffer %.2f GB\n",
            32 * capp, (double)GT * pow(0.75, kc + 1), fastTiles, fastTiles * (double)capp * 8 / 1e9);
  }
  uint8_t *bufA, *bufB; CK(cudaMalloc(&bufA, bufCap + TILE)); CK(cudaMalloc(&bufB, bufCap + TILE));
  unsigned long long *d_lenA, *d_lenB; CK(cudaMalloc(&d_lenA, 8)); CK(cudaMalloc(&d_lenB, 8));
  uint8_t *h_final; CK(cudaMallocHost(&h_final, bufCap + TILE));

  // cumulative clock counters (this run's GPU totals are read from the group accumulators)
  auto refresh_counters = [&]() {
    long long v = 0;
    for (auto &g : groups) {
      unsigned long long tot[MAXF]; CK(cudaMemcpy(tot, g.tot, 8 * g.f, cudaMemcpyDeviceToHost));
      for (int q = 0; q + 1 < g.f; q++) v += (long long)tot[q];
      if (&g != &groups.back()) v += (long long)tot[g.f - 1];
    }
    for (auto &g : groupsB) {
      unsigned long long tot[MAXF]; CK(cudaMemcpy(tot, g.tot, 8 * g.f, cudaMemcpyDeviceToHost));
      for (int q = 0; q + 1 < g.f; q++) v += (long long)tot[q];
      if (&g != &groupsB.back()) v += (long long)tot[g.f - 1];
    }
    if (useFast) { unsigned long long vf = 0; CK(cudaMemcpy(&vf, d_vfast, 8, cudaMemcpyDeviceToHost)); v += (long long)vf; }
    g_Vgpu = Vgpu0 + v; g_Vcpu_lo = Vcpu0 + U.V_lo; g_H = H0 + U.H_clock;
    std::vector<long long> Et, Pt; U.totals(Et, Pt);
    for (int i = 0; i < NUP; i++) { g_E[i] = E0[i] + Et[i]; g_P[i] = P0[i] + Pt[i]; }
  };
  FILE *logf = log_file.empty() ? nullptr : fopen(log_file.c_str(), "a");
  WalkWriter WW; if (!capture.empty()) WW.init(capture_half);
  auto T0 = std::chrono::steady_clock::now();
  long long gpu_V = 0; double cpu_ms = 0;
  if (ngpu > 1) {
    // ================= several devices: chunks round-robin, back ends in chunk order
    if (stop_margin >= 0 || ckpt_periods > 0 || profile) { fprintf(stderr, "--gpus: --stop-margin, --ckpt-periods and --profile are for one GPU only\n"); return 1; }
    if ((int)groupsB.size() > SNAP_MAXG || G > SNAP_MAXST || win_rounds < 1) { fprintf(stderr, "--gpus: too many groups or stages, or bad --window\n"); return 1; }
    struct Dev {
      int phys; cudaStream_t s; BaseView bv; uint32_t *planes, *dense; uint8_t *st; unsigned int *chk;
      unsigned long long *vfast; std::vector<Group> gB; uint8_t *bufA, *bufB; unsigned long long *lenA, *lenB;
      long long planesPeriod;
    };
    std::vector<Dev> D(ngpu);
    D[0].phys = 0; D[0].s = s; D[0].bv = MD[0].bv; D[0].planes = d_planes; D[0].dense = d_dense; D[0].st = d_st;
    D[0].chk = d_chk; D[0].vfast = d_vfast; D[0].gB = groupsB; D[0].bufA = bufA; D[0].bufB = bufB;
    D[0].lenA = d_lenA; D[0].lenB = d_lenB; D[0].planesPeriod = -1;
    for (int i = 1; i < ngpu; i++) {
      Dev &d = D[i]; d.phys = MD[i].phys; d.s = MD[i].s; d.bv = MD[i].bv; d.planes = MD[i].planes; d.chk = MD[i].chk;
      d.planesPeriod = -1;
      CK(cudaSetDevice(d.phys));
      CK(cudaMemset(d.chk, 0, 8));
      CK(cudaMalloc(&d.dense, (size_t)(fastTiles * 2LL * capp + 64) * 4));
      CK(cudaMalloc(&d.st, G)); CK(cudaMemcpy(d.st, all.data(), G, cudaMemcpyHostToDevice));
      CK(cudaMalloc(&d.vfast, 8)); CK(cudaMemset(d.vfast, 0, 8));
      for (auto &g : groupsB) { Group h = make_group(g.g0, g.f, g.maxIn); h.bs = g.bs; d.gB.push_back(h); }
      CK(cudaMalloc(&d.bufA, bufCap + TILE)); CK(cudaMalloc(&d.bufB, bufCap + TILE));
      CK(cudaMalloc(&d.lenA, 8)); CK(cudaMalloc(&d.lenB, 8));
    }
    const long long cpp = sliced ? (long long)CT.size() : (T + fastTiles - 1) / fastTiles;   // chunks per period
    const int W = sliced ? (int)(win_rounds * cpp) : win_rounds * ngpu;   // chunks in flight (a multiple of the device cycle)
    auto devOf = [&](long long c) -> int { return sliced ? CT[(size_t)(c % cpp)].dev : (int)(c % ngpu); };
    const int R = (int)(W / cpp) + 3;                           // plane buffers (periods)
    const size_t planeWords = (size_t)2 * kc * W64;
    std::vector<cudaEvent_t> backEv(W), snapEv(W);
    for (int k = 0; k < W; k++) {
      CK(cudaSetDevice(D[devOf(k)].phys));
      CK(cudaEventCreateWithFlags(&backEv[k], cudaEventDisableTiming));
      CK(cudaEventCreateWithFlags(&snapEv[k], cudaEventDisableTiming));
    }
    std::vector<std::vector<cudaEvent_t>> upEv(ngpu, std::vector<cudaEvent_t>(R));
    std::vector<std::vector<char>> upUsed(ngpu, std::vector<char>(R, 0));
    for (int i = 0; i < ngpu; i++) {
      CK(cudaSetDevice(D[i].phys));
      for (int r = 0; r < R; r++) CK(cudaEventCreateWithFlags(&upEv[i][r], cudaEventDisableTiming));
    }
    CK(cudaSetDevice(0));
    uint64_t *ring = nullptr; CK(cudaHostAlloc((void **)&ring, (size_t)R * planeWords * 8, cudaHostAllocPortable));
    memset(ring, 0, (size_t)R * planeWords * 8);
    SnapRec *snapRec = nullptr; uint8_t *snapOut = nullptr;
    CK(cudaHostAlloc((void **)&snapRec, sizeof(SnapRec) * W, cudaHostAllocMapped | cudaHostAllocPortable));
    CK(cudaHostAlloc((void **)&snapOut, (size_t)out_cap * W, cudaHostAllocMapped | cudaHostAllocPortable));
    for (int i = 0; i < nuse; i++) {           // unified addressing: the host pointers work on every device
      void *dp = nullptr; CK(cudaSetDevice(i)); CK(cudaHostGetDevicePointer(&dp, snapRec, 0));
      if (dp != (void *)snapRec) { fprintf(stderr, "--gpus needs unified addressing\n"); return 1; }
    }
    CK(cudaSetDevice(0));
    // table-stage states expected after each period in flight (a ring: --periods can be 2^40)
    const long long RP = W / cpp + 4;
    std::vector<uint8_t> expEnd((size_t)RP * std::max(kc, 1), 2);
    std::vector<long long> Vlast(ngpu, 0);
    std::vector<uint8_t> lastSt(all.begin(), all.begin() + G);
    fprintf(stderr, "multi-GPU run: %lld chunks per period, %d chunks in flight\n", cpp, W);

    auto enqueue = [&](long long c) {
      const long long p = start_period + c / cpp, i = c % cpp;
      const int di = devOf(c), slot = (int)(c % W);
      Dev &d = D[di];
      const int r = (int)((c / cpp) % R);
      uint64_t *hp = ring + (size_t)r * planeWords;
      if (i == 0) {                            // entry-state planes of period p (host, in period order)
        for (int k = 0; k < ngpu; k++) if (upUsed[k][r]) { CK(cudaEventSynchronize(upEv[k][r])); upUsed[k][r] = 0; }
        for (int j = 0; j < kc; j++) {
          long long rr = p & ((1LL << (2 * j)) - 1);
          const uint64_t *rp = sumtab[j].data() + (size_t)rr * 3 * W64;
          nxt[j] = (uint8_t)scan_planes(rp, rp + W64, rp + 2 * W64, W64, cur[j], hp + (size_t)j * W64, hp + (size_t)(kc + j) * W64);
        }
        for (int j = 0; j < kc; j++) { expEnd[(size_t)((c / cpp) % RP) * kc + j] = nxt[j]; cur[j] = nxt[j]; }
      }
      CK(cudaSetDevice(d.phys));
      if (d.planesPeriod != p) {
        CK(cudaMemcpyAsync(d.planes, hp, planeWords * 8, cudaMemcpyHostToDevice, d.s));
        CK(cudaEventRecord(upEv[di][r], d.s)); upUsed[di][r] = 1; d.planesPeriod = p;
      }
      // front end of the chunk
      const long long f0 = sliced ? CT[(size_t)i].f0 : i * fastTiles, nt = sliced ? CT[(size_t)i].nt : std::min(fastTiles, T - f0);
      F2Params fp{};
      fp.base = d.bv; fp.base_start = f0 * (long long)GT; fp.n = std::min(nt * (long long)GT, bv.period_len - f0 * (long long)GT);
      fp.GT = GT; fp.k = kc; fp.write = 1; fp.want_sum = 0;
      fp.xpl = d.planes; fp.ypl = d.planes + (size_t)kc * Wt; fp.Wt = Wt; fp.t0 = f0;
      fp.dense = d.dense; fp.capp = capp; fp.bad = d.chk + 1; fp.sum = nullptr;
      fp.st = d.st; fp.vsum = d.vfast; fp.maxcnt = d.chk; fp.numTiles = nt;
      const unsigned nb = (unsigned)((nt + 255) / 256);
      switch (kc) {
        case 1: bs_front2<1><<<nb, 256, 0, d.s>>>(fp); break;
        case 2: bs_front2<2><<<nb, 256, 0, d.s>>>(fp); break;
        case 3: bs_front2<3><<<nb, 256, 0, d.s>>>(fp); break;
        case 4: bs_front2<4><<<nb, 256, 0, d.s>>>(fp); break;
        case 5: bs_front2<5><<<nb, 256, 0, d.s>>>(fp); break;
        case 6: bs_front2<6><<<nb, 256, 0, d.s>>>(fp); break;
        case 7: bs_front2<7><<<nb, 256, 0, d.s>>>(fp); break;
        case 8: bs_front2<8><<<nb, 256, 0, d.s>>>(fp); break;
        default: bs_front2<9><<<nb, 256, 0, d.s>>>(fp); break;
      }
      CK(cudaGetLastError());
      // back end: after the previous chunk's, from the stage states it left on its device
      if (c > 0 && devOf(c - 1) != di) {       // the same GPU: its stream already orders the back ends
        const int pv = devOf(c - 1), ps = (int)((c - 1) % W);
        CK(cudaStreamWaitEvent(d.s, backEv[ps], 0));
        CK(cudaMemcpyPeerAsync(d.st + kc, d.phys, D[pv].st + kc, D[pv].phys, G - kc, d.s));
      }
      const long long nd = nt * 32LL * capp;
      CK(cudaMemsetAsync(d.lenA, 0, 8, d.s));
      for (long long c0 = 0; c0 < nd; c0 += d.gB[0].maxIn) {
        long long nn = std::min(d.gB[0].maxIn, nd - c0);
        launch_group(d.gB[0], 0, d.bv, 0, nullptr, nn, nullptr, d.bufA, d.lenA, d.st, d.s, d.dense, c0);
      }
      uint8_t *cin = d.bufA, *cout = d.bufB; unsigned long long *lin = d.lenA, *lout = d.lenB;
      for (size_t gi = 1; gi < d.gB.size(); gi++) {
        CK(cudaMemsetAsync(lout, 0, 8, d.s));
        launch_group(d.gB[gi], 0, d.bv, 0, cin, 0, lin, cout, lout, d.st, d.s, nullptr, 0);
        std::swap(cin, cout); std::swap(lin, lout);
      }
      CK(cudaEventRecord(backEv[slot], d.s));
      SnapArgs A{};
      A.out = cin; A.n_out = lin; A.h_out = snapOut + (size_t)slot * out_cap; A.cap = out_cap;
      A.rec = snapRec + slot; A.st = d.st; A.G = G; A.chk = d.chk; A.vfast = d.vfast; A.ng = (int)d.gB.size();
      for (int g = 0; g < A.ng; g++) { A.tot[g] = d.gB[g].tot; A.f[g] = d.gB[g].f; }
      snap_kernel<<<64, 256, 0, d.s>>>(A);
      CK(cudaGetLastError());
      CK(cudaEventRecord(snapEv[slot], d.s));
    };
    long long visStart = U.visits;
    auto finish = [&](long long c) -> int {
      const int slot = (int)(c % W), di = devOf(c);
      const long long p = start_period + c / cpp;
      CK(cudaEventSynchronize(snapEv[slot]));
      const SnapRec &r = snapRec[slot];
      if (r.chk0 > 32u * (unsigned)capp) { fprintf(stderr, "slot overflow at period %lld: a tile produced %u survivors, slot holds %d (raise --slack)\n", p, r.chk0, 32 * capp); return 1; }
      if (r.chk1) { fprintf(stderr, "front-end self-check failed at period %lld (%u tiles)\n", p, r.chk1); return 3; }
      if (r.chk0 > maxSeen) maxSeen = r.chk0;
      if (r.overflow || (long long)r.n_out > bufCap) { fprintf(stderr, "chunk output of %llu bytes at period %lld exceeds --out-cap %lld\n", r.n_out, p, out_cap); return 1; }
      long long v = (long long)r.vfast;
      const int ng = (int)D[di].gB.size();
      for (int g = 0; g < ng; g++) {
        const int f = D[di].gB[g].f;
        for (int q = 0; q + 1 < f; q++) v += (long long)r.tot[g][q];
        if (g != ng - 1) v += (long long)r.tot[g][f - 1];
      }
      Vlast[di] = v;
      if (r.n_out) {
        const uint8_t *o = snapOut + (size_t)slot * out_cap;
        auto c1 = std::chrono::steady_clock::now();
        if (stream) sbuf.insert(sbuf.end(), o, o + r.n_out); else U.process(o, (long long)r.n_out);
        cpu_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - c1).count();
      }
      if (c % cpp == cpp - 1) {                // the period's last chunk: its states are the period's
        for (int j = 0; j < kc; j++)
          if (r.st[j] != expEnd[(size_t)((c / cpp) % RP) * kc + j]) { fprintf(stderr, "device and host states differ at stage B+%d after period %lld\n", j, p); return 3; }
        for (int j = 0; j < G; j++) lastSt[j] = r.st[j];
        long long vsum = 0; for (int k = 0; k < ngpu; k++) vsum += Vlast[k];
        if (stream) {
          long long hdr[4] = {0x4D41455254534242LL, p, (long long)sbuf.size(), vsum}; int g32 = G;
          fwrite(hdr, 8, 4, sf); fwrite(&g32, 4, 1, sf); fwrite(r.st, 1, G, sf);
          if (!sbuf.empty()) fwrite(sbuf.data(), 1, sbuf.size(), sf);
          fflush(sf);
          sbuf.clear();
        }
        long long vis_total = total_visits + U.visits;
        if (logf) {
          int top_abs = U.top() ? B + G + U.top() - 1 : -1;
          double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
          fprintf(logf, "%lld %lld %lld %d %d %d %.1f\n", p, U.visits - visStart, vis_total, B + G + U.frontier, top_abs,
                  tail_boundary(vis_total), secs);
          fflush(logf);
        }
        visStart = U.visits;
      }
      return 0;
    };
    const long long total = periods * cpp;
    long long ne = 0;
    for (long long c = 0; c < total; c++) {
      while (ne < total && ne < c + W) enqueue(ne++);
      int rc = finish(c); if (rc) return rc;
    }
    for (auto &d : D) { CK(cudaSetDevice(d.phys)); CK(cudaStreamSynchronize(d.s)); }
    CK(cudaSetDevice(0));
    double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
    long long vsum = 0; for (int k = 0; k < ngpu; k++) vsum += Vlast[k];
    long long gV = vsum + (long long)(periods * pow(3.0, B) + 0.5);
    fprintf(stderr, "fast periods %lld on %d devices, %.4f s per period; largest tile count %u of %d slot codes\n", periods, ngpu,
            periods ? el / periods : 0.0, maxSeen, 32 * capp);
    for (int j = 0; j < G; j++) all[j] = lastSt[j];
    for (int i = 0; i < NUP; i++) all[G + i] = U.up[i];
    double bounces = (double)periods * pow(4.0, B);
    printf("periods %lld  elapsed %.3f s  rate %.3e bounces/s  visits %lld  frontier(stage) %d  V_gpu %lld V_cpu %lld  cpu %.0fms\n",
           periods, el, bounces / el, total_visits + U.visits, B + G + U.frontier, gV, U.V, cpu_ms);
    printf("states:");
    int last = 0; for (int i = 0; i < (int)all.size(); i++) if (all[i] != 2) last = i;
    for (int i = 0; i <= last; i++) printf(" %d", all[i]);
    printf("\n");
    g_Vgpu = Vgpu0 + vsum; g_Vcpu_lo = Vcpu0 + U.V_lo; g_H = H0 + U.H_clock;
    { std::vector<long long> Et, Pt; U.totals(Et, Pt);
      for (int i = 0; i < NUP; i++) { g_E[i] = E0[i] + Et[i]; g_P[i] = P0[i] + Pt[i]; } }
    if (!state_out.empty()) write_state(state_out, B, all, start_period + periods, total_visits + U.visits);
    if (logf) fclose(logf);
    return 0;
  }
  for (long long p = start_period; p < start_period + periods; p++) {
    long long vis_before = U.visits;
    if (useFast) {
      // ================= fast path: bit-sliced front end, entry states from the summary tables
      auto tp0 = std::chrono::steady_clock::now();
      nFast++;
      prep_planes(p, kc);
      for (long long f0 = 0; f0 < T; f0 += fastTiles) {
        long long nt = std::min(fastTiles, T - f0);
        auto q0 = std::chrono::steady_clock::now();
        front_launch(f0, nt, kc, 1, 0);
        if (profile) { CK(cudaStreamSynchronize(s)); auto q1 = std::chrono::steady_clock::now(); t_pf += std::chrono::duration<double>(q1 - q0).count(); q0 = q1; }
        // back end: the first group reads the slotted survivor stream ("none" padded) in chunks
        const long long nd = nt * 32LL * capp;
        CK(cudaMemsetAsync(d_lenA, 0, 8, s));
        for (long long c0 = 0; c0 < nd; c0 += groupsB[0].maxIn) {
          long long nn = std::min(groupsB[0].maxIn, nd - c0);
          launch_group(groupsB[0], 0, bv, 0, nullptr, nn, nullptr, bufA, d_lenA, d_st, s, d_dense, c0);
        }
        if (profile) { CK(cudaStreamSynchronize(s)); auto q1 = std::chrono::steady_clock::now(); t_pb += std::chrono::duration<double>(q1 - q0).count(); q0 = q1; }
        uint8_t *cin = bufA, *cout = bufB; unsigned long long *lin = d_lenA, *lout = d_lenB;
        for (size_t gi = 1; gi < groupsB.size(); gi++) {
          CK(cudaMemsetAsync(lout, 0, 8, s));
          launch_group(groupsB[gi], 0, bv, 0, cin, 0, lin, cout, lout, d_st, s, nullptr, 0);
          std::swap(cin, cout); std::swap(lin, lout);
        }
        unsigned long long nfin = 0; unsigned int chk[2] = {0, 0};
        CK(cudaMemcpyAsync(&nfin, lin, 8, cudaMemcpyDeviceToHost, s));
        CK(cudaMemcpyAsync(chk, d_chk, 8, cudaMemcpyDeviceToHost, s));
        CK(cudaStreamSynchronize(s));
        if (profile) { auto q1 = std::chrono::steady_clock::now(); t_pr += std::chrono::duration<double>(q1 - q0).count(); }
        if (chk[0] > 32u * (unsigned)capp) { fprintf(stderr, "slot overflow at period %lld: a tile produced %u survivors, slot holds %d (raise --slack)\n", p, chk[0], 32 * capp); return 1; }
        if (chk[1]) { fprintf(stderr, "front-end self-check failed at period %lld (%u tiles)\n", p, chk[1]); return 3; }
        if (chk[0] > maxSeen) maxSeen = chk[0];
        if ((long long)nfin > bufCap) { fprintf(stderr, "buffer overflow %llu\n", nfin); return 1; }
        if (nfin) {
          CK(cudaMemcpyAsync(h_final, cin, nfin, cudaMemcpyDeviceToHost, s));
          CK(cudaStreamSynchronize(s));
          auto c1 = std::chrono::steady_clock::now();
          if (stream) sbuf.insert(sbuf.end(), h_final, h_final + nfin); else U.process(h_final, (long long)nfin);
          cpu_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - c1).count();
        }
      }
      for (int j = 0; j < kc; j++) cur[j] = nxt[j];
      t_fast += std::chrono::duration<double>(std::chrono::steady_clock::now() - tp0).count();
    } else {
    // ================= scan path (and recording of entry states for the fast path)
    for (long long s0 = 0; s0 < bv.period_len; s0 += S * slab) {
      // group 0 over up to S slabs, appending into bufA
      CK(cudaMemsetAsync(d_lenA, 0, 8, s));
      for (int k = 0; k < S; k++) {
        long long a = s0 + (long long)k * slab;
        if (a >= bv.period_len) break;
        long long n = std::min(slab, bv.period_len - a);
        launch_group(groups[0], 1, bv, a, nullptr, n, nullptr, bufA, d_lenA, d_st, s, nullptr, 0);
      }
      {
        unsigned long long la = 0; CK(cudaMemcpyAsync(&la, d_lenA, 8, cudaMemcpyDeviceToHost, s)); CK(cudaStreamSynchronize(s));
        if ((long long)la > bufCap) { fprintf(stderr, "group-0 append overflow %llu > %lld\n", la, bufCap); return 1; }
        if (groups.size() > 1 && (long long)la > groups[1].maxIn) { fprintf(stderr, "group-1 input overflow\n"); return 1; }
      }
      uint8_t *cin = bufA, *cout = bufB; unsigned long long *lin = d_lenA, *lout = d_lenB;
      for (size_t gi = 1; gi < groups.size(); gi++) {
        CK(cudaMemsetAsync(lout, 0, 8, s));
        launch_group(groups[gi], 0, bv, 0, cin, 0, lin, cout, lout, d_st, s, nullptr, 0);
        std::swap(cin, cout); std::swap(lin, lout);
      }
      unsigned long long nfin = 0;
      CK(cudaMemcpyAsync(&nfin, lin, 8, cudaMemcpyDeviceToHost, s));
      CK(cudaStreamSynchronize(s));
      if ((long long)nfin > bufCap) { fprintf(stderr, "buffer overflow %llu\n", nfin); return 1; }
      if (nfin) {
        CK(cudaMemcpyAsync(h_final, cin, nfin, cudaMemcpyDeviceToHost, s));
        CK(cudaStreamSynchronize(s));
        auto c1 = std::chrono::steady_clock::now();
        if (!capture.empty()) WW.feed(h_final, (long long)nfin);
        else if (stream) sbuf.insert(sbuf.end(), h_final, h_final + nfin);
        else U.process(h_final, (long long)nfin);
        cpu_ms += std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - c1).count();
      }
    }
    }
    if (stream) {
      CK(cudaStreamSynchronize(s));
      std::vector<uint8_t> gst(G); CK(cudaMemcpy(gst.data(), d_st, G, cudaMemcpyDeviceToHost));
      long long v = 0;
      for (auto &g : groups) {
        unsigned long long tot[MAXF]; CK(cudaMemcpy(tot, g.tot, 8 * g.f, cudaMemcpyDeviceToHost));
        for (int q = 0; q + 1 < g.f; q++) v += (long long)tot[q];
        if (&g != &groups.back()) v += (long long)tot[g.f - 1];
      }
      for (auto &g : groupsB) {
        unsigned long long tot[MAXF]; CK(cudaMemcpy(tot, g.tot, 8 * g.f, cudaMemcpyDeviceToHost));
        for (int q = 0; q + 1 < g.f; q++) v += (long long)tot[q];
        if (&g != &groupsB.back()) v += (long long)tot[g.f - 1];
      }
      if (useFast) { unsigned long long vf = 0; CK(cudaMemcpy(&vf, d_vfast, 8, cudaMemcpyDeviceToHost)); v += (long long)vf; }
      long long hdr[4] = {0x4D41455254534242LL, p, (long long)sbuf.size(), v}; int g32 = G;
      fwrite(hdr, 8, 4, sf); fwrite(&g32, 4, 1, sf); fwrite(gst.data(), 1, G, sf);
      if (!sbuf.empty()) fwrite(sbuf.data(), 1, sbuf.size(), sf);
      fflush(sf);
      sbuf.clear();
    }
    long long vis_total = total_visits + U.visits;
    int top_abs = U.top() ? B + G + U.top() - 1 : -1;     // highest non-fresh stage (absolute index)
    if (logf) {
      double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
      fprintf(logf, "%lld %lld %lld %d %d %d %.1f\n", p, U.visits - vis_before, vis_total, B + G + U.frontier, top_abs,
              tail_boundary(vis_total), secs);
      fflush(logf);
    }
    bool stop = stop_margin >= 0 && top_abs >= tail_boundary(vis_total) - stop_margin;
    bool ckpt = !state_out.empty() && ckpt_periods > 0 && ((p + 1 - start_period) % ckpt_periods == 0);
    if (stop || ckpt) {
      CK(cudaStreamSynchronize(s));
      CK(cudaMemcpy(all.data(), d_st, G, cudaMemcpyDeviceToHost));
      if (useFast) for (int j = 0; j < kc; j++) if (all[j] != cur[j]) { fprintf(stderr, "device and host states differ at stage B+%d\n", j); return 3; }
      for (int i = 0; i < NUP; i++) all[G + i] = U.up[i];
      refresh_counters();
      if (!state_out.empty()) write_state(state_out, B, all, p + 1, vis_total);
    }
    if (stop) {
      printf("STOP: after period %lld (bounce 348 + %lld * 4^%d): top stage %d >= tail boundary %d - margin %d, visits %lld\n",
             p, p + 1, B, top_abs, tail_boundary(vis_total), stop_margin, vis_total);
      periods = p + 1 - start_period;
      break;
    }
  }
  CK(cudaStreamSynchronize(s));
  double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
  // V accounting: events entering each GPU stage = base events + outputs of earlier stages
  for (auto &g : groups) {
    unsigned long long tot[MAXF]; CK(cudaMemcpy(tot, g.tot, 8 * g.f, cudaMemcpyDeviceToHost));
    for (int q = 0; q + 1 < g.f; q++) gpu_V += (long long)tot[q];
    if (&g != &groups.back()) gpu_V += (long long)tot[g.f - 1];
  }
  for (auto &g : groupsB) {
    unsigned long long tot[MAXF]; CK(cudaMemcpy(tot, g.tot, 8 * g.f, cudaMemcpyDeviceToHost));
    for (int q = 0; q + 1 < g.f; q++) gpu_V += (long long)tot[q];
    if (&g != &groupsB.back()) gpu_V += (long long)tot[g.f - 1];
  }
  if (useFast) { unsigned long long vf = 0; CK(cudaMemcpy(&vf, d_vfast, 8, cudaMemcpyDeviceToHost)); gpu_V += (long long)vf;
    fprintf(stderr, "fast periods %lld, %.4f s per period; largest tile count %u of %d slot codes\n", nFast,
            nFast ? t_fast / nFast : 0.0, maxSeen, 32 * capp);
    if (profile && nFast) fprintf(stderr, "profile per period: front %.4f s, first back-end group %.4f s, later groups %.4f s, cpu %.4f s\n", t_pf / nFast, t_pb / nFast, t_pr / nFast, cpu_ms / 1000 / nFast); }
  gpu_V += (long long)(periods * pow(3.0, B) + 0.5);
  CK(cudaMemcpy(all.data(), d_st, G, cudaMemcpyDeviceToHost));
  if (useFast) for (int j = 0; j < kc; j++) if (all[j] != cur[j]) { fprintf(stderr, "device and host states differ at stage B+%d\n", j); return 3; }
  for (int i = 0; i < NUP; i++) all[G + i] = U.up[i];
  double bounces = (double)periods * pow(4.0, B);
  printf("periods %lld  elapsed %.3f s  rate %.3e bounces/s  visits %lld  frontier(stage) %d  V_gpu %lld V_cpu %lld  cpu %.0fms\n",
         periods, el, bounces / el, total_visits + U.visits, B + G + U.frontier, gpu_V, U.V, cpu_ms);
  printf("states:");
  int last = 0; for (int i = 0; i < (int)all.size(); i++) if (all[i] != 2) last = i;
  for (int i = 0; i <= last; i++) printf(" %d", all[i]);
  printf("\n");
  refresh_counters();
  if (!state_out.empty()) write_state(state_out, B, all, start_period + periods, total_visits + U.visits);
  if (logf) fclose(logf);
  if (!capture.empty()) {
    printf("capture: events %lld steps %lld (expected %lld) final level %d second-half mismatches %lld\n",
           WW.events, WW.step, 2 * WW.half, WW.lvl, WW.mismatches);
    if (WW.step == 2 * WW.half && WW.lvl == 0 && WW.mismatches == 0) {
      FILE *f = fopen(capture.c_str(), "wb");
      long long nbytes = (WW.half + 7) / 8;
      fwrite(WW.P.data(), 1, (size_t)nbytes, f); fclose(f);
      printf("capture: wrote %lld bytes of payload to %s\n", nbytes, capture.c_str());
    } else { printf("capture: CHECK FAILED, nothing written\n"); return 2; }
  }
  return 0;
}
