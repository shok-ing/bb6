(* Layer 5: why the engine's table stages are right (engine4/engine5, "three-bit tile summaries").

   Above the stored base, the GPU runs stages B, B+1, ... fed the base word w once per period. For
   the six "table" stages it does not run them event by event to find where each tile starts:
   for stage B+k and a fixed tile (a fixed stretch of base positions), it looks up the 3-bit
   summary of what reaches that stage during the tile in period p, and the table has one row per
   p mod 4^k. Then a prefix scan of the summaries gives every tile's entry state. This file proves
   the facts that scheme rests on, for any word w and any number of stages:

     feedL_return      stages fed any word 4^k times (k stages) return to their state
     tstate_mod        so the k stages below stage B+k are in the same state at the start of a
                       tile in period p and in period p mod 4^k
     tile_summ_mod     hence the summary of what reaches stage B+k during a tile depends only on
                       p mod 4^k (the table's row)
     scan_ok           the entry state of a stage at a tile is its state at the period start
                       moved by the composed summaries of the tiles before it (the prefix scan)
     level_return      stage B+k is back at its state after 4^(k+1) periods (the engine's check
                       of each table level)

   The 3-bit summaries are Period.summ (feed1_summ, summ_app); the bit-sliced kernel's formulas are
   Period.bitslice_ok. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Counter Sweep Period.

Lemma rep_add : forall {X} a b (w : list X), rep (a + b) w = rep a w ++ rep b w.
Proof. intros X a b w. induction a as [| a IH]; [reflexivity |]. simpl. rewrite IH, app_assoc. reflexivity. Qed.

Lemma rep_mul : forall {X} a b (w : list X), rep (a * b) w = rep a (rep b w).
Proof.
  intros X a b w. induction a as [| a IH]; [reflexivity |].
  simpl. rewrite rep_add, IH. reflexivity.
Qed.

(* k stages fed any word 4^k times come back *)
Theorem feedL_return : forall T w, fst (feedL T (rep (4 ^ length T) w)) = T.
Proof.
  induction T as [| q T IH] using rev_ind; intros w; [reflexivity |].
  rewrite feedL_app_stages, length_app. simpl length. rewrite Nat.add_1_r.
  rewrite Nat.pow_succ_r', rep_mul.
  rewrite (feedL_rep 4 T (rep (4 ^ length T) w) (IH w)).
  cbn [fst snd feedL]. rewrite feed1_rep4. reflexivity.
Qed.

(* the state of the stages T at a point of period p: after p whole periods and the prefix pre *)
Definition tstate (T : list Q) (w : list Sg) (p : nat) (pre : list Sg) : list Q :=
  fst (feedL T (rep p w ++ pre)).

Lemma tstate_period : forall T w p pre, tstate T w (4 ^ length T + p) pre = tstate T w p pre.
Proof.
  intros T w p pre. unfold tstate.
  rewrite rep_add, <- app_assoc, feedL_app_word. cbn [fst]. rewrite feedL_return. reflexivity.
Qed.

Theorem tstate_mod : forall T w p pre, tstate T w p pre = tstate T w (p mod 4 ^ length T) pre.
Proof.
  intros T w p pre.
  assert (HN : 4 ^ length T <> 0) by (apply Nat.pow_nonzero; discriminate).
  rewrite (Nat.div_mod p (4 ^ length T) HN) at 1.
  generalize (p / 4 ^ length T) as m. intros m.
  induction m as [| m IH].
  - rewrite Nat.mul_0_r. reflexivity.
  - replace (4 ^ length T * S m + p mod 4 ^ length T) with (4 ^ length T + (4 ^ length T * m + p mod 4 ^ length T)) by lia.
    rewrite tstate_period. exact IH.
Qed.

(* what reaches the stage above T during the tile, in period p, as a 3-bit summary *)
Definition tile_summ (T : list Q) (w : list Sg) (p : nat) (pre tile : list Sg) : summ3 :=
  summ (snd (feedL (tstate T w p pre) tile)).

Theorem tile_summ_mod : forall T w p pre tile,
  tile_summ T w p pre tile = tile_summ T w (p mod 4 ^ length T) pre tile.
Proof. intros. unfold tile_summ. rewrite tstate_mod. reflexivity. Qed.

(* the prefix scan: the stage q above T, at the start of the tile after pre, in period p *)
Lemma feedL_out_app : forall S u v,
  summ (snd (feedL S (u ++ v))) = comp3 (summ (snd (feedL S u))) (summ (snd (feedL (fst (feedL S u)) v))).
Proof. intros S u v. rewrite feedL_app_word. cbn [snd]. apply summ_app. Qed.

Theorem scan_ok : forall T q w p pre,
  fst (feed1 q (snd (feedL (tstate T w p []) pre))) = apply3 (summ (snd (feedL (tstate T w p []) pre))) q.
Proof. intros. apply feed1_summ. Qed.

(* the same with the tiles before it given one by one: compose their summaries *)
Fixpoint scan (T : list Q) (w : list Sg) (p : nat) (done : list Sg) (tiles : list (list Sg)) : summ3 :=
  match tiles with
  | [] => id3
  | t :: ts => comp3 (tile_summ T w p done t) (scan T w p (done ++ t) ts)
  end.

Theorem scan_tiles : forall tiles T w p done,
  scan T w p done tiles = summ (snd (feedL (tstate T w p done) (concat tiles))).
Proof.
  induction tiles as [| t ts IH]; intros T w p done.
  - simpl. rewrite feedL_nil. reflexivity.
  - cbn [scan concat]. rewrite IH, feedL_out_app. unfold tile_summ. f_equal. f_equal. f_equal.
    unfold tstate. rewrite app_assoc, feedL_app_word. reflexivity.
Qed.

(* the table rows: the entry state of stage q at the tile after the tiles before it *)
Corollary entry_state : forall T q w p tiles,
  fst (feed1 q (snd (feedL (tstate T w p []) (concat tiles)))) = apply3 (scan T w p [] tiles) q.
Proof. intros. rewrite scan_tiles. apply feed1_summ. Qed.

(* each table level returns: the stage above T, with T, after 4^(k+1) periods *)
Corollary level_return : forall T q w, fst (feedL (T ++ [q]) (rep (4 ^ S (length T)) w)) = T ++ [q].
Proof.
  intros T q w. replace (S (length T)) with (length (T ++ [q])) by (rewrite length_app; simpl; lia).
  apply feedL_return.
Qed.
