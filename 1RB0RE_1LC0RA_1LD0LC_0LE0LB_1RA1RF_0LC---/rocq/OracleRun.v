(* The GPU as an oracle: what is proved if the GPU's records are trusted, and nothing else is.

   The engine runs the low stages Low; each record it produces says: over these n bounces, Low ends
   in the states Low', sends the word w up to the CPU stages, and its stages are visited V times.
   As a claim about the stage model that is

     ok_claim n odd Low w V Low'  :=  bounces Low (inp odd n) = (Low', w)  /\  V = bvis Low (inp odd n)

   for any n (a whole period of the base, or less). The checker prunO does everything else
   itself: the CPU stages and the literal tape (EngineCount.sfoldN), the wall (binary, k : N), and
   the step count in closed form (wsumC, kC, oddC: no unary numbers, whatever n is). So it can run
   on the production records as extracted code.

     oracle_step   one record: if its claim holds, the checker's count is the exact number of
                   machine steps from the configuration before to the one after
     prunO_sound   a list of records, each claim holding for the state the checker is in: the
                   checker's total count is exact
     claim_first   the engine's first record starts at bounce 348, one bounce before the proved
                   starting point; it is turned into the claim for the rest of that period *)

From Stdlib Require Import List NArith ZArith Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Wall Sweep VisitSweep Hybrid Period PeriodLink Stream
  CountSweep ClockSweep HybridCount EngineCount RealMachine RealCount.

(* ---------- the wall over n bounces, in closed form ---------- *)

Lemma wsum_SS : forall n odd k, wsum (S (S n)) odd k = (2 * k + (if odd then 1 else 0) + wsum n odd (S k))%nat.
Proof. intros n odd k. destruct odd; cbn [wsum kwall negb]; lia. Qed.

Lemma wsum_aux : forall m r odd k, (r < 2)%nat ->
  Z.of_nat (wsum (2 * m + r) odd k)
  = (Z.of_nat (2 * m + r) * Z.of_nat k + (Z.of_nat m * Z.of_nat m
     + (if odd then Z.of_nat r * Z.of_nat m else (Z.of_nat r - 1) * Z.of_nat m)))%Z.
Proof.
  induction m as [| m IH]; intros r odd k Hr.
  - destruct r as [| [| r]]; [| | lia].
    + change (2 * 0 + 0)%nat with 0%nat. cbn [wsum]. change (Z.of_nat 0) with 0%Z. destruct odd; ring.
    + change (2 * 0 + 1)%nat with 1%nat. cbn [wsum]. rewrite Nat.add_0_r.
      change (Z.of_nat 1) with 1%Z. change (Z.of_nat 0) with 0%Z. destruct odd; ring.
  - replace (2 * S m + r)%nat with (S (S (2 * m + r))) by lia.
    rewrite wsum_SS, !Nat2Z.inj_add, IH by exact Hr.
    destruct odd; rewrite ?Nat2Z.inj_succ, ?Nat2Z.inj_add, ?Nat2Z.inj_mul; nia.
Qed.

Definition wextZ (nz : Z) (odd : bool) : Z :=
  (nz / 2 * (nz / 2) + (if odd then nz mod 2 * (nz / 2) else (nz mod 2 - 1) * (nz / 2)))%Z.

(* the wall pairs summed over n bounces, from k at the start *)
Definition wsumC (nz : Z) (odd : bool) (kz : Z) : Z := (nz * kz + wextZ nz odd)%Z.

Theorem wsum_closed : forall n odd k, Z.of_nat (wsum n odd k) = wsumC (Z.of_nat n) odd (Z.of_nat k).
Proof.
  intros n odd k.
  pose proof (Nat.div_mod n 2 ltac:(discriminate)) as Hn.
  pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)) as Hr.
  rewrite Hn at 1. rewrite (wsum_aux (n / 2) (n mod 2) odd k Hr).
  unfold wsumC, wextZ. rewrite <- Hn.
  rewrite Nat2Z.inj_div, Nat2Z.inj_mod. reflexivity.
Qed.

(* the wall size and parity after n bounces *)
Definition kC (nz : Z) (odd : bool) (k : N) : N := (k + Z.to_N (if odd then (nz + 1) / 2 else nz / 2))%N.
Definition oddC (nz : Z) (odd : bool) : bool := xorb odd (Z.odd nz).

Lemma kC_ok : forall n odd k, N.to_nat (kC (Z.of_nat n) odd k) = kafter n odd (N.to_nat k).
Proof.
  induction n as [| n IH]; intros odd k.
  - unfold kC. destruct odd; cbn [kafter]; replace (Z.of_nat 0) with 0%Z by reflexivity; simpl; rewrite N.add_0_r; reflexivity.
  - cbn [kafter]. rewrite <- (Nat2N.id (kwall odd (N.to_nat k))), <- IH.
    unfold kC. rewrite Nat2Z.inj_succ. unfold Z.succ. destruct odd; cbn [negb kwall].
    + replace (Z.of_nat n + 1 + 1)%Z with (Z.of_nat n + 1 * 2)%Z by lia.
      rewrite Z.div_add, Z2N.inj_add by (try apply Z.div_pos; lia).
      rewrite !N2Nat.inj_add, Nat2N.id. change (N.to_nat (Z.to_N 1)) with 1%nat. lia.
    + rewrite N2Nat.id. reflexivity.
Qed.

Lemma oddC_ok : forall n odd, oddC (Z.of_nat n) odd = oddafter n odd.
Proof.
  induction n as [| n IH]; intros odd; [unfold oddC; destruct odd; reflexivity |].
  cbn [oddafter]. rewrite <- IH. unfold oddC.
  rewrite Nat2Z.inj_succ, Z.odd_succ, <- Z.negb_odd.
  destruct odd, (Z.odd (Z.of_nat n)); reflexivity.
Qed.

(* ---------- one GPU record ---------- *)

(* the record's claim: over n bounces the low stages Low end in Low', send w up, are visited V times *)
Definition ok_claim (n : nat) (odd : bool) (Low : list Q) (w : list Sg) (V : N) (Low' : list Q) : Prop :=
  bounces Low (inp odd n) = (Low', w) /\ V = N.of_nat (bvis Low (inp odd n)).

(* the steps of those n bounces, from the record and the CPU's sum D *)
Definition ocnt (nz : Z) (odd : bool) (k : N) (Low Low' : list Q) (V : N) (D : Z) : Z :=
  (26 * wsumC nz odd (Z.of_N k) + 26 * Z.of_N V + 4 * (bsum Low' - bsum Low) - 3 * nz + D)%Z.

Theorem oracle_step : forall cm lf tgt n odd k Low Up L w V Low' D Up2 L2,
  (2 <= N.to_nat k)%nat -> Up <> [] -> ok_claim n odd Low w V Low' ->
  sfoldN cm lf tgt w Up L 0 = UNextN D Up2 L2 ->
  exists N, Z.of_N N = ocnt (Z.of_nat n) odd k Low Low' V D
    /\ rc N (hconf odd (N.to_nat k) (Low ++ Up) L)
            (hconf (oddC (Z.of_nat n) odd) (N.to_nat (kC (Z.of_nat n) odd k)) (Low' ++ Up2) L2).
Proof.
  intros cm lf tgt n odd k Low Up L w V Low' D Up2 L2 Hk HU [Hb HV] H.
  assert (H2 : sfoldN cm lf tgt (snd (bounces Low (inp odd n))) Up L 0 = UNextN D Up2 L2) by (rewrite Hb; exact H).
  destruct (stream_nextN n cm lf tgt odd (N.to_nat k) Low Up L 0 D Up2 L2 Hk HU H2) as [N [EN R]].
  rewrite Hb in EN, R. cbn [fst] in EN, R.
  exists N. split.
  - rewrite EN. unfold ocnt. rewrite wsum_closed, HV, N_nat_Z, nat_N_Z. lia.
  - rewrite kC_ok, oddC_ok. exact R.
Qed.

(* ---------- the checker over a list of records ---------- *)

Definition orec : Type := (Z * list Sg * N * list Q)%type.

(* stop = 0: all records done; otherwise why it stopped, with the state at the start of that record *)
Inductive ores := ORes (stop : nat) (acc : N) (odd : bool) (k : N) (Low Up : list Q) (L : list bool).

Fixpoint prunO (cm lf tgt : nat) (recs : list orec) (odd : bool) (k : N) (Low Up : list Q) (L : list bool) (acc : N) : ores :=
  match recs with
  | [] => ORes 0 acc odd k Low Up L
  | (nz, w, V, Low') :: recs' =>
      if N.ltb k 2 then ORes 1 acc odd k Low Up L else
      match Up with
      | [] => ORes 2 acc odd k Low Up L
      | _ :: _ =>
          match sfoldN cm lf tgt w Up L 0 with
          | UNextN Dc Up2 L2 =>
              prunO cm lf tgt recs' (oddC nz odd) (kC nz odd k) Low' Up2 L2 (acc + Z.to_N (ocnt nz odd k Low Low' V Dc))
          | UHaltN => ORes 3 acc odd k Low Up L
          | UStuckN c => ORes (4 + c) acc odd k Low Up L
          end
      end
  end.

(* every record's claim holds for the state the checker is in when it reads it *)
Fixpoint all_ok (cm lf tgt : nat) (recs : list orec) (odd : bool) (k : N) (Low Up : list Q) (L : list bool) : Prop :=
  match recs with
  | [] => True
  | (nz, w, V, Low') :: recs' =>
      (exists n, Z.of_nat n = nz /\ ok_claim n odd Low w V Low') /\
      match sfoldN cm lf tgt w Up L 0 with
      | UNextN Dc Up2 L2 => all_ok cm lf tgt recs' (oddC nz odd) (kC nz odd k) Low' Up2 L2
      | _ => True
      end
  end.

Theorem prunO_sound : forall recs cm lf tgt odd k Low Up L acc s acc' odd' k' Low2 Up' L',
  all_ok cm lf tgt recs odd k Low Up L ->
  prunO cm lf tgt recs odd k Low Up L acc = ORes s acc' odd' k' Low2 Up' L' ->
  exists d, acc' = (acc + d)%N /\ rc d (hconf odd (N.to_nat k) (Low ++ Up) L) (hconf odd' (N.to_nat k') (Low2 ++ Up') L').
Proof.
  induction recs as [| [[[nz w] V] Low'] recs IH];
    intros cm lf tgt odd k Low Up L acc s acc' odd' k' Low2 Up' L' HA H; cbn [prunO all_ok] in HA, H.
  - injection H as <- <- <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl].
  - destruct HA as [[n [Hn Hc]] HR].
    destruct (N.ltb k 2) eqn:Ek.
    { injection H as <- <- <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl]. }
    assert (Hk : (2 <= N.to_nat k)%nat).
    { apply N.ltb_ge in Ek. apply N2Z.inj_le in Ek. rewrite <- N_nat_Z in Ek. change (Z.of_N 2) with 2%Z in Ek. lia. }
    destruct Up as [| u0 Up0] eqn:EU.
    { injection H as <- <- <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl]. }
    rewrite <- EU in *.
    assert (HU : Up <> []) by (rewrite EU; discriminate).
    destruct (sfoldN cm lf tgt w Up L 0) as [D Up2 L2 | | c] eqn:ES.
    + subst nz.
      destruct (oracle_step cm lf tgt n odd k Low Up L w V Low' D Up2 L2 Hk HU Hc ES) as [N [EN R]].
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR H) as [d2 [Hd2 R2]].
      exists (N + d2)%N. split; [rewrite Hd2, <- EN, N2Z.id; lia | exact (rc_trans _ _ _ _ _ R R2)].
    + injection H as <- <- <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl].
    + injection H as <- <- <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl].
Qed.

(* ---------- the engine's first record ---------- *)

(* peeling one bounce off a record's claim *)
Lemma claim_cons : forall n odd Low w V Low', ok_claim (S n) odd Low w V Low' ->
  ok_claim n (negb odd) (new_states (inj odd) Low)
           (match sig_after (inj odd) Low with SN => w | _ => tl w end)
           (V - N.of_nat (vis (inj odd) Low))%N Low'.
Proof.
  intros n odd Low w V Low' [Hb HV].
  cbn [inp bounces bvis] in Hb, HV.
  change (fst (upd (inj odd) Low)) with (new_states (inj odd) Low) in Hb.
  change (snd (upd (inj odd) Low)) with (sig_after (inj odd) Low) in Hb.
  destruct (bounces (new_states (inj odd) Low) (inp (negb odd) n)) as [Lw ww] eqn:EB.
  cbn [fst snd] in Hb. injection Hb as <- Ew.
  split.
  - rewrite EB. f_equal. destruct (sig_after (inj odd) Low); rewrite <- Ew; reflexivity.
  - rewrite HV, Nat2N.inj_add. lia.
Qed.

(* the anchor (bounce 348): stage 0 = Q3, the other S0 - 1 low stages fresh; bounce 349 (odd,
   input O0) passes all of them and leaves Q3 Q0 Q2 ... *)
Definition low0 (S0 : nat) : list Q := Q3 :: repeat Q2 (S0 - 1).
Definition low1 (S0 : nat) : list Q := Q3 :: Q0 :: repeat Q2 (S0 - 2).

Lemma pass_Q2 : forall m, upd SO0 (repeat Q2 m) = (repeat Q2 m, SO0).
Proof. induction m as [| m IH]; [reflexivity |]. cbn [repeat upd stage fst snd]. rewrite IH. reflexivity. Qed.

Lemma vis_Q2 : forall m, vis SO0 (repeat Q2 m) = m.
Proof. induction m as [| m IH]; [reflexivity |]. cbn [repeat vis stage snd]. rewrite IH. reflexivity. Qed.

Lemma bounce_349 : forall S0, (2 <= S0)%nat ->
  new_states (inj true) (low0 S0) = low1 S0 /\ sig_after (inj true) (low0 S0) = SO0 /\ vis (inj true) (low0 S0) = S0.
Proof.
  intros S0 HS. destruct S0 as [| [| S0]]; [lia | lia |].
  unfold low0, low1, new_states, sig_after. replace (S (S S0) - 1)%nat with (S S0) by lia.
  replace (S (S S0) - 2)%nat with S0 by lia.
  cbn [repeat upd stage fst snd inj]. rewrite pass_Q2. cbn [fst snd].
  split; [reflexivity | split; [reflexivity |]].
  cbn [vis inj stage snd]. rewrite vis_Q2. reflexivity.
Qed.

(* the engine's first record covers bounces 349 .. 348 + n; the checker starts after bounce 349 *)
Definition first_rec (S0 : nat) (r : orec) : orec :=
  let '(nz, w, V, Low') := r in ((nz - 1)%Z, tl w, (V - N.of_nat S0)%N, Low').

Lemma first_rec_ok : forall S0 n w V Low', (2 <= S0)%nat ->
  ok_claim (S n) true (low0 S0) w V Low' ->
  ok_claim n false (low1 S0) (tl w) (V - N.of_nat S0)%N Low'.
Proof.
  intros S0 n w V Low' HS H.
  destruct (bounce_349 S0 HS) as [E1 [E2 E3]].
  pose proof (claim_cons n true (low0 S0) w V Low' H) as C.
  rewrite E1, E2, E3 in C. exact C.
Qed.

(* the checker started on the engine's records for the real machine *)
Lemma all_ok_first : forall S0 cm lf tgt r1 recs n1 c,
  (2 <= S0)%nat ->
  (let '(nz, w, V, Low') := r1 in Z.of_nat (S n1) = nz /\ ok_claim (S n1) true (low0 S0) w V Low') ->
  (let '(nz, w, V, Low') := first_rec S0 r1 in
   match sfoldN cm lf tgt w (repeat Q2 (c - S0)) (real_L c) 0 with
   | UNextN Dc Up2 L2 => all_ok cm lf tgt recs (oddC nz false) (kC nz false 2) Low' Up2 L2
   | _ => True
   end) ->
  all_ok cm lf tgt (first_rec S0 r1 :: recs) false 2 (low1 S0) (repeat Q2 (c - S0)) (real_L c).
Proof.
  intros S0 cm lf tgt [[[nz w] V] Low'] recs n1 c HS [Hn Hc] HR.
  cbn [first_rec all_ok] in HR |- *. split; [| exact HR].
  exists n1. split; [lia | exact (first_rec_ok S0 n1 w V Low' HS Hc)].
Qed.

Theorem machine_oracle : forall S0 c cm lf tgt r1 recs n1 s acc odd' k' Low2 Up' L',
  (2 <= S0)%nat -> (S0 < c <= 165)%nat ->
  (let '(nz, w, V, Low') := r1 in Z.of_nat (S n1) = nz /\ ok_claim (S n1) true (low0 S0) w V Low') ->
  all_ok cm lf tgt (first_rec S0 r1 :: recs) false 2 (low1 S0) (repeat Q2 (c - S0)) (real_L c) ->
  prunO cm lf tgt (first_rec S0 r1 :: recs) false 2 (low1 S0) (repeat Q2 (c - S0)) (real_L c) 0
    = ORes s acc odd' k' Low2 Up' L' ->
  rc (773919 + acc) blank (hconf odd' (N.to_nat k') (Low2 ++ Up') L').
Proof.
  intros S0 c cm lf tgt r1 recs n1 s acc odd' k' Low2 Up' L' HS Hc H1 HA H.
  destruct (prunO_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA H) as [d [Hd R]].
  assert (EC : low1 S0 ++ repeat Q2 (c - S0) = real_C c).
  { unfold low1, real_C. cbn [app]. f_equal. f_equal. rewrite <- repeat_app. f_equal. lia. }
  rewrite EC in R. change (N.to_nat 2) with 2%nat in R.
  rewrite Hd, N.add_0_l.
  exact (rc_trans _ _ _ _ _ (real_startN c ltac:(lia)) R).
Qed.
