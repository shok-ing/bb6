(* The conditional theorem for the real machine, from the blank tape.

   After the anchor and the first sweep (VisitSweep.anchor_to_349), the machine is at the start of
   sweep 350 with the wall b^4 (two Q0 pairs), counter pairs Q3 Q0 Q2^163 and the tail tail_1. Split
   at any cut c, that is the hybrid state (false, 2, Q3 Q0 Q2^(c-2), (ab)^(165-c) tail_1). So:

     machine_halts_if: if the hybrid checker (Hybrid.hrun2) reaches HHalt from there, the machine
     halts from the blank tape.

   What is left outside Rocq is only the value of that computation: about 10^20 sweeps, which is
   the GPU run. real_check_1349 runs the checker for 1,000 sweeps from there and confirms the result
   is exactly the machine's configuration at bounce 1,349 (7,474,195 steps from blank). *)

From Stdlib Require Import List NArith Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Counter Sweep Visits VisitSweep Hybrid Fallback.

Definition real_C (c : nat) : list Q := Q3 :: Q0 :: repeat Q2 (c - 2).
Definition real_L (c : nat) : list bool := pairs (repeat Q2 (165 - c)) ++ tail 1.

Lemma real_start : forall c, 2 <= c <= 165 ->
  hconf false 2 (real_C c) (real_L c) = start false (Q0 :: Q0 :: Q3 :: Q0 :: repeat Q2 163) tail_1.
Proof.
  intros c Hc. unfold hconf, real_C, real_L. rewrite start_app.
  assert (E : repeat Q2 163 = repeat Q2 (c - 2) ++ repeat Q2 (165 - c))
    by (rewrite <- repeat_app; f_equal; lia).
  rewrite E. reflexivity.
Qed.

Theorem machine_halts_if : forall c n cm lf tgt, 2 <= c <= 165 ->
  hrun2 n cm lf tgt false 2 (real_C c) (real_L c) = HHalt -> halts blank.
Proof.
  intros c n cm lf tgt Hc H.
  apply (reaches_halts _ _ anchor_to_349).
  rewrite <- (real_start c Hc). exact (hrun2_halt _ _ _ _ _ _ _ _ H).
Qed.

(* cross-check: 1,000 sweeps of the checker on the real machine, with the cut at 150 *)
Lemma real_check_1349 :
  match hrun2 1000 40 200000 150 false 2 (real_C 150) (real_L 150) with
  | HNext o kk cc ll => run 7474195%N blank = Some (hconf o kk cc ll)
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(* the same for the engine-style run (Fallback.prun: GPU stages period by period, the CPU on what they
   send up, deep disturbances redone bounce by bounce) *)
Theorem machine_halts_if_engine : forall c p cm lf tgt tgt2 B M, 2 <= c <= 165 ->
  prun p cm lf tgt tgt2 B M false 2 (real_C c) (real_L c) = HHalt -> halts blank.
Proof.
  intros c p cm lf tgt tgt2 B M Hc H.
  apply (reaches_halts _ _ anchor_to_349).
  rewrite <- (real_start c Hc). exact (prun_halt _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
