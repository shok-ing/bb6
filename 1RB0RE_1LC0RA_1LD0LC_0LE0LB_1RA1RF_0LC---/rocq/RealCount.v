(* The conditional theorem for the real machine, with the exact halting step.

   From the blank tape the machine reaches the first hybrid configuration (the start of sweep 350,
   RealMachine.real_start) in exactly 773,919 steps: 768,762 to the anchor at bounce 348
   (Visits.anchor_exact) and 5,157 for the visit sweep that follows (VisitSweep.first_sweep). So:

     machine_halts_at_if         if the counted checker (HybridCount.hrun2N) reports a halt after m
                                 steps, the machine halts from blank after exactly 773,919 + m steps
     machine_halts_at_if_engine  the same for the counted engine run (EngineCount.prunN)

   (halts_at counts the steps up to the configuration with no transition; the busy beaver
   convention adds one for that last undefined transition.)

   Cross-checks against the literal machine run from blank: 1,000 sweeps of hrun2N and 4 periods
   (1,024 bounces) of prunN, each landing on exactly the configuration the machine is in after
   773,919 plus the reported number of steps. *)

From Stdlib Require Import List NArith Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Sweep Visits VisitSweep Hybrid Fallback RealMachine
  HybridCount EngineCount.

Lemma real_startN : forall c, (2 <= c <= 165)%nat -> rc 773919 blank (hconf false 2 (real_C c) (real_L c)).
Proof.
  intros c Hc. rewrite (real_start c Hc).
  change 773919%N with (768762 + 5157)%N.
  exact (rc_trans _ _ _ _ _ anchor_exact first_sweep).
Qed.

Theorem machine_halts_at_if : forall c n cm lf tgt m, (2 <= c <= 165)%nat ->
  hrun2N n cm lf tgt false 2 (real_C c) (real_L c) 0 = HHaltN m -> halts_at (773919 + m) blank.
Proof.
  intros c n cm lf tgt m Hc H.
  exact (rc_halts_at _ _ _ _ (real_startN c Hc) (hrun2N_halts_at _ _ _ _ _ _ _ _ _ H)).
Qed.

Theorem machine_halts_at_if_engine : forall c p cm lf tgt tgt2 B M m, (2 <= c <= 165)%nat ->
  prunN p cm lf tgt tgt2 B M false 2 (real_C c) (real_L c) 0 = HHaltN m -> halts_at (773919 + m) blank.
Proof.
  intros c p cm lf tgt tgt2 B M m Hc H.
  exact (rc_halts_at _ _ _ _ (real_startN c Hc) (prunN_halts_at _ _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(* 1,000 sweeps with the cut at 150: 773,919 + 6,700,276 = 7,474,195 steps, bounce 1,349 *)
Lemma real_check_1349N :
  match hrun2N 1000 40 200000 150 false 2 (real_C 150) (real_L 150) 0 with
  | HNextN m o kk cc ll => m = 6700276%N /\ run (773919 + m) blank = Some (hconf o kk cc ll)
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

(* 4 engine periods (4 base + 4 middle GPU stages, 1,024 bounces): 773,919 + 7,019,098 steps *)
Lemma real_check_engine :
  match prunN 4 40 200000 150 150 4 4 false 2 (real_C 150) (real_L 150) 0 with
  | HNextN m o kk cc ll => m = 7019098%N /\ run (773919 + m) blank = Some (hconf o kk cc ll)
  | _ => False
  end.
Proof. vm_compute. split; reflexivity. Qed.
