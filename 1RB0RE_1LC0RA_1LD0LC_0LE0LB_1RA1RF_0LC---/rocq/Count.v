(* Exact step counts: "the machine goes from c to c' in exactly n steps", and its composition.

   rc n c c'      run n c = Some c' (n steps, none of them the halting transition)
   halts_at n c   after exactly n steps the machine is in a configuration with no transition
                  (in the busy beaver convention, which also counts the final undefined
                  transition, that is n + 1 steps) *)

From Stdlib Require Import List NArith PArith Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach.

Fixpoint stepsn (n : nat) (c : Conf) : option Conf :=
  match n with
  | O => Some c
  | S n' => match step c with Some c' => stepsn n' c' | None => None end
  end.

Lemma stepsn_add : forall a b c,
  stepsn (a + b) c = match stepsn a c with Some c' => stepsn b c' | None => None end.
Proof.
  induction a as [| a IH]; intros b c; [reflexivity |].
  simpl. destruct (step c) as [c1 |]; [apply IH | reflexivity].
Qed.

Lemma run_pos_stepsn : forall p c, run_pos p c = stepsn (Pos.to_nat p) c.
Proof.
  induction p as [p IH | p IH |]; intros c.
  - rewrite Pos2Nat.inj_xI. cbn [run_pos stepsn]. destruct (step c) as [c1 |]; [| reflexivity].
    replace (2 * Pos.to_nat p) with (Pos.to_nat p + Pos.to_nat p) by lia.
    rewrite stepsn_add, IH. destruct (stepsn (Pos.to_nat p) c1); [apply IH | reflexivity].
  - rewrite Pos2Nat.inj_xO. cbn [run_pos].
    replace (2 * Pos.to_nat p) with (Pos.to_nat p + Pos.to_nat p) by lia.
    rewrite stepsn_add, IH. destruct (stepsn (Pos.to_nat p) c); [apply IH | reflexivity].
  - rewrite Pos2Nat.inj_1. cbn. destruct (step c); reflexivity.
Qed.

Lemma run_stepsn : forall n c, run n c = stepsn (N.to_nat n) c.
Proof. intros [| p] c; [reflexivity | apply run_pos_stepsn]. Qed.

Definition rc (n : N) (c c' : Conf) : Prop := run n c = Some c'.

Lemma rc_refl : forall c, rc 0 c c.
Proof. reflexivity. Qed.

Lemma rc_trans : forall a b c1 c2 c3, rc a c1 c2 -> rc b c2 c3 -> rc (a + b) c1 c3.
Proof.
  unfold rc. intros a b c1 c2 c3 H1 H2. rewrite run_stepsn in *.
  rewrite N2Nat.inj_add, stepsn_add, H1. exact H2.
Qed.

Lemma rc_reaches : forall n c c', rc n c c' -> reaches c c'.
Proof. intros n c c' H. exact (run_reaches n c c' H). Qed.

Definition halts_at (n : N) (c : Conf) : Prop := exists c', rc n c c' /\ step c' = None.

Lemma rc_halts_at : forall a b c c', rc a c c' -> halts_at b c' -> halts_at (a + b) c.
Proof.
  intros a b c c' H [d [Hd Hs]]. exists d. split; [exact (rc_trans _ _ _ _ _ H Hd) | exact Hs].
Qed.

Lemma halts_at_halts : forall n c, halts_at n c -> halts c.
Proof. intros n c [d [Hd Hs]]. exists d. split; [exact (rc_reaches _ _ _ Hd) | exact Hs]. Qed.
