(* Reachability between configurations, and the link from run (computation) to it. *)

From Stdlib Require Import List NArith PArith.
Import ListNotations.
From BB6 Require Import TM.

Inductive reaches : Conf -> Conf -> Prop :=
| reaches_refl : forall c, reaches c c
| reaches_step : forall c c' c'', step c = Some c' -> reaches c' c'' -> reaches c c''.

Lemma reaches_trans : forall a b c, reaches a b -> reaches b c -> reaches a c.
Proof.
  intros a b c H1 H2. induction H1 as [x | x y z S _ IH].
  - exact H2.
  - eapply reaches_step; [exact S | exact (IH H2)].
Qed.

Lemma run_pos_reaches : forall p c c', run_pos p c = Some c' -> reaches c c'.
Proof.
  induction p as [q IH | q IH |]; intros c c' H; simpl in H.
  - destruct (step c) as [c1 |] eqn:E1; [| discriminate].
    destruct (run_pos q c1) as [c2 |] eqn:E2; [| discriminate].
    eapply reaches_step; [exact E1 |].
    eapply reaches_trans; [exact (IH _ _ E2) | exact (IH _ _ H)].
  - destruct (run_pos q c) as [c2 |] eqn:E2; [| discriminate].
    eapply reaches_trans; [exact (IH _ _ E2) | exact (IH _ _ H)].
  - eapply reaches_step; [exact H | apply reaches_refl].
Qed.

Lemma run_reaches : forall n c c', run n c = Some c' -> reaches c c'.
Proof.
  intros [| p] c c' H; simpl in H.
  - injection H as <-. apply reaches_refl.
  - exact (run_pos_reaches p c c' H).
Qed.

(* The machine halts from c: it reaches a configuration with no next step. *)
Definition halts (c : Conf) : Prop := exists c', reaches c c' /\ step c' = None.

Lemma reaches_halts : forall c c', reaches c c' -> halts c' -> halts c.
Proof.
  intros c c' R [d [R' S]]. exists d. split; [exact (reaches_trans _ _ _ R R') | exact S].
Qed.
