(* The partner machine 1RB0RA_0RC0RE_1LD1LF_1LE0LC_1RA0LD_0RA--- (holdout of the same table).

   Its table, mirrored and with its states renamed (A B C D E F -> C D E A B F), is this machine's
   (TM.delta), so its run from the blank tape is this machine's run from the blank tape started in
   state C, mirrored (step_mirror, run_mirror, halts_at_mirror). From there it reaches the start of a
   sweep in the checker's form after exactly 775,178 steps (partner_startN, by computation): the same
   wall and counter as this machine at bounce 349, and its own cells from pair 140 on (Lp: this
   machine's tail with 1010 inserted). So the extracted checker applies to it unchanged:
   partner_halts_oracle is machine_halts_oracle for the partner. *)

From Stdlib Require Import List NArith Bool Lia.
Import ListNotations.
From BB6 Require Import TM Count Counter Sweep Hybrid RealMachine OracleRun OracleHalt.

Definition deltaX (s : St) (x : bool) : option (bool * Dir * St) :=
  match s, x with
  | A, false => Some (true,  R, B) | A, true => Some (false, R, A)
  | B, false => Some (false, R, C) | B, true => Some (false, R, E)
  | C, false => Some (true,  L, D) | C, true => Some (true,  L, F)
  | D, false => Some (true,  L, E) | D, true => Some (false, L, C)
  | E, false => Some (true,  R, A) | E, true => Some (false, L, D)
  | F, false => Some (false, R, A) | F, true => None
  end.

Definition stepX (c : Conf) : option Conf :=
  match deltaX (st c) (hd c) with
  | None => None
  | Some (w, L, s') => let (h, l') := pop (lt c) in Some (mk s' l' h (w :: rt c))
  | Some (w, R, s') => let (h, r') := pop (rt c) in Some (mk s' (w :: lt c) h r')
  end.

Fixpoint run_posX (p : positive) (c : Conf) : option Conf :=
  match p with
  | xH => stepX c
  | xO q => match run_posX q c with Some c' => run_posX q c' | None => None end
  | xI q => match stepX c with
            | Some c1 => match run_posX q c1 with Some c2 => run_posX q c2 | None => None end
            | None => None
            end
  end.

Definition runX (n : N) (c : Conf) : option Conf :=
  match n with N0 => Some c | Npos p => run_posX p c end.

Definition halts_atX (n : N) (c : Conf) : Prop := exists c', runX n c = Some c' /\ stepX c' = None.

Definition fP (s : St) : St := match s with A => C | B => D | C => E | D => A | E => B | F => F end.

Definition mirror (c : Conf) : Conf := mk (fP (st c)) (rt c) (hd c) (lt c).

Lemma step_mirror : forall c, step (mirror c) = option_map mirror (stepX c).
Proof.
  intros [s l h r]. unfold step, stepX, mirror. cbn [st lt hd rt].
  destruct s, h; cbn; try destruct (pop l); try destruct (pop r); reflexivity.
Qed.

Lemma run_pos_mirror : forall p c, run_pos p (mirror c) = option_map mirror (run_posX p c).
Proof.
  induction p as [q IH | q IH |]; intros c; cbn [run_pos run_posX].
  - rewrite step_mirror. destruct (stepX c) as [c1 |]; cbn [option_map]; [| reflexivity].
    rewrite IH. destruct (run_posX q c1) as [c2 |]; cbn [option_map]; [exact (IH c2) | reflexivity].
  - rewrite IH. destruct (run_posX q c) as [c1 |]; cbn [option_map]; [exact (IH c1) | reflexivity].
  - exact (step_mirror c).
Qed.

Lemma run_mirror : forall n c, run n (mirror c) = option_map mirror (runX n c).
Proof. intros [| p] c; [reflexivity | exact (run_pos_mirror p c)]. Qed.

Lemma halts_at_mirror : forall n c, halts_at n (mirror c) -> halts_atX n c.
Proof.
  intros n c [c' [Hr Hs]]. unfold rc in Hr. rewrite run_mirror in Hr.
  destruct (runX n c) as [d |] eqn:E; cbn [option_map] in Hr; [| discriminate].
  injection Hr as <-. exists d. split; [exact E |].
  rewrite step_mirror in Hs. destruct (stepX d); [discriminate | reflexivity].
Qed.

Definition Lp : list bool := [
    false; true; false; false; true; true; false; true; false; false; true; true; false; true; false; false;
    true; true; false; true; false; false; true; true; false; true; false; false; true; true; false; true;
    false; false; true; true; false; true; false; false; true; true; false; true; false; false; true; true;
    false; true; false; false; true; true; false; true; false; false; true; true; false; true; false; false;
    true; true; false; true; false; false; true; true; false; true; false; false; true; true; false; true;
    false; false; true; true; false; true; false; false; true; true; false; true; false; false; true; true;
    false; true; false; false; true; true; false; true; false; false; true; true; false; true; false; false;
    true; true; false; true; false; false; true; true; false; true; false; false; true; true; false; true;
    false; false; true; true; false; true; false; false; true; true; false; true; false; false; true; true;
    false; true; false; false; true; true; false; true; false; true; false; true; true; false; true; false;
    true; false; true; false; true; false; true; false; true; false; true; true; false; true; false; false;
    true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false;
    true; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true;
    false; true; false; true; false; true; false; true; false; false; true; false; true; false; true; false;
    true; false; true; false; true; false; true; false; true; false; true; false; false; false; true; false;
    true; false; true; false; true; false; true].

(* the partner's blank tape, seen in this machine's frame *)
Lemma mirror_blankX : mirror (mk A [] false []) = mk C [] false [].
Proof. reflexivity. Qed.

Lemma partner_startN : rc 775178 (mk C [] false []) (hconf false 2 (real_C 140) Lp).
Proof. unfold rc. vm_compute. reflexivity. Qed.

(* if every engine record's claim holds and the checker, started from the partner's configuration,
   reaches a halting bounce, the partner halts from its blank tape after exactly that many steps *)
Theorem partner_halts_oracle : forall cm lf tgt recs acc odd' k' Low2 Up' L' m,
  all_okS cm lf tgt recs false 2 (low1 72) (repeat Q2 68) Lp ->
  prunS cm lf tgt recs false 2 (low1 72) (repeat Q2 68) Lp 0 = ORes 0 acc odd' k' Low2 Up' L' ->
  uhaltN cm lf odd' k' Low2 Up' L' = Some m ->
  halts_atX (775178 + acc + m) (mk A [] false []).
Proof.
  intros cm lf tgt recs acc odd' k' Low2 Up' L' m HA H HH.
  apply halts_at_mirror. rewrite mirror_blankX.
  assert (H0 : rc 775178 (mk C [] false []) (hconf false 2 (low1 72 ++ repeat Q2 68) Lp))
    by exact partner_startN.
  exact (halts_oracle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 HA H HH).
Qed.
