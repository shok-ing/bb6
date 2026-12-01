(* Layer 4: the contact hybrid, as a checker proved sound.

   A hybrid state is (odd, k, C, L): the wall parity, k wall pairs (state Q0), the abstract pair
   states C of the counter below the cut, and the literal cells L from the cut on (the top of the
   counter, the fuel and the tail, as they really are). It stands for the machine configuration
   start odd (repeat Q0 k ++ C) L at the start of a sweep.

   hstep does one sweep:
     - if the stage model's signal stops before the last abstract pair: the stage update
       (Sweep.sweep_turn);
     - otherwise the sweep reaches the cut: forward fronts up to the last abstract pair
       (Sweep.sstep, VisitSweep.fmove), the arrival at the cut (arr_all), then the machine itself,
       run on the cut's two-pair window and L until the head leaves the window to the left
       (lrun, sound for any tape further left: lrun_exit), then the return front that this
       leaves (found in the RW table), the return pass (rphase2) and the end (Sweep.estep);
     - if the literal run leaves something that is not a return front, the cut moves one pair
       left (which is only a re-bracketing of the same tape) and the sweep is redone.
   The machine halting inside the literal run gives HHalt.

   hstep_sound / hrun_halt: if the checker says HNext, the machine reaches that configuration; if
   it says HHalt, the machine halts. *)

From Stdlib Require Import List NArith Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Counter Wall Sweep VisitSweep.

(* ---------- running the machine on a window with an unknown tape further left ---------- *)

Inductive lres := LHalt | LOut | LExit (s : St) (r : list bool).

(* lw: the window's cells left of the head (nearest first). Moving left out of lw ends the run. *)
Fixpoint lrun (fuel : nat) (q : St) (lw : list bool) (h : bool) (r : list bool) : lres :=
  match fuel with
  | O => LOut
  | S f =>
      match delta q h with
      | None => LHalt
      | Some (w, L, q') =>
          match lw with
          | [] => LExit q' (w :: r)
          | x :: lw' => lrun f q' lw' x (w :: r)
          end
      | Some (w, R, q') => let (x, r') := pop r in lrun f q' (w :: lw) x r'
      end
  end.

Lemma lrun_exit : forall fuel q lw h r q' r' c l,
  lrun fuel q lw h r = LExit q' r' -> reaches (mk q (lw ++ c :: l) h r) (mk q' l c r').
Proof.
  induction fuel as [| f IH]; intros q lw h r q' r' c l H; simpl in H; [discriminate |].
  destruct (delta q h) as [[[w []] q''] |] eqn:D; [| | discriminate].
  - destruct lw as [| x lw'].
    + injection H as <- <-. eapply reaches_step; [| apply reaches_refl].
      unfold step; simpl; rewrite D; reflexivity.
    + eapply reaches_step; [| exact (IH _ _ _ _ _ _ c l H)].
      unfold step; simpl; rewrite D; reflexivity.
  - destruct (pop r) as [x r1] eqn:Pr.
    eapply reaches_step; [| exact (IH _ _ _ _ _ _ c l H)].
    unfold step; simpl; rewrite D, Pr; reflexivity.
Qed.

Lemma lrun_halt : forall fuel q lw h r l, lrun fuel q lw h r = LHalt -> halts (mk q (lw ++ l) h r).
Proof.
  induction fuel as [| f IH]; intros q lw h r l H; simpl in H; [discriminate |].
  destruct (delta q h) as [[[w []] q''] |] eqn:D.
  - destruct lw as [| x lw']; [discriminate |].
    apply (reaches_halts _ (mk q'' (lw' ++ l) x (w :: r))); [| exact (IH _ _ _ _ l H)].
    eapply reaches_step; [| apply reaches_refl]. unfold step; simpl; rewrite D; reflexivity.
  - destruct (pop r) as [x r1] eqn:Pr.
    apply (reaches_halts _ (mk q'' (w :: lw ++ l) x r1)); [| exact (IH _ (w :: lw) _ _ l H)].
    eapply reaches_step; [| apply reaches_refl]. unfold step; simpl; rewrite D, Pr; reflexivity.
  - exists (mk q (lw ++ l) h r). split; [apply reaches_refl |]. unfold step; simpl; rewrite D; reflexivity.
Qed.

(* ---------- the forward step that arrives on the first literal cell ---------- *)

(* the window and head state on arriving at a pair do not depend on that pair, so take Q0 *)
Definition arr_spec (s : Sg) (o2 o1 o0 : Q) (l : list bool) (x : bool) (r : list bool) : Prop :=
  match FW s o2 o1 o0, turns s o2 o1 o0 with
  | Some (q, w), false =>
      match FW (snd (stage o2 s)) o1 o0 Q0, TR s o2 o1 with
      | Some (q', w'), Some t =>
          run (kF s o2 o1 o0) (at_ q w 12 l (x :: r)) = Some (mk q' (rev (firstn 12 w') ++ rev t ++ l) x r)
      | _, _ => False
      end
  | _, _ => True
  end.

Lemma arr_all : forall s o2 o1 o0 l x r, arr_spec s o2 o1 o0 l x r.
Proof. intros s o2 o1 o0 l x r; destruct s, o2, o1, o0; vm_compute; first [exact I | reflexivity]. Qed.

Lemma tr_len6 : forall s q q' t, TR s q q' = Some t -> exists a0 a1 a2 a3 a4 a5, t = [a0; a1; a2; a3; a4; a5].
Proof.
  intros s q q' t H; destruct s, q, q'; vm_compute in H; try discriminate H;
    injection H as <-; repeat eexists.
Qed.

(* ---------- list facts ---------- *)

Lemma new_states_app : forall P s x,
  new_states s (P ++ [x]) = new_states s P ++ [fst (stage x (sig_after s P))].
Proof.
  induction P as [| q P IH]; intros s x; [reflexivity |].
  unfold new_states, sig_after in *. simpl. f_equal. apply IH.
Qed.

Lemma new_states_cat : forall X Y s, new_states s (X ++ Y) = new_states s X ++ new_states (sig_after s X) Y.
Proof.
  induction X as [| q X IH]; intros Y s; [reflexivity |].
  unfold new_states, sig_after in *. simpl. f_equal. apply IH.
Qed.

Lemma pairs_app : forall A B, pairs (A ++ B) = pairs A ++ pairs B.
Proof. intros A B. unfold pairs. rewrite map_app, concat_app. reflexivity. Qed.

Lemma start_app : forall odd P XR t, start odd P (pairs XR ++ t) = start odd (P ++ XR) t.
Proof. intros. unfold start. rewrite pairs_app, <- app_assoc. reflexivity. Qed.

Lemma tl_app_ne : forall (A B : list Q), A <> [] -> tl (A ++ B) = tl A ++ B.
Proof. intros [| a A] B H; [congruence | reflexivity]. Qed.

Lemma inj_Q0 : forall odd, stage Q0 (inj odd) = (Q0, inj odd).
Proof. destruct odd; reflexivity. Qed.

Lemma sig_after_wall : forall k odd C, sig_after (inj odd) (repeat Q0 k ++ C) = sig_after (inj odd) C.
Proof.
  induction k as [| k IH]; intros odd C; [reflexivity |].
  change (sig_after (inj odd) (Q0 :: repeat Q0 k ++ C) = sig_after (inj odd) C).
  unfold sig_after in *. simpl. rewrite inj_Q0. simpl. apply IH.
Qed.

Lemma new_states_wall : forall k odd C,
  new_states (inj odd) (repeat Q0 k ++ C) = repeat Q0 k ++ new_states (inj odd) C.
Proof.
  induction k as [| k IH]; intros odd C; [reflexivity |].
  change (new_states (inj odd) (Q0 :: repeat Q0 k ++ C) = Q0 :: repeat Q0 k ++ new_states (inj odd) C).
  unfold new_states in *. simpl. rewrite inj_Q0. simpl. f_equal. apply IH.
Qed.

Definition kwall (odd : bool) (k : nat) : nat := if odd then S k else k.

Lemma newwall_wall : forall odd k X, newwall odd (repeat Q0 k ++ X) = repeat Q0 (kwall odd k) ++ X.
Proof. destruct odd; reflexivity. Qed.

(* ---------- the return front with given new states in its window ---------- *)

Definition rfc2 (odd : bool) (s0 : Sg) (Pre : list Q) (q1 m0 m1 : Q) (NP : list Q) (t : list bool) : Conf :=
  match RW (sig_after s0 Pre) q1 m0 m1 with
  | Some (q, w) => at_ q w 5 (rev (trs s0 Pre q1) ++ region odd) (pairs NP ++ t)
  | None => blank
  end.

Lemma rstep2 : forall odd s0 Pre q2 q1 m0 m1 NP t,
  RW (sig_after s0 (Pre ++ [q2])) q1 m0 m1 <> None ->
  TR (sig_after s0 Pre) q2 q1 <> None ->
  reaches (rfc2 odd s0 (Pre ++ [q2]) q1 m0 m1 NP t)
          (rfc2 odd s0 Pre q2 (fst (stage q1 (sig_after s0 (Pre ++ [q2])))) m0 (m1 :: NP) t)
  /\ RW (sig_after s0 Pre) q2 (fst (stage q1 (sig_after s0 (Pre ++ [q2])))) m0 <> None.
Proof.
  intros odd s0 Pre q2 q1 m0 m1 NP t HR HTR.
  unfold rfc2. rewrite sig_after_app in *. rewrite trs_app.
  set (s2 := sig_after s0 Pre) in *.
  set (s1 := snd (stage q2 s2)) in *.
  pose proof (ret_all s2 q2 s1 q1 m0 m1 (rev (trs s0 Pre q2) ++ region odd) (pairs NP ++ t)) as F.
  unfold ret_spec in F.
  destruct (RW s1 q1 m0 m1) as [[q w] |] eqn:E1; [| congruence].
  fold s1 in F. rewrite sg_eqb_refl in F.
  destruct (TR s2 q2 q1) as [t2 |] eqn:E3; [| congruence].
  destruct (RW s2 q2 (fst (stage q1 s1)) m0) as [[q' w'] |] eqn:E4; [| contradiction].
  split; [| congruence].
  apply run_reaches with (n := kR s1 q1 m0 m1).
  unfold trc. rewrite E3.
  replace (rev (trs s0 Pre q2 ++ t2) ++ region odd) with (rev t2 ++ (rev (trs s0 Pre q2) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (m1 :: NP) ++ t) with (rest m1 ++ (pairs NP ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

Lemma rphase2 : forall Pre odd s0 q1 m0 m1 NP t,
  RW (sig_after s0 Pre) q1 m0 m1 <> None -> trs_ok s0 Pre q1 ->
  exists X0 X1 XR,
    tl (new_states s0 (Pre ++ [q1])) ++ m0 :: m1 :: NP = X0 :: X1 :: XR
    /\ reaches (rfc2 odd s0 Pre q1 m0 m1 NP t) (rfc2 odd s0 [] (List.hd q1 Pre) X0 X1 XR t).
Proof.
  induction Pre as [| q2 Pre IH] using rev_ind; intros odd s0 q1 m0 m1 NP t HR HT.
  - exists m0, m1, NP. split; [reflexivity | apply reaches_refl].
  - destruct (trs_ok_app2 _ _ _ _ HT) as [HT' HTR].
    destruct (rstep2 odd s0 Pre q2 q1 m0 m1 NP t HR HTR) as [R1 HR'].
    destruct (IH odd s0 q2 _ m0 (m1 :: NP) t HR' HT') as [X0 [X1 [XR [EQ R2]]]].
    exists X0, X1, XR. split.
    + rewrite new_states_app, tl_app_ne, <- app_assoc; [exact EQ |].
      rewrite new_states_app. intro Z. apply app_eq_nil in Z as [_ Z]. discriminate Z.
    + rewrite hd_app1. exact (reaches_trans _ _ _ R1 R2).
Qed.

Lemma rfc2_rfc : forall odd s0 oB oC XR t,
  rfc2 odd s0 [] Q0 (fst (stage oB (snd (stage Q0 s0)))) (fst (stage oC (snd (stage oB (snd (stage Q0 s0)))))) XR t
  = rfc odd s0 [] Q0 [oB; oC] (pairs XR ++ t).
Proof. intros. reflexivity. Qed.

(* ---------- decisions the checker makes, and what they mean ---------- *)

Definition st_eqb (a b : St) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.

Lemma st_eqb_eq : forall a b, st_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Fixpoint leqb (x y : list bool) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => Bool.eqb a b && leqb x' y'
  | _, _ => false
  end.

Lemma leqb_eq : forall x y, leqb x y = true -> x = y.
Proof.
  induction x as [| a x IH]; destruct y as [| b y]; simpl; try discriminate; [reflexivity |].
  intro H. apply andb_prop in H as [H1 H2]. apply Bool.eqb_prop in H1. subst. f_equal. exact (IH _ H2).
Qed.

Lemma sg_eqb_false : forall a b, sg_eqb a b = false -> a <> b.
Proof. intros a b H ->. rewrite sg_eqb_refl in H. discriminate. Qed.

Lemma sg_eqb_true : forall a b, sg_eqb a b = true -> a = b.
Proof. destruct a, b; simpl; congruence. Qed.

Definition QQ : list (Q * Q) :=
  [(Q0, Q0); (Q0, Q1); (Q0, Q2); (Q0, Q3); (Q1, Q0); (Q1, Q1); (Q1, Q2); (Q1, Q3);
   (Q2, Q0); (Q2, Q1); (Q2, Q2); (Q2, Q3); (Q3, Q0); (Q3, Q1); (Q3, Q2); (Q3, Q3)].

(* the return front whose window is (pair C-3 as t3, then the 12 cells E12) in head state qx *)
Definition rw_match (s : Sg) (q : Q) (qx : St) (t3 E12 : list bool) (m : Q * Q) : bool :=
  match RW s q (fst m) (snd m) with
  | Some (qR, wR) => st_eqb qR qx && leqb (firstn 6 wR) t3 && leqb (skipn 6 wR) E12
  | None => false
  end.

Definition find_m (s : Sg) (q : Q) (qx : St) (t3 E12 : list bool) : option (Q * Q) :=
  find (rw_match s q qx t3 E12) QQ.

Lemma find_m_ok : forall s q qx t3 E12 m0 m1,
  find_m s q qx t3 E12 = Some (m0, m1) ->
  exists wR, RW s q m0 m1 = Some (qx, wR) /\ firstn 6 wR = t3 /\ skipn 6 wR = E12.
Proof.
  intros s q qx t3 E12 m0 m1 H. apply find_some in H as [_ H]. unfold rw_match in H. simpl in H.
  destruct (RW s q m0 m1) as [[qR wR] |]; [| discriminate].
  apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply st_eqb_eq in H1. apply leqb_eq in H2. apply leqb_eq in H3. subst. exists wR. auto.
Qed.

Definition split3 (C : list Q) : option (list Q * Q * Q * Q) :=
  match rev C with
  | q1 :: q2 :: q3 :: rP => Some (rev rP, q3, q2, q1)
  | _ => None
  end.

Lemma split3_ok : forall C Cpre q3 q2 q1, split3 C = Some (Cpre, q3, q2, q1) -> C = Cpre ++ [q3; q2; q1].
Proof.
  intros C Cpre q3 q2 q1 H. unfold split3 in H.
  destruct (rev C) as [| a [| b [| c rP]]] eqn:E0; try discriminate.
  injection H as <- <- <- <-.
  rewrite <- (rev_involutive C), E0. simpl. rewrite <- !app_assoc. reflexivity.
Qed.

(* ---------- the checker ---------- *)

Inductive hres := HNext (odd : bool) (k : nat) (C : list Q) (L : list bool) | HHalt | HStuck (code : nat).

Definition hconf (odd : bool) (k : nat) (C : list Q) (L : list bool) : Conf := start odd (repeat Q0 k ++ C) L.

Fixpoint interact (cm lf : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hres :=
  match cm with
  | O => HStuck 3
  | S cm' =>
    if Nat.ltb (length C) 4 then HStuck 4 else
    if sg_eqb (sig_after (inj odd) C) SN
    then interact cm' lf odd k (removelast C) (rest (last C Q0) ++ L)
    else
    match split3 C, L with
    | Some (Cpre, q3, q2, q1), x :: r =>
        match FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0, TR (sig_after (inj odd) Cpre) q3 q2 with
        | Some (qa, wa), Some t3 =>
            match lrun lf qa (rev (firstn 12 wa)) x r with
            | LHalt => HHalt
            | LOut => HStuck 5
            | LExit qx Ex =>
                match find_m (sig_after (inj odd) Cpre) q3 qx t3 (firstn 12 Ex) with
                | Some (m0, m1) =>
                    HNext (negb odd) (kwall odd k) (new_states (inj odd) (Cpre ++ [q3]) ++ [m0; m1]) (skipn 12 Ex)
                | None => interact cm' lf odd k (removelast C) (rest (last C Q0) ++ L)
                end
            end
        | _, _ => HStuck 6
        end
    | _, _ => HStuck 7
    end
  end.

Definition hstep (cm lf : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hres :=
  if Nat.ltb k 2 then HStuck 1 else
  match C with
  | [] => HStuck 2
  | _ :: _ =>
      if sg_eqb (sig_after (inj odd) (removelast C)) SN
      then HNext (negb odd) (kwall odd k) (new_states (inj odd) C) L
      else interact cm lf odd k C L
  end.

Fixpoint hrun (n cm lf : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hres :=
  match n with
  | O => HNext odd k C L
  | S n' =>
      match hstep cm lf odd k C L with
      | HNext odd' k' C' L' => hrun n' cm lf odd' k' C' L'
      | res => res
      end
  end.

(* ---------- soundness ---------- *)

Lemma newwall_app : forall odd A B, newwall odd A ++ B = newwall odd (A ++ B).
Proof. destruct odd; reflexivity. Qed.

Lemma abstract_sound : forall odd k C L,
  2 <= k -> C <> [] -> sig_after (inj odd) (removelast C) = SN ->
  reaches (hconf odd k C L) (hconf (negb odd) (kwall odd k) (new_states (inj odd) C) L).
Proof.
  intros odd k C L Hk HC HS.
  destruct k as [| [| k']]; [lia | lia |].
  assert (HS' : sig_after (inj odd) (removelast (Q0 :: Q0 :: repeat Q0 k' ++ C)) = SN).
  { change (Q0 :: Q0 :: repeat Q0 k' ++ C) with (repeat Q0 (S (S k')) ++ C).
    rewrite removelast_app by exact HC. rewrite sig_after_wall. exact HS. }
  pose proof (sweep_turn odd (repeat Q0 k' ++ C) L HS') as R.
  unfold hconf.
  change (Q0 :: Q0 :: repeat Q0 k' ++ C) with (repeat Q0 (S (S k')) ++ C) in R.
  rewrite new_states_wall, newwall_wall in R. exact R.
Qed.

Lemma cut_move : forall odd k C L, C <> [] -> hconf odd k C L = hconf odd k (removelast C) (rest (last C Q0) ++ L).
Proof.
  intros odd k C L HC. unfold hconf, start. f_equal.
  rewrite (app_removelast_last Q0 HC) at 1.
  rewrite !pairs_app. change (pairs [last C Q0]) with (rest (last C Q0) ++ []). rewrite app_nil_r.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma to_arrival : forall odd k' Cpre q3 q2 q1 x r qa wa t3,
  sig_after (inj odd) (Cpre ++ [q3; q2; q1]) <> SN ->
  FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0 = Some (qa, wa) ->
  TR (sig_after (inj odd) Cpre) q3 q2 = Some t3 ->
  reaches (hconf odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r))
          (mk qa (rev (firstn 12 wa) ++ rev t3 ++ (rev (trs (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3) ++ region odd)) x r)
  /\ trs_ok (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3.
Proof.
  intros odd k' Cpre q3 q2 q1 x r qa wa t3 HS HFa HTa.
  assert (Hsig : sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre) = sig_after (inj odd) Cpre)
    by apply sig_after_wall.
  destruct (repeat Q0 k' ++ Cpre ++ [q3; q2; q1]) as [| y R2] eqn:EY.
  { exfalso. apply app_eq_nil in EY as [_ EY]. apply app_eq_nil in EY as [_ EY]. discriminate. }
  unfold hconf.
  change (repeat Q0 (S (S k')) ++ Cpre ++ [q3; q2; q1]) with (Q0 :: Q0 :: repeat Q0 k' ++ Cpre ++ [q3; q2; q1]).
  rewrite EY.
  pose proof (sstep odd y R2 (x :: r)) as R0.
  assert (HF0 : FW (sig_after (inj odd) []) Q0 Q0 y <> None) by apply fw_wall.
  assert (HS0 : sig_after (sig_after (inj odd) []) (Q0 :: Q0 :: y :: R2) <> SN).
  { change (sig_after (inj odd) []) with (inj odd). rewrite <- EY.
    change (Q0 :: Q0 :: repeat Q0 k' ++ Cpre ++ [q3; q2; q1]) with (repeat Q0 (S (S k')) ++ Cpre ++ [q3; q2; q1]).
    rewrite sig_after_wall. exact HS. }
  destruct (fmove R2 odd (inj odd) [] Q0 Q0 y [] (x :: r) HF0 I HS0) as [P' [o2' [o1' [o0' [R1 [HF1 [HT1 HL1]]]]]]].
  rewrite app_nil_r in R1.
  assert (HL2 : P' ++ [o2'; o1'; o0'] = (repeat Q0 (S (S k')) ++ Cpre) ++ [q3; q2; q1]).
  { rewrite HL1. simpl. rewrite <- EY, <- app_assoc. reflexivity. }
  destruct (app_last3 _ _ _ _ _ _ _ _ HL2) as [-> [-> [-> ->]]].
  assert (HT : turns (sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre)) q3 q2 q1 = false).
  { destruct (turns (sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre)) q3 q2 q1) eqn:ET; [| reflexivity].
    exfalso. apply HS. pose proof (turn_stops _ _ _ _ HF1 ET) as Z.
    rewrite sig_after_cat. rewrite Hsig in Z. exact Z. }
  pose proof (arr_all (sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre)) q3 q2 q1
                      (rev (trs (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3) ++ region odd) x r) as Ar.
  unfold arr_spec in Ar.
  destruct (FW (sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre)) q3 q2 q1) as [[qF wF] |] eqn:EF; [| congruence].
  rewrite HT in Ar. rewrite Hsig in Ar. rewrite HFa, HTa in Ar.
  split; [| exact HT1].
  eapply reaches_trans; [exact R0 |].
  eapply reaches_trans; [exact R1 |].
  eapply run_reaches. unfold ffc. rewrite EF. exact Ar.
Qed.

Lemma arrive_halt : forall lf odd k' Cpre q3 q2 q1 x r qa wa t3,
  sig_after (inj odd) (Cpre ++ [q3; q2; q1]) <> SN ->
  FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0 = Some (qa, wa) ->
  TR (sig_after (inj odd) Cpre) q3 q2 = Some t3 ->
  lrun lf qa (rev (firstn 12 wa)) x r = LHalt ->
  halts (hconf odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r)).
Proof.
  intros lf odd k' Cpre q3 q2 q1 x r qa wa t3 HS HFa HTa HL.
  destruct (to_arrival odd k' Cpre q3 q2 q1 x r qa wa t3 HS HFa HTa) as [R _].
  eapply reaches_halts; [exact R |]. exact (lrun_halt _ _ _ _ _ _ HL).
Qed.

Lemma arrive_next : forall lf odd k' Cpre q3 q2 q1 x r qa wa t3 qx Ex m0 m1,
  sig_after (inj odd) (Cpre ++ [q3; q2; q1]) <> SN ->
  FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0 = Some (qa, wa) ->
  TR (sig_after (inj odd) Cpre) q3 q2 = Some t3 ->
  lrun lf qa (rev (firstn 12 wa)) x r = LExit qx Ex ->
  find_m (sig_after (inj odd) Cpre) q3 qx t3 (firstn 12 Ex) = Some (m0, m1) ->
  reaches (hconf odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r))
          (hconf (negb odd) (kwall odd (S (S k'))) (new_states (inj odd) (Cpre ++ [q3]) ++ [m0; m1]) (skipn 12 Ex)).
Proof.
  intros lf odd k' Cpre q3 q2 q1 x r qa wa t3 qx Ex m0 m1 HS HFa HTa HL HM.
  destruct (to_arrival odd k' Cpre q3 q2 q1 x r qa wa t3 HS HFa HTa) as [R0 HT].
  assert (Hsig : sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre) = sig_after (inj odd) Cpre)
    by apply sig_after_wall.
  set (Pre' := repeat Q0 (S (S k')) ++ Cpre) in *.
  destruct (tr_len6 _ _ _ _ HTa) as [a0 [a1 [a2 [a3 [a4 [a5 Et]]]]]].
  destruct (find_m_ok _ _ _ _ _ _ _ HM) as [wR [ER [E6 E12]]].
  set (lctx := rev (trs (inj odd) Pre' q3) ++ region odd) in *.
  (* the literal run, up to the exit *)
  assert (R1 : reaches (mk qa (rev (firstn 12 wa) ++ rev t3 ++ lctx) x r) (mk qx ([a4; a3; a2; a1; a0] ++ lctx) a5 Ex)).
  { rewrite Et. exact (lrun_exit _ _ _ _ _ _ _ a5 ([a4; a3; a2; a1; a0] ++ lctx) HL). }
  (* the exit is the return front at pair C-2 *)
  assert (EQ : mk qx ([a4; a3; a2; a1; a0] ++ lctx) a5 Ex = rfc2 odd (inj odd) Pre' q3 m0 m1 [] (skipn 12 Ex)).
  { unfold rfc2. rewrite Hsig, ER.
    rewrite <- (firstn_skipn 6 wR), E6, E12, Et.
    assert (Eskip : skipn 6 ([a0; a1; a2; a3; a4; a5] ++ firstn 12 Ex) ++ (pairs [] ++ skipn 12 Ex) = Ex)
      by (change (skipn 6 ([a0; a1; a2; a3; a4; a5] ++ firstn 12 Ex) ++ (pairs [] ++ skipn 12 Ex))
            with (firstn 12 Ex ++ skipn 12 Ex); apply firstn_skipn).
    unfold at_. rewrite Eskip. reflexivity. }
  (* the return pass *)
  assert (HRW : RW (sig_after (inj odd) Pre') q3 m0 m1 <> None) by (rewrite Hsig, ER; discriminate).
  destruct (rphase2 Pre' odd (inj odd) q3 m0 m1 [] (skipn 12 Ex) HRW HT) as [X0 [X1 [XR [EX R2]]]].
  destruct (repeat Q0 k' ++ Cpre ++ [q3]) as [| oC R2'] eqn:EC.
  { exfalso. apply app_eq_nil in EC as [_ EC]. apply app_eq_nil in EC as [_ EC]. discriminate. }
  assert (EP : Pre' ++ [q3] = Q0 :: Q0 :: oC :: R2') by (unfold Pre'; simpl; rewrite <- app_assoc, EC; reflexivity).
  rewrite EP in EX. change (List.hd q3 Pre') with Q0 in R2.
  change (tl (new_states (inj odd) (Q0 :: Q0 :: oC :: R2')))
    with (fst (stage Q0 (snd (stage Q0 (inj odd)))) :: fst (stage oC (snd (stage Q0 (snd (stage Q0 (inj odd))))))
          :: new_states (snd (stage oC (snd (stage Q0 (snd (stage Q0 (inj odd))))))) R2') in EX.
  simpl in EX. injection EX as EX0 EX1 EXR. subst X0 X1 XR.
  rewrite rfc2_rfc in R2.
  set (NN := new_states (snd (stage oC (snd (stage Q0 (snd (stage Q0 (inj odd))))))) R2' ++ [m0; m1]) in *.
  pose proof (estep odd Q0 oC [] (pairs NN ++ skipn 12 Ex)) as R3.
  rewrite start_app in R3.
  assert (EL : newwall odd (new_states (inj odd) [Q0; Q0; oC]) ++ NN
               = repeat Q0 (kwall odd (S (S k'))) ++ (new_states (inj odd) (Cpre ++ [q3]) ++ [m0; m1])).
  { unfold NN. rewrite newwall_app, app_assoc.
    change (new_states (snd (stage oC (snd (stage Q0 (snd (stage Q0 (inj odd))))))) R2')
      with (new_states (sig_after (inj odd) [Q0; Q0; oC]) R2').
    rewrite <- new_states_cat.
    change ([Q0; Q0; oC] ++ R2') with (Q0 :: Q0 :: oC :: R2'). rewrite <- EP.
    unfold Pre'. rewrite <- app_assoc, new_states_wall, <- app_assoc, newwall_wall. reflexivity. }
  rewrite EL in R3.
  eapply reaches_trans; [exact R0 |].
  eapply reaches_trans; [exact R1 |].
  rewrite EQ.
  eapply reaches_trans; [exact R2 |].
  exact R3.
Qed.

Lemma interact_sound : forall cm lf odd k C L,
  2 <= k ->
  (forall odd' k' C' L', interact cm lf odd k C L = HNext odd' k' C' L' -> reaches (hconf odd k C L) (hconf odd' k' C' L'))
  /\ (interact cm lf odd k C L = HHalt -> halts (hconf odd k C L)).
Proof.
  induction cm as [| cm IH]; intros lf odd k C L Hk; cbn [interact]; [split; intros; discriminate |].
  destruct (Nat.ltb (length C) 4) eqn:Elen; [split; intros; discriminate |].
  apply Nat.ltb_ge in Elen.
  assert (HC : C <> []) by (intro Z; subst; simpl in Elen; lia).
  destruct (sg_eqb (sig_after (inj odd) C) SN) eqn:ES.
  - rewrite (cut_move odd k C L HC). exact (IH lf odd k (removelast C) (rest (last C Q0) ++ L) Hk).
  - destruct (split3 C) as [[[[Cpre q3] q2] q1] |] eqn:E3; [| split; intros; discriminate].
    destruct L as [| x r]; [split; intros; discriminate |].
    destruct (FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0) as [[qa wa] |] eqn:EFa;
      [| split; intros; discriminate].
    destruct (TR (sig_after (inj odd) Cpre) q3 q2) as [t3 |] eqn:ETa; [| split; intros; discriminate].
    apply split3_ok in E3. subst C.
    apply sg_eqb_false in ES.
    destruct k as [| [| k']]; [lia | lia |].
    destruct (lrun lf qa (rev (firstn 12 wa)) x r) as [| | qx Ex] eqn:ELr.
    + split; [intros; discriminate | intros _].
      exact (arrive_halt lf odd k' Cpre q3 q2 q1 x r qa wa t3 ES EFa ETa ELr).
    + split; intros; discriminate.
    + destruct (find_m (sig_after (inj odd) Cpre) q3 qx t3 (firstn 12 Ex)) as [[m0 m1] |] eqn:EM.
      * split; [| intros; discriminate].
        intros odd' k2 C' L' H. injection H as <- <- <- <-.
        exact (arrive_next lf odd k' Cpre q3 q2 q1 x r qa wa t3 qx Ex m0 m1 ES EFa ETa ELr EM).
      * rewrite (cut_move odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r)) by exact HC.
        exact (IH lf odd (S (S k')) (removelast (Cpre ++ [q3; q2; q1])) (rest (last (Cpre ++ [q3; q2; q1]) Q0) ++ x :: r) Hk).
Qed.

Lemma hstep_sound : forall cm lf odd k C L,
  (forall odd' k' C' L', hstep cm lf odd k C L = HNext odd' k' C' L' -> reaches (hconf odd k C L) (hconf odd' k' C' L'))
  /\ (hstep cm lf odd k C L = HHalt -> halts (hconf odd k C L)).
Proof.
  intros cm lf odd k C L. unfold hstep.
  destruct (Nat.ltb k 2) eqn:Ek; [split; intros; discriminate |].
  apply Nat.ltb_ge in Ek.
  destruct C as [| c C0]; [split; intros; discriminate |].
  destruct (sg_eqb (sig_after (inj odd) (removelast (c :: C0))) SN) eqn:ES.
  - split; [| intros; discriminate].
    intros odd' k' C' L' H. injection H as <- <- <- <-.
    apply abstract_sound; [exact Ek | discriminate | apply sg_eqb_true; exact ES].
  - exact (interact_sound cm lf odd k (c :: C0) L Ek).
Qed.

Theorem hrun_halt : forall n cm lf odd k C L, hrun n cm lf odd k C L = HHalt -> halts (hconf odd k C L).
Proof.
  induction n as [| n IH]; intros cm lf odd k C L H; cbn [hrun] in H; [discriminate |].
  destruct (hstep_sound cm lf odd k C L) as [HN HH].
  destruct (hstep cm lf odd k C L) as [odd' k' C' L' | | c] eqn:E.
  - exact (reaches_halts _ _ (HN _ _ _ _ eq_refl) (IH _ _ _ _ _ _ H)).
  - exact (HH eq_refl).
  - discriminate.
Qed.

Theorem hrun_reaches : forall n cm lf odd k C L odd' k' C' L',
  hrun n cm lf odd k C L = HNext odd' k' C' L' -> reaches (hconf odd k C L) (hconf odd' k' C' L').
Proof.
  induction n as [| n IH]; intros cm lf odd k C L odd' k' C' L' H; cbn [hrun] in H.
  - injection H as <- <- <- <-. apply reaches_refl.
  - destruct (hstep_sound cm lf odd k C L) as [HN _].
    destruct (hstep cm lf odd k C L) as [o2 k2 C2 L2 | | c] eqn:E; try discriminate.
    exact (reaches_trans _ _ _ (HN _ _ _ _ eq_refl) (IH _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(* ---------- moving the cut back right: literal cells that are a pair at rest become abstract ---------- *)

Definition rest_of (c : list bool) : option Q :=
  if leqb c (rest Q0) then Some Q0 else
  if leqb c (rest Q1) then Some Q1 else
  if leqb c (rest Q2) then Some Q2 else
  if leqb c (rest Q3) then Some Q3 else None.

Lemma rest_of_ok : forall c q, rest_of c = Some q -> c = rest q.
Proof.
  intros c q H. unfold rest_of in H.
  destruct (leqb c (rest Q0)) eqn:E0; [injection H as <-; apply leqb_eq; exact E0 |].
  destruct (leqb c (rest Q1)) eqn:E1; [injection H as <-; apply leqb_eq; exact E1 |].
  destruct (leqb c (rest Q2)) eqn:E2; [injection H as <-; apply leqb_eq; exact E2 |].
  destruct (leqb c (rest Q3)) eqn:E3; [injection H as <-; apply leqb_eq; exact E3 | discriminate].
Qed.

Fixpoint reabs (n : nat) (C : list Q) (L : list bool) : list Q * list bool :=
  match n with
  | O => (C, L)
  | S n' =>
      match rest_of (firstn 6 L) with
      | Some q => reabs n' (C ++ [q]) (skipn 6 L)
      | None => (C, L)
      end
  end.

Lemma reabs_ok : forall n odd k C L,
  hconf odd k C L = hconf odd k (fst (reabs n C L)) (snd (reabs n C L)).
Proof.
  induction n as [| n IH]; intros odd k C L; [reflexivity |].
  cbn [reabs]. destruct (rest_of (firstn 6 L)) as [q |] eqn:E; [| reflexivity].
  rewrite <- IH. apply rest_of_ok in E.
  unfold hconf, start. f_equal.
  rewrite <- (firstn_skipn 6 L) at 1. rewrite E, app_assoc, !pairs_app.
  change (pairs [q]) with (rest q ++ []). rewrite app_nil_r, <- !app_assoc. reflexivity.
Qed.

(* the checker run, with the cut moved back right towards tgt abstract pairs after every sweep *)
Fixpoint hrun2 (n cm lf tgt : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hres :=
  match n with
  | O => HNext odd k C L
  | S n' =>
      match hstep cm lf odd k C L with
      | HNext odd' k' C' L' =>
          let p := reabs (tgt - length C') C' L' in hrun2 n' cm lf tgt odd' k' (fst p) (snd p)
      | res => res
      end
  end.

Theorem hrun2_halt : forall n cm lf tgt odd k C L,
  hrun2 n cm lf tgt odd k C L = HHalt -> halts (hconf odd k C L).
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k C L H; cbn [hrun2] in H; [discriminate |].
  destruct (hstep_sound cm lf odd k C L) as [HN HH].
  destruct (hstep cm lf odd k C L) as [odd' k' C' L' | | c] eqn:E.
  - pose proof (IH _ _ _ _ _ _ _ H) as Z. rewrite <- reabs_ok in Z.
    exact (reaches_halts _ _ (HN _ _ _ _ eq_refl) Z).
  - exact (HH eq_refl).
  - discriminate.
Qed.

(* the same run, reporting how many sweeps it took and why it stopped *)
Fixpoint hrun2_count (n cm lf tgt : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) (done : N) : N * hres :=
  match n with
  | O => (done, HNext odd k C L)
  | S n' =>
      match hstep cm lf odd k C L with
      | HNext odd' k' C' L' =>
          let p := reabs (tgt - length C') C' L' in hrun2_count n' cm lf tgt odd' k' (fst p) (snd p) (N.succ done)
      | res => (N.succ done, res)
      end
  end.
