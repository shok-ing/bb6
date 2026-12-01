(* The hybrid checker with exact step counts: if it reports a halt after n steps, the machine halts
   after exactly n steps (halts_at n, Count.v).

   Each sweep is counted without walking the wall:
     - a sweep the stage model handles (its signal stops below the cut): the clock identity,
       26 (k + d) + 4 dDelta - 3 (ClockSweep.clock_wall);
     - a sweep that reaches the cut and comes back: the same pairing of forward and return steps
       telescopes everything below the top two pairs, which leaves
         26 (k + |C| - 4) + 4 * (bit change below the top three pairs) + top + (the literal run's steps)
       where top is a function of the five pairs at the top and the two new states the literal run
       left (int_count);
     - the sweep in which the machine halts: the start, every forward step (one pass over the list),
       the arrival and the literal run up to the halt. *)

From Stdlib Require Import List NArith ZArith Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Wall Sweep VisitSweep Hybrid CountSweep ClockSweep.

(* ---------- single steps ---------- *)

Lemma rc_one : forall c c', step c = Some c' -> rc 1 c c'.
Proof. intros c c' H. exact H. Qed.

Lemma rc_step : forall c c1 n c2, step c = Some c1 -> rc n c1 c2 -> rc (N.succ n) c c2.
Proof.
  intros c c1 n c2 H1 H2. rewrite <- N.add_1_l. exact (rc_trans 1 n c c1 c2 (rc_one _ _ H1) H2).
Qed.

Lemma halts_at_step : forall c c1 n, step c = Some c1 -> halts_at n c1 -> halts_at (N.succ n) c.
Proof. intros c c1 n H1 [d [Hd Hs]]. exists d. split; [exact (rc_step _ _ _ _ H1 Hd) | exact Hs]. Qed.

(* ---------- the literal run, counted ---------- *)

Inductive lresN := LHaltN (n : N) | LOutN | LExitN (n : N) (s : St) (r : list bool).

Definition lsucc (x : lresN) : lresN :=
  match x with LHaltN n => LHaltN (N.succ n) | LOutN => LOutN | LExitN n s r => LExitN (N.succ n) s r end.

Fixpoint lrunN (fuel : nat) (q : St) (lw : list bool) (h : bool) (r : list bool) : lresN :=
  match fuel with
  | O => LOutN
  | S f =>
      match delta q h with
      | None => LHaltN 0
      | Some (w, L, q') =>
          match lw with
          | [] => LExitN 1 q' (w :: r)
          | x :: lw' => lsucc (lrunN f q' lw' x (w :: r))
          end
      | Some (w, R, q') => let (x, r') := pop r in lsucc (lrunN f q' (w :: lw) x r')
      end
  end.

Lemma lrunN_exit : forall fuel q lw h r n q' r' c l,
  lrunN fuel q lw h r = LExitN n q' r' -> rc n (mk q (lw ++ c :: l) h r) (mk q' l c r').
Proof.
  induction fuel as [| f IH]; intros q lw h r n q' r' c l H; simpl in H; [discriminate |].
  destruct (delta q h) as [[[w []] q''] |] eqn:D; [| | discriminate].
  - destruct lw as [| x lw'].
    + injection H as <- <- <-. apply rc_one. unfold step; simpl; rewrite D; reflexivity.
    + destruct (lrunN f q'' lw' x (w :: r)) as [| | n0 s0 r0] eqn:E2; cbn [lsucc] in H; try discriminate.
      injection H as <- <- <-. eapply rc_step; [| exact (IH _ _ _ _ _ _ _ c l E2)].
      unfold step; simpl; rewrite D; reflexivity.
  - destruct (pop r) as [x r1] eqn:Pr.
    destruct (lrunN f q'' (w :: lw) x r1) as [| | n0 s0 r0] eqn:E2; cbn [lsucc] in H; try discriminate.
    injection H as <- <- <-. eapply rc_step; [| exact (IH _ _ _ _ _ _ _ c l E2)].
    unfold step; simpl; rewrite D, Pr; reflexivity.
Qed.

Lemma lrunN_halt : forall fuel q lw h r n l, lrunN fuel q lw h r = LHaltN n -> halts_at n (mk q (lw ++ l) h r).
Proof.
  induction fuel as [| f IH]; intros q lw h r n l H; simpl in H; [discriminate |].
  destruct (delta q h) as [[[w []] q''] |] eqn:D.
  - destruct lw as [| x lw']; [discriminate |].
    destruct (lrunN f q'' lw' x (w :: r)) as [n0 | | n0 s0 r0] eqn:E2; cbn [lsucc] in H; try discriminate.
    injection H as <-. apply (halts_at_step _ (mk q'' (lw' ++ l) x (w :: r))); [| exact (IH _ _ _ _ _ l E2)].
    unfold step; simpl; rewrite D; reflexivity.
  - destruct (pop r) as [x r1] eqn:Pr.
    destruct (lrunN f q'' (w :: lw) x r1) as [n0 | | n0 s0 r0] eqn:E2; cbn [lsucc] in H; try discriminate.
    injection H as <-. apply (halts_at_step _ (mk q'' (w :: lw ++ l) x r1)); [| exact (IH _ _ _ _ _ l E2)].
    unfold step; simpl; rewrite D, Pr; reflexivity.
  - injection H as <-. exists (mk q (lw ++ l) h r). split; [apply rc_refl |].
    unfold step; simpl; rewrite D; reflexivity.
Qed.

(* ---------- the forward phase up to the cut, counted ---------- *)

Lemma fmoveN : forall X odd s0 Pre o2 o1 o0 Post t,
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  trs_ok s0 Pre o2 ->
  sig_after (sig_after s0 Pre) (o2 :: o1 :: o0 :: X) <> SN ->
  exists Pre' o2' o1' o0',
    rc (fcnt X (sig_after s0 Pre) o2 o1 o0) (ffc odd s0 Pre o2 o1 o0 (X ++ Post) t) (ffc odd s0 Pre' o2' o1' o0' Post t)
    /\ FW (sig_after s0 Pre') o2' o1' o0' <> None
    /\ trs_ok s0 Pre' o2'
    /\ Pre' ++ [o2'; o1'; o0'] = Pre ++ o2 :: o1 :: o0 :: X
    /\ fend X Pre (sig_after s0 Pre) o2 o1 o0 = (Pre', o2', o1', o0', []).
Proof.
  induction X as [| o3 X IH]; intros odd s0 Pre o2 o1 o0 Post t HF HT HS.
  - exists Pre, o2, o1, o0. cbn [fcnt fend].
    destruct (turns (sig_after s0 Pre) o2 o1 o0); repeat split; try assumption; apply rc_refl.
  - assert (ET : turns (sig_after s0 Pre) o2 o1 o0 = false).
    { destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET; [| reflexivity].
      exfalso. apply HS. pose proof (turn_stops _ _ _ _ HF ET) as Z.
      change (sig_after (snd (stage o0 (snd (stage o1 (snd (stage o2 (sig_after s0 Pre))))))) (o3 :: X) = SN).
      rewrite Z. apply sig_after_SN. }
    destruct (fstep odd s0 Pre o2 o1 o0 o3 (X ++ Post) t HF ET) as [_ [HF' HTR]].
    pose proof (fstepN odd s0 Pre o2 o1 o0 o3 (X ++ Post) t HF ET) as R1.
    assert (HT' : trs_ok s0 (Pre ++ [o2]) o1) by (apply trs_ok_app1; assumption).
    assert (HS' : sig_after (sig_after s0 (Pre ++ [o2])) (o1 :: o0 :: o3 :: X) <> SN)
      by (rewrite sig_after_app; exact HS).
    destruct (IH odd s0 (Pre ++ [o2]) o1 o0 o3 Post t HF' HT' HS')
      as [Pre' [o2' [o1' [o0' [R2 [A1 [A2 [A3 A4]]]]]]]].
    exists Pre', o2', o1', o0'. cbn [fcnt fend]. rewrite ET. rewrite <- sig_after_app.
    repeat split; try assumption.
    + exact (rc_trans _ _ _ _ _ R1 R2).
    + rewrite A3, <- app_assoc. reflexivity.
Qed.

(* ---------- the return phase with given new states at the top, counted ---------- *)

Fixpoint r2cnt_r (s0 : Sg) (RP : list Q) (q1 m0 m1 : Q) : N :=
  match RP with
  | [] => 0
  | q2 :: RP' => kR (sig_after s0 (rev RP' ++ [q2])) q1 m0 m1
                 + r2cnt_r s0 RP' q2 (fst (stage q1 (sig_after s0 (rev RP' ++ [q2])))) m0
  end.

Definition r2cnt (s0 : Sg) (Pre : list Q) (q1 m0 m1 : Q) : N := r2cnt_r s0 (rev Pre) q1 m0 m1.

Lemma r2cnt_unit : forall s0 Pre q2 q1 m0 m1,
  r2cnt s0 (Pre ++ [q2]) q1 m0 m1
  = (kR (sig_after s0 (Pre ++ [q2])) q1 m0 m1 + r2cnt s0 Pre q2 (fst (stage q1 (sig_after s0 (Pre ++ [q2])))) m0)%N.
Proof. intros. unfold r2cnt. rewrite rev_unit. cbn [r2cnt_r]. rewrite rev_involutive. reflexivity. Qed.

(* when the top new states are the stage model's, it is the standard return sum *)
Lemma r2cnt_std : forall Pre s0 q1 m0 m1 Rest tl0,
  new_states (snd (stage q1 (sig_after s0 Pre))) Rest = m0 :: m1 :: tl0 ->
  r2cnt s0 Pre q1 m0 m1 = rcnt s0 Pre q1 Rest.
Proof.
  induction Pre as [| q2 Pre IH] using rev_ind; intros s0 q1 m0 m1 Rest tl0 HN; [reflexivity |].
  rewrite r2cnt_unit, rcnt_unit. unfold rkcnt. rewrite HN. f_equal.
  apply (IH s0 q2 _ m0 (q1 :: Rest) (m1 :: tl0)).
  rewrite new_states_cons, <- sig_after_app, HN. reflexivity.
Qed.

Lemma rstep2N : forall odd s0 Pre q2 q1 m0 m1 NP t,
  RW (sig_after s0 (Pre ++ [q2])) q1 m0 m1 <> None ->
  TR (sig_after s0 Pre) q2 q1 <> None ->
  rc (kR (sig_after s0 (Pre ++ [q2])) q1 m0 m1) (rfc2 odd s0 (Pre ++ [q2]) q1 m0 m1 NP t)
     (rfc2 odd s0 Pre q2 (fst (stage q1 (sig_after s0 (Pre ++ [q2])))) m0 (m1 :: NP) t).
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
  unfold rc, trc. rewrite E3.
  replace (rev (trs s0 Pre q2 ++ t2) ++ region odd) with (rev t2 ++ (rev (trs s0 Pre q2) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (m1 :: NP) ++ t) with (rest m1 ++ (pairs NP ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

Lemma rphase2N : forall Pre odd s0 q1 m0 m1 NP t,
  RW (sig_after s0 Pre) q1 m0 m1 <> None -> trs_ok s0 Pre q1 ->
  exists X0 X1 XR,
    tl (new_states s0 (Pre ++ [q1])) ++ m0 :: m1 :: NP = X0 :: X1 :: XR
    /\ rc (r2cnt s0 Pre q1 m0 m1) (rfc2 odd s0 Pre q1 m0 m1 NP t) (rfc2 odd s0 [] (List.hd q1 Pre) X0 X1 XR t).
Proof.
  induction Pre as [| q2 Pre IH] using rev_ind; intros odd s0 q1 m0 m1 NP t HR HT.
  - exists m0, m1, NP. split; [reflexivity | apply rc_refl].
  - destruct (trs_ok_app2 _ _ _ _ HT) as [HT' HTR].
    destruct (rstep2 odd s0 Pre q2 q1 m0 m1 NP t HR HTR) as [_ HR'].
    pose proof (rstep2N odd s0 Pre q2 q1 m0 m1 NP t HR HTR) as R1.
    destruct (IH odd s0 q2 _ m0 (m1 :: NP) t HR' HT') as [X0 [X1 [XR [EQ R2]]]].
    exists X0, X1, XR. split.
    + rewrite new_states_app, tl_app_ne, <- app_assoc; [exact EQ |].
      rewrite new_states_app. intro Z. apply app_eq_nil in Z as [_ Z]. discriminate Z.
    + rewrite hd_app1, r2cnt_unit. exact (rc_trans _ _ _ _ _ R1 R2).
Qed.

(* ---------- the steps of a sweep through the cut, in closed form ---------- *)

(* what is left at the top: s4 is the signal into the pair q4 below the top three (q3 q2 q1), m0 m1
   the new states the literal run left in q2 q1 *)
Definition top (s4 : Sg) (q4 q3 q2 q1 m0 m1 : Q) : Z :=
  (phi (snd (stage q4 s4)) q3 q2 + Z.of_N (kF (snd (stage q4 s4)) q3 q2 q1)
   + Z.of_N (kR (snd (stage q4 s4)) q3 m0 m1)
   + Z.of_N (kR s4 q4 (fst (stage q3 (snd (stage q4 s4)))) m0)
   - Z.of_N (kRM s4 q4 q3 q2))%Z.

Lemma int_count_gen : forall odd y R2 Pre5 q5 q4 q3 q2 q1 m0 m1,
  fend R2 [] (sig_after (inj odd) []) Q0 Q0 y = ((Pre5 ++ [q5]) ++ [q4], q3, q2, q1, []) ->
  R2 <> [] ->
  exists X, (Pre5 ++ [q5]) ++ [q4] = [Q0] ++ X /\
  Z.of_N (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) ((Pre5 ++ [q5]) ++ [q4])) q3 q2 q1
          + r2cnt (inj odd) ((Pre5 ++ [q5]) ++ [q4]) q3 m0 m1 + kE odd Q0 y)
  = (26 * Z.of_nat (length X) + 4 * (bsum (new_states (sig_after (inj odd) [Q0]) X) - bsum X)
     + top (sig_after (inj odd) (Pre5 ++ [q5])) q4 q3 q2 q1 m0 m1)%Z.
Proof.
  intros odd y R2 Pre5 q5 q4 q3 q2 q1 m0 m1 HE HR2.
  destruct R2 as [| y2 R2']; [congruence |].
  assert (HT0 : turns (sig_after (inj odd) []) Q0 Q0 y = false) by apply first_noturn.
  assert (HF0 : FW (sig_after (inj odd) []) Q0 Q0 y <> None) by apply fw_wall.
  destruct (fstep false (inj odd) [] Q0 Q0 y y2 R2' [] HF0 HT0) as [_ [HF1 _]].
  change ([] ++ [Q0]) with [Q0] in HF1.
  cbn [fend] in HE. rewrite HT0 in HE.
  change (snd (stage Q0 (sig_after (inj odd) []))) with (sig_after (inj odd) [Q0]) in HE.
  change ([] ++ [Q0]) with [Q0] in HE.
  assert (EF2 : fcnt (y2 :: R2') (sig_after (inj odd) []) Q0 Q0 y
                = (kF (sig_after (inj odd) []) Q0 Q0 y + fcnt R2' (sig_after (inj odd) [Q0]) Q0 y y2)%N)
    by (cbn [fcnt]; rewrite HT0; reflexivity).
  destruct (frcnt_tele R2' (inj odd) [Q0] Q0 y y2 _ q3 q2 q1 [] HF1 HE) as [X [HX [_ HZ]]].
  exists X. split; [exact HX |].
  pose proof (fr_split R2' (inj odd) [] Q0 Q0 y y2 (Pre5 ++ [q5]) q4 q3 q2 q1 [] HE) as FS.
  rewrite rcnt_nil in FS. change ([] ++ [Q0]) with [Q0] in FS.
  rewrite rcnt_unit, rkcnt_kRM in FS.
  rewrite EF2, r2cnt_unit, r2cnt_unit.
  assert (HN : new_states (snd (stage q5 (sig_after (inj odd) Pre5))) [q4; q3; q2; q1]
               = fst (stage q4 (sig_after (inj odd) (Pre5 ++ [q5])))
                 :: fst (stage q3 (sig_after (inj odd) ((Pre5 ++ [q5]) ++ [q4])))
                 :: new_states (snd (stage q3 (sig_after (inj odd) ((Pre5 ++ [q5]) ++ [q4])))) [q2; q1])
    by (rewrite !sig_after_app; reflexivity).
  rewrite (r2cnt_std _ _ _ _ _ _ _ HN).
  rewrite (sig_after_app (Pre5 ++ [q5]) (inj odd) q4) in *.
  apply (f_equal Z.of_N) in FS. rewrite !N2Z.inj_add in FS.
  pose proof (start_id odd y) as SI. rewrite !N2Z.inj_add in SI.
  rewrite !N2Z.inj_add. unfold top.
  lia.
Qed.

Lemma int_count : forall odd k' Cpre q3 q2 q1 y R2 m0 m1,
  Cpre <> [] ->
  repeat Q0 k' ++ Cpre ++ [q3; q2; q1] = y :: R2 ->
  fend R2 [] (sig_after (inj odd) []) Q0 Q0 y = (repeat Q0 (S (S k')) ++ Cpre, q3, q2, q1, []) ->
  Z.of_N (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1
          + r2cnt (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3 m0 m1 + kE odd Q0 y)
  = (26 * Z.of_nat (S k' + length Cpre) + 4 * (bsum (new_states (inj odd) Cpre) - bsum Cpre)
     + top (sig_after (inj odd) (removelast Cpre)) (last Cpre Q0) q3 q2 q1 m0 m1)%Z.
Proof.
  intros odd k' Cpre q3 q2 q1 y R2 m0 m1 HC EY HE.
  assert (HR2 : R2 <> []).
  { intros ->. apply (f_equal (@length Q)) in EY. rewrite !length_app in EY. simpl in EY.
    destruct Cpre; [congruence | simpl in EY; lia]. }
  assert (HW : repeat Q0 (S (S k')) ++ removelast Cpre <> []) by discriminate.
  destruct (exists_last HW) as [Pre5 [q5 EW]].
  assert (EP : repeat Q0 (S (S k')) ++ Cpre = (Pre5 ++ [q5]) ++ [last Cpre Q0]).
  { rewrite <- EW, <- app_assoc, <- (app_removelast_last Q0 HC). reflexivity. }
  assert (Hs3 : sig_after (inj odd) ((Pre5 ++ [q5]) ++ [last Cpre Q0]) = sig_after (inj odd) Cpre)
    by (rewrite <- EP; apply sig_after_wall).
  assert (Hs4 : sig_after (inj odd) (Pre5 ++ [q5]) = sig_after (inj odd) (removelast Cpre))
    by (rewrite <- EW; apply sig_after_wall).
  rewrite EP in HE |- *.
  destruct (int_count_gen odd y R2 Pre5 q5 (last Cpre Q0) q3 q2 q1 m0 m1 HE HR2) as [X [HX HZ]].
  rewrite Hs3, Hs4 in HZ. rewrite HZ.
  rewrite <- EP in HX. cbn [repeat app] in HX. injection HX as HX. subst X.
  assert (S1 : sig_after (inj odd) [Q0] = inj odd) by (destruct odd; reflexivity).
  rewrite S1. change (Q0 :: repeat Q0 k' ++ Cpre) with (repeat Q0 (S k') ++ Cpre).
  rewrite new_states_wall, !bsum_app, bsum_wall, length_app, repeat_length. lia.
Qed.

(* ---------- the arrival, the halt and the return, counted ---------- *)

Lemma to_arrivalN : forall odd k' Cpre q3 q2 q1 x r qa wa t3 y R2,
  sig_after (inj odd) (Cpre ++ [q3; q2; q1]) <> SN ->
  FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0 = Some (qa, wa) ->
  TR (sig_after (inj odd) Cpre) q3 q2 = Some t3 ->
  repeat Q0 k' ++ Cpre ++ [q3; q2; q1] = y :: R2 ->
  rc (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1)
     (hconf odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r))
     (mk qa (rev (firstn 12 wa) ++ rev t3 ++ (rev (trs (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3) ++ region odd)) x r)
  /\ trs_ok (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3
  /\ fend R2 [] (sig_after (inj odd) []) Q0 Q0 y = (repeat Q0 (S (S k')) ++ Cpre, q3, q2, q1, []).
Proof.
  intros odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 HS HFa HTa EY.
  assert (Hsig : sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre) = sig_after (inj odd) Cpre)
    by apply sig_after_wall.
  unfold hconf.
  change (repeat Q0 (S (S k')) ++ Cpre ++ [q3; q2; q1]) with (Q0 :: Q0 :: repeat Q0 k' ++ Cpre ++ [q3; q2; q1]).
  rewrite EY.
  pose proof (sstepN odd y R2 (x :: r)) as R0.
  assert (HF0 : FW (sig_after (inj odd) []) Q0 Q0 y <> None) by apply fw_wall.
  assert (HS0 : sig_after (sig_after (inj odd) []) (Q0 :: Q0 :: y :: R2) <> SN).
  { change (sig_after (inj odd) []) with (inj odd). rewrite <- EY.
    change (Q0 :: Q0 :: repeat Q0 k' ++ Cpre ++ [q3; q2; q1]) with (repeat Q0 (S (S k')) ++ Cpre ++ [q3; q2; q1]).
    rewrite sig_after_wall. exact HS. }
  destruct (fmoveN R2 odd (inj odd) [] Q0 Q0 y [] (x :: r) HF0 I HS0)
    as [P' [o2' [o1' [o0' [R1 [HF1 [HT1 [HL1 HE1]]]]]]]].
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
  refine (conj _ (conj HT1 HE1)).
  eapply rc_trans; [eapply rc_trans; [exact R0 | exact R1] |].
  unfold rc, ffc. rewrite EF. exact Ar.
Qed.

Lemma arrive_haltN : forall lf odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 n,
  sig_after (inj odd) (Cpre ++ [q3; q2; q1]) <> SN ->
  FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0 = Some (qa, wa) ->
  TR (sig_after (inj odd) Cpre) q3 q2 = Some t3 ->
  repeat Q0 k' ++ Cpre ++ [q3; q2; q1] = y :: R2 ->
  lrunN lf qa (rev (firstn 12 wa)) x r = LHaltN n ->
  halts_at (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1 + n)
           (hconf odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r)).
Proof.
  intros lf odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 n HS HFa HTa EY HL.
  destruct (to_arrivalN odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 HS HFa HTa EY) as [R _].
  exact (rc_halts_at _ _ _ _ R (lrunN_halt _ _ _ _ _ _ _ HL)).
Qed.

Lemma arrive_nextN : forall lf odd k' Cpre q3 q2 q1 x r qa wa t3 qx Ex m0 m1 y R2 n,
  sig_after (inj odd) (Cpre ++ [q3; q2; q1]) <> SN ->
  FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0 = Some (qa, wa) ->
  TR (sig_after (inj odd) Cpre) q3 q2 = Some t3 ->
  repeat Q0 k' ++ Cpre ++ [q3; q2; q1] = y :: R2 ->
  lrunN lf qa (rev (firstn 12 wa)) x r = LExitN n qx Ex ->
  find_m (sig_after (inj odd) Cpre) q3 qx t3 (firstn 12 Ex) = Some (m0, m1) ->
  rc (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1 + n
      + r2cnt (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3 m0 m1 + kE odd Q0 y)
     (hconf odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r))
     (hconf (negb odd) (kwall odd (S (S k'))) (new_states (inj odd) (Cpre ++ [q3]) ++ [m0; m1]) (skipn 12 Ex)).
Proof.
  intros lf odd k' Cpre q3 q2 q1 x r qa wa t3 qx Ex m0 m1 y R2 n HS HFa HTa EY HL HM.
  destruct (to_arrivalN odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 HS HFa HTa EY) as [R0 [HT _]].
  assert (Hsig : sig_after (inj odd) (repeat Q0 (S (S k')) ++ Cpre) = sig_after (inj odd) Cpre)
    by apply sig_after_wall.
  set (Pre' := repeat Q0 (S (S k')) ++ Cpre) in *.
  destruct (tr_len6 _ _ _ _ HTa) as [a0 [a1 [a2 [a3 [a4 [a5 Et]]]]]].
  destruct (find_m_ok _ _ _ _ _ _ _ HM) as [wR [ER [E6 E12]]].
  set (lctx := rev (trs (inj odd) Pre' q3) ++ region odd) in *.
  assert (R1 : rc n (mk qa (rev (firstn 12 wa) ++ rev t3 ++ lctx) x r) (mk qx ([a4; a3; a2; a1; a0] ++ lctx) a5 Ex)).
  { rewrite Et. exact (lrunN_exit _ _ _ _ _ _ _ _ a5 ([a4; a3; a2; a1; a0] ++ lctx) HL). }
  assert (EQ : mk qx ([a4; a3; a2; a1; a0] ++ lctx) a5 Ex = rfc2 odd (inj odd) Pre' q3 m0 m1 [] (skipn 12 Ex)).
  { unfold rfc2. rewrite Hsig, ER.
    rewrite <- (firstn_skipn 6 wR), E6, E12, Et.
    assert (Eskip : skipn 6 ([a0; a1; a2; a3; a4; a5] ++ firstn 12 Ex) ++ (pairs [] ++ skipn 12 Ex) = Ex)
      by (change (skipn 6 ([a0; a1; a2; a3; a4; a5] ++ firstn 12 Ex) ++ (pairs [] ++ skipn 12 Ex))
            with (firstn 12 Ex ++ skipn 12 Ex); apply firstn_skipn).
    unfold at_. rewrite Eskip. reflexivity. }
  assert (HRW : RW (sig_after (inj odd) Pre') q3 m0 m1 <> None) by (rewrite Hsig, ER; discriminate).
  destruct (rphase2N Pre' odd (inj odd) q3 m0 m1 [] (skipn 12 Ex) HRW HT) as [X0 [X1 [XR [EX RR2]]]].
  destruct (repeat Q0 k' ++ Cpre ++ [q3]) as [| oC R2c] eqn:EC.
  { exfalso. apply app_eq_nil in EC as [_ EC]. apply app_eq_nil in EC as [_ EC]. discriminate. }
  assert (Ey : oC = y).
  { assert (Z : (repeat Q0 k' ++ Cpre ++ [q3]) ++ [q2; q1] = y :: R2) by (rewrite <- EY, <- !app_assoc; reflexivity).
    rewrite EC in Z. injection Z as Z _. exact Z. }
  subst oC.
  assert (EP : Pre' ++ [q3] = Q0 :: Q0 :: y :: R2c) by (unfold Pre'; simpl; rewrite <- app_assoc, EC; reflexivity).
  rewrite EP in EX. change (List.hd q3 Pre') with Q0 in RR2.
  change (tl (new_states (inj odd) (Q0 :: Q0 :: y :: R2c)))
    with (fst (stage Q0 (snd (stage Q0 (inj odd)))) :: fst (stage y (snd (stage Q0 (snd (stage Q0 (inj odd))))))
          :: new_states (snd (stage y (snd (stage Q0 (snd (stage Q0 (inj odd))))))) R2c) in EX.
  simpl in EX. injection EX as EX0 EX1 EXR. subst X0 X1 XR.
  rewrite rfc2_rfc in RR2.
  set (NN := new_states (snd (stage y (snd (stage Q0 (snd (stage Q0 (inj odd))))))) R2c ++ [m0; m1]) in *.
  pose proof (estepN odd Q0 y [] (pairs NN ++ skipn 12 Ex)) as R3.
  rewrite start_app in R3.
  assert (EL : newwall odd (new_states (inj odd) [Q0; Q0; y]) ++ NN
               = repeat Q0 (kwall odd (S (S k'))) ++ (new_states (inj odd) (Cpre ++ [q3]) ++ [m0; m1])).
  { unfold NN. rewrite newwall_app, app_assoc.
    change (new_states (snd (stage y (snd (stage Q0 (snd (stage Q0 (inj odd))))))) R2c)
      with (new_states (sig_after (inj odd) [Q0; Q0; y]) R2c).
    rewrite <- new_states_cat.
    change ([Q0; Q0; y] ++ R2c) with (Q0 :: Q0 :: y :: R2c). rewrite <- EP.
    unfold Pre'. rewrite <- app_assoc, new_states_wall, <- app_assoc, newwall_wall. reflexivity. }
  rewrite EL in R3.
  rewrite EQ in R1.
  eapply rc_trans; [eapply rc_trans; [eapply rc_trans; [exact R0 | exact R1] | exact RR2] | exact R3].
Qed.

(* ---------- the counted checker ---------- *)

Inductive hresN := HNextN (n : N) (odd : bool) (k : nat) (C : list Q) (L : list bool) | HHaltN (n : N) | HStuckN (code : nat).

(* a sweep the stage model handles (the clock identity) *)
Definition abs_cnt (odd : bool) (k : nat) (C : list Q) : N :=
  Z.to_N (26 * (Z.of_nat k + Z.of_nat (vis (inj odd) C)) + 4 * (bsum (new_states (inj odd) C) - bsum C) - 3).

(* a sweep through the cut that comes back (int_count), n the literal run's steps *)
Definition int_cnt (odd : bool) (k : nat) (Cpre : list Q) (q3 q2 q1 m0 m1 : Q) (n : N) : N :=
  Z.to_N (26 * Z.of_nat (k - 1 + length Cpre) + 4 * (bsum (new_states (inj odd) Cpre) - bsum Cpre)
          + top (sig_after (inj odd) (removelast Cpre)) (last Cpre Q0) q3 q2 q1 m0 m1 + Z.of_N n).

(* the sweep in which the machine halts, n the literal run's steps up to the halt *)
Definition halt_cnt (odd : bool) (k : nat) (Cpre : list Q) (q3 q2 q1 : Q) (n : N) : N :=
  match repeat Q0 (k - 2) ++ Cpre ++ [q3; q2; q1] with
  | y :: R2 => kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1 + n
  | [] => 0
  end.

Fixpoint interactN (cm lf : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hresN :=
  match cm with
  | O => HStuckN 3
  | S cm' =>
    if Nat.ltb (length C) 4 then HStuckN 4 else
    if sg_eqb (sig_after (inj odd) C) SN
    then interactN cm' lf odd k (removelast C) (rest (last C Q0) ++ L)
    else
    match split3 C, L with
    | Some (Cpre, q3, q2, q1), x :: r =>
        match FW (snd (stage q3 (sig_after (inj odd) Cpre))) q2 q1 Q0, TR (sig_after (inj odd) Cpre) q3 q2 with
        | Some (qa, wa), Some t3 =>
            match lrunN lf qa (rev (firstn 12 wa)) x r with
            | LHaltN n => HHaltN (halt_cnt odd k Cpre q3 q2 q1 n)
            | LOutN => HStuckN 5
            | LExitN n qx Ex =>
                match find_m (sig_after (inj odd) Cpre) q3 qx t3 (firstn 12 Ex) with
                | Some (m0, m1) =>
                    HNextN (int_cnt odd k Cpre q3 q2 q1 m0 m1 n)
                           (negb odd) (kwall odd k) (new_states (inj odd) (Cpre ++ [q3]) ++ [m0; m1]) (skipn 12 Ex)
                | None => interactN cm' lf odd k (removelast C) (rest (last C Q0) ++ L)
                end
            end
        | _, _ => HStuckN 6
        end
    | _, _ => HStuckN 7
    end
  end.

Definition hstepN (cm lf : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hresN :=
  if Nat.ltb k 2 then HStuckN 1 else
  match C with
  | [] => HStuckN 2
  | _ :: _ =>
      if sg_eqb (sig_after (inj odd) (removelast C)) SN
      then HNextN (abs_cnt odd k C) (negb odd) (kwall odd k) (new_states (inj odd) C) L
      else interactN cm lf odd k C L
  end.

(* the checker run of hrun2, adding up the steps (acc so far) *)
Fixpoint hrun2N (n cm lf tgt : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) (acc : N) : hresN :=
  match n with
  | O => HNextN acc odd k C L
  | S n' =>
      match hstepN cm lf odd k C L with
      | HNextN d odd' k' C' L' =>
          let p := reabs (tgt - length C') C' L' in hrun2N n' cm lf tgt odd' k' (fst p) (snd p) (acc + d)
      | HHaltN d => HHaltN (acc + d)
      | res => res
      end
  end.

(* ---------- soundness ---------- *)

Lemma abstract_soundN : forall odd k C L,
  (2 <= k)%nat -> C <> [] -> sig_after (inj odd) (removelast C) = SN ->
  rc (abs_cnt odd k C) (hconf odd k C L) (hconf (negb odd) (kwall odd k) (new_states (inj odd) C) L).
Proof.
  intros odd k C L Hk HC HS.
  destruct k as [| [| k']]; [lia | lia |].
  assert (HS' : sig_after (inj odd) (removelast (Q0 :: Q0 :: repeat Q0 k' ++ C)) = SN).
  { change (Q0 :: Q0 :: repeat Q0 k' ++ C) with (repeat Q0 (S (S k')) ++ C).
    rewrite removelast_app by exact HC. rewrite sig_after_wall. exact HS. }
  pose proof (sweep_turnN odd (repeat Q0 k' ++ C) L HS') as R.
  pose proof (clock_wall odd k' C HS') as CW.
  assert (E : abs_cnt odd (S (S k')) C = sweep_cnt odd (repeat Q0 k' ++ C)).
  { unfold abs_cnt. rewrite <- (N2Z.id (sweep_cnt odd (repeat Q0 k' ++ C))), CW. f_equal. lia. }
  rewrite E. unfold hconf.
  change (Q0 :: Q0 :: repeat Q0 k' ++ C) with (repeat Q0 (S (S k')) ++ C) in R.
  rewrite new_states_wall, newwall_wall in R. exact R.
Qed.

Lemma interactN_sound : forall cm lf odd k C L,
  (2 <= k)%nat ->
  (forall d odd' k' C' L', interactN cm lf odd k C L = HNextN d odd' k' C' L' -> rc d (hconf odd k C L) (hconf odd' k' C' L'))
  /\ (forall d, interactN cm lf odd k C L = HHaltN d -> halts_at d (hconf odd k C L)).
Proof.
  induction cm as [| cm IH]; intros lf odd k C L Hk; cbn [interactN]; [split; intros; discriminate |].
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
    assert (HCp : Cpre <> []) by (intros ->; simpl in Elen; lia).
    destruct k as [| [| k']]; [lia | lia |].
    destruct (repeat Q0 k' ++ Cpre ++ [q3; q2; q1]) as [| y R2] eqn:EY.
    { exfalso. apply app_eq_nil in EY as [_ EY]. apply app_eq_nil in EY as [_ EY]. discriminate. }
    destruct (lrunN lf qa (rev (firstn 12 wa)) x r) as [n | | n qx Ex] eqn:ELr.
    + split; [intros; discriminate | intros d Hd].
      injection Hd as <-. unfold halt_cnt. replace ((S (S k') - 2)%nat) with k' by lia. rewrite EY.
      exact (arrive_haltN lf odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 n ES EFa ETa EY ELr).
    + split; intros; discriminate.
    + destruct (find_m (sig_after (inj odd) Cpre) q3 qx t3 (firstn 12 Ex)) as [[m0 m1] |] eqn:EM.
      * split; [| intros; discriminate].
        intros d odd' k2 C' L' H. injection H as <- <- <- <- <-.
        pose proof (arrive_nextN lf odd k' Cpre q3 q2 q1 x r qa wa t3 qx Ex m0 m1 y R2 n ES EFa ETa EY ELr EM) as R.
        destruct (to_arrivalN odd k' Cpre q3 q2 q1 x r qa wa t3 y R2 ES EFa ETa EY) as [_ [_ HE]].
        pose proof (int_count odd k' Cpre q3 q2 q1 y R2 m0 m1 HCp EY HE) as IC.
        assert (Ecnt : int_cnt odd (S (S k')) Cpre q3 q2 q1 m0 m1 n
                       = (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1 + n
                          + r2cnt (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3 m0 m1 + kE odd Q0 y)%N).
        { unfold int_cnt.
          rewrite <- (N2Z.id (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kF (sig_after (inj odd) Cpre) q3 q2 q1 + n
                          + r2cnt (inj odd) (repeat Q0 (S (S k')) ++ Cpre) q3 m0 m1 + kE odd Q0 y)%N).
          f_equal. rewrite !N2Z.inj_add in IC |- *. lia. }
        rewrite Ecnt. exact R.
      * rewrite (cut_move odd (S (S k')) (Cpre ++ [q3; q2; q1]) (x :: r)) by exact HC.
        exact (IH lf odd (S (S k')) (removelast (Cpre ++ [q3; q2; q1])) (rest (last (Cpre ++ [q3; q2; q1]) Q0) ++ x :: r) Hk).
Qed.

Lemma hstepN_sound : forall cm lf odd k C L,
  (forall d odd' k' C' L', hstepN cm lf odd k C L = HNextN d odd' k' C' L' -> rc d (hconf odd k C L) (hconf odd' k' C' L'))
  /\ (forall d, hstepN cm lf odd k C L = HHaltN d -> halts_at d (hconf odd k C L)).
Proof.
  intros cm lf odd k C L. unfold hstepN.
  destruct (Nat.ltb k 2) eqn:Ek; [split; intros; discriminate |].
  apply Nat.ltb_ge in Ek.
  destruct C as [| c C0]; [split; intros; discriminate |].
  destruct (sg_eqb (sig_after (inj odd) (removelast (c :: C0))) SN) eqn:ES.
  - split; [| intros; discriminate].
    intros d odd' k' C' L' H. injection H as <- <- <- <- <-.
    apply abstract_soundN; [exact Ek | discriminate | apply sg_eqb_true; exact ES].
  - exact (interactN_sound cm lf odd k (c :: C0) L Ek).
Qed.

Theorem hrun2N_halt : forall n cm lf tgt odd k C L acc m,
  hrun2N n cm lf tgt odd k C L acc = HHaltN m -> exists d, m = (acc + d)%N /\ halts_at d (hconf odd k C L).
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k C L acc m H; cbn [hrun2N] in H; [discriminate |].
  destruct (hstepN_sound cm lf odd k C L) as [HN HH].
  destruct (hstepN cm lf odd k C L) as [d odd' k' C' L' | d | c] eqn:E.
  - destruct (IH _ _ _ _ _ _ _ _ _ H) as [d2 [Hm Hd2]].
    rewrite <- reabs_ok in Hd2.
    exists (d + d2)%N. split; [rewrite Hm; lia |].
    exact (rc_halts_at _ _ _ _ (HN _ _ _ _ _ eq_refl) Hd2).
  - injection H as <-. exists d. split; [reflexivity | exact (HH _ eq_refl)].
  - discriminate.
Qed.

Corollary hrun2N_halts_at : forall n cm lf tgt odd k C L m,
  hrun2N n cm lf tgt odd k C L 0 = HHaltN m -> halts_at m (hconf odd k C L).
Proof.
  intros n cm lf tgt odd k C L m H. destruct (hrun2N_halt _ _ _ _ _ _ _ _ _ _ H) as [d [-> Hd]]. exact Hd.
Qed.
