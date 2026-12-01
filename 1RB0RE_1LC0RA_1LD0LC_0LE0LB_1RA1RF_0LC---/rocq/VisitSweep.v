(* Layer 2 for visits: a sweep whose signal leaves the counter as O0 runs through the fresh pairs
   to the cut, does the visit (Visits.v), and comes back; the result is the stage-model update and
   the next tail. Also the first sweep after the anchor, by computation. *)

From Stdlib Require Import List NArith Bool.
Import ListNotations.
From BB6 Require Import TM Reach Anchor Counter Wall Sweep Visits.

Lemma sig_after_cat : forall X Y s, sig_after s (X ++ Y) = sig_after (sig_after s X) Y.
Proof. induction X as [| q X IH]; intros Y s; [reflexivity | exact (IH Y _)]. Qed.

Lemma sig_after_SN : forall Y, sig_after SN Y = SN.
Proof. induction Y as [| q Y IH]; [reflexivity | exact IH]. Qed.

Lemma new_states_O0_Q2 : forall n, new_states SO0 (repeat Q2 n) = repeat Q2 n.
Proof.
  induction n as [| n IH]; [reflexivity |].
  unfold new_states in *. simpl. f_equal. exact IH.
Qed.

Lemma pairs_repeat : forall n, pairs (repeat Q2 n) = rep n (rest Q2).
Proof.
  induction n as [| n IH]; [reflexivity |].
  change (repeat Q2 (S n)) with (Q2 :: repeat Q2 n). rewrite pairs_cons, IH. reflexivity.
Qed.

Lemma app_last3 : forall (P Z : list Q) a b c x y z,
  P ++ [a; b; c] = Z ++ [x; y; z] -> P = Z /\ a = x /\ b = y /\ c = z.
Proof.
  intros P Z a b c x y z H.
  replace (P ++ [a; b; c]) with (((P ++ [a]) ++ [b]) ++ [c]) in H by (rewrite <- !app_assoc; reflexivity).
  replace (Z ++ [x; y; z]) with (((Z ++ [x]) ++ [y]) ++ [z]) in H by (rewrite <- !app_assoc; reflexivity).
  apply app_inj_tail in H as [H Hc]. apply app_inj_tail in H as [H Hb]. apply app_inj_tail in H as [H Ha].
  auto.
Qed.

(* the forward front moves across X without turning, as long as the signal passes all of it *)
Lemma fmove : forall X odd s0 Pre o2 o1 o0 Post t,
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  trs_ok s0 Pre o2 ->
  sig_after (sig_after s0 Pre) (o2 :: o1 :: o0 :: X) <> SN ->
  exists Pre' o2' o1' o0',
    reaches (ffc odd s0 Pre o2 o1 o0 (X ++ Post) t) (ffc odd s0 Pre' o2' o1' o0' Post t)
    /\ FW (sig_after s0 Pre') o2' o1' o0' <> None
    /\ trs_ok s0 Pre' o2'
    /\ Pre' ++ [o2'; o1'; o0'] = Pre ++ o2 :: o1 :: o0 :: X.
Proof.
  induction X as [| o3 X IH]; intros odd s0 Pre o2 o1 o0 Post t HF HT HS.
  - exists Pre, o2, o1, o0. repeat split; try assumption. apply reaches_refl.
  - assert (ET : turns (sig_after s0 Pre) o2 o1 o0 = false).
    { destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET; [| reflexivity].
      exfalso. apply HS. pose proof (turn_stops _ _ _ _ HF ET) as Z.
      change (sig_after (snd (stage o0 (snd (stage o1 (snd (stage o2 (sig_after s0 Pre))))))) (o3 :: X) = SN).
      rewrite Z. apply sig_after_SN. }
    destruct (fstep odd s0 Pre o2 o1 o0 o3 (X ++ Post) t HF ET) as [R1 [HF' HTR]].
    assert (HT' : trs_ok s0 (Pre ++ [o2]) o1) by (apply trs_ok_app1; assumption).
    assert (HS' : sig_after (sig_after s0 (Pre ++ [o2])) (o1 :: o0 :: o3 :: X) <> SN)
      by (rewrite sig_after_app; exact HS).
    destruct (IH odd s0 (Pre ++ [o2]) o1 o0 o3 Post t HF' HT' HS')
      as [Pre' [o2' [o1' [o0' [R2 [A1 [A2 A3]]]]]]].
    exists Pre', o2', o1', o0'. repeat split; try assumption.
    + exact (reaches_trans _ _ _ R1 R2).
    + rewrite A3, <- app_assoc. reflexivity.
Qed.

(* A visit sweep. The pair states are the two wall pairs, A (where the signal leaves as O0), and
   3 + fin fresh pairs up to the tail tv; the visit lemma (one of Visits.visit_v) turns tv into
   tv' and leaves 2 + fout fresh pairs before it, so 4 + fout after A. *)
Theorem sweep_visit : forall odd A fin fout k tv tv',
  (forall l, visit_spec k fin fout tv tv' l) ->
  sig_after (inj odd) (Q0 :: Q0 :: A) = SO0 ->
  reaches (start odd (Q0 :: Q0 :: A ++ repeat Q2 (3 + fin)) tv)
          (start (negb odd) (newwall odd (new_states (inj odd) (Q0 :: Q0 :: A ++ repeat Q2 (4 + fout)))) tv').
Proof.
  intros odd A fin fout k tv tv' HV HS.
  set (s0 := inj odd) in *.
  assert (EA : exists y X, A ++ [Q2; Q2; Q2] = y :: X)
    by (destruct A as [| a A]; [exists Q2, [Q2; Q2] | exists a, (A ++ [Q2; Q2; Q2])]; reflexivity).
  destruct EA as [y [X EA]].
  assert (EL : A ++ repeat Q2 (3 + fin) = y :: X ++ repeat Q2 fin).
  { change (repeat Q2 (3 + fin)) with ([Q2; Q2; Q2] ++ repeat Q2 fin). rewrite app_assoc, EA. reflexivity. }
  rewrite EL.
  pose proof (sstep odd y (X ++ repeat Q2 fin) tv) as R0.
  assert (HF0 : FW (sig_after s0 []) Q0 Q0 y <> None) by apply fw_wall.
  assert (HS0 : sig_after (sig_after s0 []) (Q0 :: Q0 :: y :: X) <> SN).
  { change (sig_after s0 []) with s0.
    replace (Q0 :: Q0 :: y :: X) with ((Q0 :: Q0 :: A) ++ [Q2; Q2; Q2]) by (simpl; rewrite EA; reflexivity).
    rewrite sig_after_cat, HS. vm_compute. discriminate. }
  destruct (fmove X odd s0 [] Q0 Q0 y (repeat Q2 fin) tv HF0 I HS0)
    as [Pre' [o2' [o1' [o0' [R1 [HF1 [HT1 HL1]]]]]]].
  assert (HL2 : Pre' ++ [o2'; o1'; o0'] = (Q0 :: Q0 :: A) ++ [Q2; Q2; Q2])
    by (rewrite HL1; simpl; rewrite EA; reflexivity).
  destruct (app_last3 _ _ _ _ _ _ _ _ HL2) as [-> [-> [-> ->]]].
  (* the visit *)
  assert (R2 : reaches (ffc odd s0 (Q0 :: Q0 :: A) Q2 Q2 Q2 (repeat Q2 fin) tv)
                       (rfc odd s0 ((Q0 :: Q0 :: A) ++ [Q2]) Q2 (Q2 :: Q2 :: repeat Q2 fout) tv')).
  { pose proof (HV (rev (trs s0 (Q0 :: Q0 :: A) Q2) ++ region odd)) as V. unfold visit_spec in V.
    unfold ffc, rfc. rewrite sig_after_app, HS.
    assert (Hq : snd (stage Q2 SO0) = SO0) by reflexivity.
    assert (Hn : new_states SO0 (Q2 :: Q2 :: repeat Q2 fout) = Q2 :: Q2 :: repeat Q2 fout)
      by exact (new_states_O0_Q2 (2 + fout)).
    rewrite !Hq, Hn. cbv beta iota.
    rewrite trs_app, HS.
    destruct (FW SO0 Q2 Q2 Q2) as [[stF wF] |] eqn:E1; [| contradiction].
    destruct (RW SO0 Q2 Q2 Q2) as [[stR wR] |] eqn:E2; [| contradiction].
    destruct (TR SO0 Q2 Q2) as [tr |] eqn:E3; [| contradiction].
    apply run_reaches with (n := k).
    unfold trc. rewrite E3, !pairs_repeat.
    replace (rev (trs s0 (Q0 :: Q0 :: A) Q2 ++ tr) ++ region odd)
      with (rev tr ++ (rev (trs s0 (Q0 :: Q0 :: A) Q2) ++ region odd))
      by (rewrite rev_app_distr, app_assoc; reflexivity).
    exact V. }
  (* the return pass and the end *)
  assert (Hrw : rw_ok s0 ((Q0 :: Q0 :: A) ++ [Q2]) Q2 (Q2 :: Q2 :: repeat Q2 fout)).
  { unfold rw_ok. rewrite sig_after_app, HS.
    assert (Hq : snd (stage Q2 SO0) = SO0) by reflexivity.
    assert (Hn : new_states SO0 (Q2 :: Q2 :: repeat Q2 fout) = Q2 :: Q2 :: repeat Q2 fout)
      by exact (new_states_O0_Q2 (2 + fout)).
    rewrite !Hq, Hn. vm_compute. discriminate. }
  assert (Htr : trs_ok s0 ((Q0 :: Q0 :: A) ++ [Q2]) Q2)
    by (apply trs_ok_app1; [exact HT1 | rewrite HS; vm_compute; discriminate]).
  destruct (rphase ((Q0 :: Q0 :: A) ++ [Q2]) odd s0 Q2 (Q2 :: Q2 :: repeat Q2 fout) tv' Hrw Htr) as [R3 _].
  assert (EB : exists oC R2, A ++ repeat Q2 (4 + fout) = oC :: R2)
    by (destruct A as [| a A]; eexists; eexists; reflexivity).
  destruct EB as [oC [R5 EB]].
  assert (EQ : tl (((Q0 :: Q0 :: A) ++ [Q2]) ++ [Q2]) ++ (Q2 :: Q2 :: repeat Q2 fout) = Q0 :: oC :: R5).
  { rewrite <- EB. simpl. rewrite <- !app_assoc. reflexivity. }
  rewrite EQ in R3. change (List.hd Q2 ((Q0 :: Q0 :: A) ++ [Q2])) with Q0 in R3.
  pose proof (estep odd Q0 oC R5 tv') as R4.
  rewrite EB.
  eapply reaches_trans; [exact R0 |].
  eapply reaches_trans; [exact R1 |].
  eapply reaches_trans; [exact R2 |].
  eapply reaches_trans; [exact R3 |].
  exact R4.
Qed.

(* The first sweep after the anchor (ending at bounce 349) has a single wall pair, so it is done by
   computation: it is a visit, and afterwards the wall has two pairs and the tail is tail_1. *)
Lemma first_sweep :
  run 5157%N (mk E [] false (rep 3 b ++ rest Q3 ++ rep 164 (rest Q2) ++ T0))
  = Some (start false (Q0 :: Q0 :: Q3 :: Q0 :: repeat Q2 163) tail_1).
Proof. vm_compute. reflexivity. Qed.

Corollary anchor_to_349 :
  reaches blank (start false (Q0 :: Q0 :: Q3 :: Q0 :: repeat Q2 163) tail_1).
Proof.
  eapply reaches_trans; [exact (run_reaches _ _ _ anchor_exact) | exact (run_reaches _ _ _ first_sweep)].
Qed.
