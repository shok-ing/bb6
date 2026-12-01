(* Exact step counts for a sweep that turns inside the counter.

   sweep_cnt odd P2 is computed from the stage model alone: the start rule's steps, each forward
   step's (Counter.kF of its window label), the turn's (kT), each return step's (kR) and the end
   rule's (kE). sweep_turnN: from the start of the sweep, the machine reaches the next sweep's start
   in exactly sweep_cnt steps. *)

From Stdlib Require Import List NArith Bool Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Wall Sweep.

Open Scope N_scope.

(* ---------- the single steps, counted ---------- *)

Lemma fstepN : forall odd s0 Pre o2 o1 o0 o3 Post t,
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  turns (sig_after s0 Pre) o2 o1 o0 = false ->
  rc (kF (sig_after s0 Pre) o2 o1 o0) (ffc odd s0 Pre o2 o1 o0 (o3 :: Post) t) (ffc odd s0 (Pre ++ [o2]) o1 o0 o3 Post t).
Proof.
  intros odd s0 Pre o2 o1 o0 o3 Post t HF HT.
  pose proof (fwd_all (sig_after s0 Pre) o2 o1 o0 o3 (rev (trs s0 Pre o2) ++ region odd) (pairs Post ++ t)) as F.
  unfold fwd_spec in F. unfold ffc. rewrite sig_after_app, trs_app.
  destruct (FW (sig_after s0 Pre) o2 o1 o0) as [[st w] |] eqn:E1; [| congruence].
  rewrite HT in F.
  destruct (FW (snd (stage o2 (sig_after s0 Pre))) o1 o0 o3) as [[st' w'] |] eqn:E2; [| contradiction].
  destruct (TR (sig_after s0 Pre) o2 o1) as [tr |] eqn:E3; [| contradiction].
  unfold rc, trc. rewrite E3.
  replace (rev (trs s0 Pre o2 ++ tr) ++ region odd) with (rev tr ++ (rev (trs s0 Pre o2) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (o3 :: Post) ++ t) with (rest o3 ++ (pairs Post ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

Lemma tstepN : forall odd s0 Pre q3 o2 o1 o0 Post t,
  FW (sig_after s0 (Pre ++ [q3])) o2 o1 o0 <> None ->
  turns (sig_after s0 (Pre ++ [q3])) o2 o1 o0 = true ->
  TR (sig_after s0 Pre) q3 o2 <> None ->
  rc (kT (sig_after s0 (Pre ++ [q3])) o2 o1 o0)
     (ffc odd s0 (Pre ++ [q3]) o2 o1 o0 Post t) (rfc odd s0 Pre q3 (o2 :: o1 :: o0 :: Post) t).
Proof.
  intros odd s0 Pre q3 o2 o1 o0 Post t HF HT HTR.
  rewrite sig_after_app in HF, HT |- *.
  set (s3 := sig_after s0 Pre) in *.
  set (s2 := snd (stage q3 s3)) in *.
  pose proof (turn_stops _ _ _ _ HF HT) as HS.
  pose proof (turn_all s3 q3 s2 o2 o1 o0 (rev (trs s0 Pre q3) ++ region odd) (pairs Post ++ t)) as F.
  unfold turn_spec in F.
  assert (Hns : new_states s2 (o2 :: o1 :: o0 :: Post)
                = fst (stage o2 s2) :: fst (stage o1 (snd (stage o2 s2)))
                  :: fst (stage o0 (snd (stage o1 (snd (stage o2 s2))))) :: Post).
  { unfold new_states. simpl. fold (new_states (snd (stage o0 (snd (stage o1 (snd (stage o2 s2)))))) Post).
    rewrite HS, new_states_SN. reflexivity. }
  unfold ffc, rfc. rewrite sig_after_app, trs_app. fold s3. fold s2. rewrite Hns.
  destruct (FW s2 o2 o1 o0) as [[st w] |] eqn:E1; [| congruence].
  rewrite HT, sg_eqb_refl in F.
  destruct (TR s3 q3 o2) as [t3 |] eqn:E3; [| congruence].
  destruct (RW s3 q3 (fst (stage o2 s2)) (fst (stage o1 (snd (stage o2 s2))))) as [[st' w'] |] eqn:E4;
    [| contradiction].
  unfold rc, trc. rewrite E3.
  replace (rev (trs s0 Pre q3 ++ t3) ++ region odd) with (rev t3 ++ (rev (trs s0 Pre q3) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (fst (stage o0 (snd (stage o1 (snd (stage o2 s2))))) :: Post) ++ t)
    with (rest (fst (stage o0 (snd (stage o1 (snd (stage o2 s2)))))) ++ (pairs Post ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

(* the steps of one return step, from its window label *)
Definition rkcnt (s0 : Sg) (Pre : list Q) (q1 : Q) (Rest : list Q) : N :=
  match new_states (snd (stage q1 (sig_after s0 Pre))) Rest with
  | m0 :: m1 :: _ => kR (sig_after s0 Pre) q1 m0 m1
  | _ => 0
  end.

Lemma rstepN : forall odd s0 Pre q2 q1 Rest t,
  rw_ok s0 (Pre ++ [q2]) q1 Rest ->
  TR (sig_after s0 Pre) q2 q1 <> None ->
  rc (rkcnt s0 (Pre ++ [q2]) q1 Rest) (rfc odd s0 (Pre ++ [q2]) q1 Rest t) (rfc odd s0 Pre q2 (q1 :: Rest) t).
Proof.
  intros odd s0 Pre q2 q1 Rest t HR HTR.
  unfold rw_ok, rfc, rkcnt in *. rewrite sig_after_app, trs_app in *.
  set (s2 := sig_after s0 Pre) in *.
  set (s1 := snd (stage q2 s2)) in *.
  assert (Hns : new_states s1 (q1 :: Rest) = fst (stage q1 s1) :: new_states (snd (stage q1 s1)) Rest)
    by reflexivity.
  rewrite Hns.
  destruct (new_states (snd (stage q1 s1)) Rest) as [| m0 [| m1 NP]] eqn:EN; try contradiction.
  pose proof (ret_all s2 q2 s1 q1 m0 m1 (rev (trs s0 Pre q2) ++ region odd) (pairs NP ++ t)) as F.
  unfold ret_spec in F.
  destruct (RW s1 q1 m0 m1) as [[st w] |] eqn:E1; [| congruence].
  fold s1 in F. rewrite sg_eqb_refl in F.
  destruct (TR s2 q2 q1) as [t2 |] eqn:E3; [| congruence].
  destruct (RW s2 q2 (fst (stage q1 s1)) m0) as [[st' w'] |] eqn:E4; [| contradiction].
  unfold rc, trc. rewrite E3.
  replace (rev (trs s0 Pre q2 ++ t2) ++ region odd) with (rev t2 ++ (rev (trs s0 Pre q2) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (m1 :: NP) ++ t) with (rest m1 ++ (pairs NP ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

Lemma sstepN : forall odd oC R2 t,
  rc (kS odd Q0 oC) (start odd (Q0 :: Q0 :: oC :: R2) t) (ffc odd (inj odd) [] Q0 Q0 oC R2 t).
Proof.
  intros odd oC R2 t.
  pose proof (start_all odd Q0 oC (pairs R2 ++ t)) as S. unfold start_spec in S.
  unfold ffc, start. unfold sig_after at 1. simpl upd. simpl snd.
  destruct (FW (inj odd) Q0 Q0 oC) as [[st w] |] eqn:E; [| exfalso; exact (fw_wall odd Q0 oC E)].
  unfold rc.
  replace (extra odd ++ pairs (Q0 :: Q0 :: oC :: R2) ++ t)
    with (extra odd ++ rest Q0 ++ rest Q0 ++ rest oC ++ pairs R2 ++ t)
    by (rewrite !pairs_cons, <- !app_assoc; reflexivity).
  exact S.
Qed.

Lemma estepN : forall odd oB oC R2 t,
  rc (kE odd oB oC) (rfc odd (inj odd) [] Q0 (oB :: oC :: R2) t)
     (start (negb odd) (newwall odd (new_states (inj odd) (Q0 :: oB :: oC :: R2))) t).
Proof.
  intros odd oB oC R2 t.
  set (s1 := snd (stage Q0 (inj odd))).
  set (nB := fst (stage oB s1)).
  set (nC := fst (stage oC (snd (stage oB s1)))).
  set (NP := new_states (snd (stage oC (snd (stage oB s1)))) R2).
  pose proof (end_all odd oB oC (pairs NP ++ t)) as F.
  unfold end_spec in F. cbv zeta in F. fold s1 nB nC in F.
  destruct (FW (inj odd) Q0 oB oC) as [p |] eqn:E0; [| exfalso; exact (fw_wall odd oB oC E0)].
  unfold rfc.
  change (sig_after (inj odd) []) with (inj odd).
  change (new_states (snd (stage Q0 (inj odd))) (oB :: oC :: R2)) with (nB :: nC :: NP).
  cbv beta iota.
  destruct (RW (inj odd) Q0 nB nC) as [[st w] |] eqn:E1; [| contradiction].
  unfold rc.
  change (rev (trs (inj odd) [] Q0) ++ region odd) with (region odd).
  rewrite F. unfold start. f_equal. f_equal.
  change (new_states (inj odd) (Q0 :: oB :: oC :: R2))
    with (fst (stage Q0 (inj odd)) :: nB :: nC :: NP).
  destruct odd; simpl newwall; simpl negb; simpl extra;
    rewrite ?pairs_cons; simpl (fst (stage Q0 _)); simpl rest; simpl b;
    repeat rewrite <- app_assoc; reflexivity.
Qed.

(* ---------- the two phases, counted ---------- *)

Fixpoint fcnt (Post : list Q) (s : Sg) (o2 o1 o0 : Q) : N :=
  if turns s o2 o1 o0 then 0 else
  match Post with
  | [] => 0
  | o3 :: Post' => kF s o2 o1 o0 + fcnt Post' (snd (stage o2 s)) o1 o0 o3
  end.

(* where the forward phase turns: the pairs behind it, its window, and the pairs ahead *)
Fixpoint fend (Post Pre : list Q) (s : Sg) (o2 o1 o0 : Q) : list Q * Q * Q * Q * list Q :=
  if turns s o2 o1 o0 then (Pre, o2, o1, o0, Post) else
  match Post with
  | [] => (Pre, o2, o1, o0, [])
  | o3 :: Post' => fend Post' (Pre ++ [o2]) (snd (stage o2 s)) o1 o0 o3
  end.

Lemma fphaseN : forall Post odd s0 Pre o2 o1 o0 t Pre' o2' o1' o0' Post',
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  trs_ok s0 Pre o2 ->
  sig_after (sig_after s0 Pre) (removelast (o2 :: o1 :: o0 :: Post)) = SN ->
  fend Post Pre (sig_after s0 Pre) o2 o1 o0 = (Pre', o2', o1', o0', Post') ->
  rc (fcnt Post (sig_after s0 Pre) o2 o1 o0) (ffc odd s0 Pre o2 o1 o0 Post t) (ffc odd s0 Pre' o2' o1' o0' Post' t)
  /\ FW (sig_after s0 Pre') o2' o1' o0' <> None
  /\ turns (sig_after s0 Pre') o2' o1' o0' = true
  /\ trs_ok s0 Pre' o2'
  /\ (exists X, Pre' = Pre ++ X)
  /\ Pre' ++ o2' :: o1' :: o0' :: Post' = Pre ++ o2 :: o1 :: o0 :: Post.
Proof.
  induction Post as [| o3 Post IH]; intros odd s0 Pre o2 o1 o0 t Pre' o2' o1' o0' Post' HF HT HS HE;
    cbn [fend fcnt] in HE |- *.
  - destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET.
    + injection HE as <- <- <- <- <-.
      refine (conj (rc_refl _) (conj HF (conj ET (conj HT (conj (ex_intro _ [] _) eq_refl))))).
      rewrite app_nil_r. reflexivity.
    + exfalso. apply (noturn_pass _ _ _ _ HF ET). exact HS.
  - destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET.
    + injection HE as <- <- <- <- <-.
      refine (conj (rc_refl _) (conj HF (conj ET (conj HT (conj (ex_intro _ [] _) eq_refl))))).
      rewrite app_nil_r. reflexivity.
    + destruct (fstep odd s0 Pre o2 o1 o0 o3 Post t HF ET) as [_ [HF' HTR]].
      pose proof (fstepN odd s0 Pre o2 o1 o0 o3 Post t HF ET) as R1.
      assert (HT' : trs_ok s0 (Pre ++ [o2]) o1) by (apply trs_ok_app1; assumption).
      assert (HS' : sig_after (sig_after s0 (Pre ++ [o2])) (removelast (o1 :: o0 :: o3 :: Post)) = SN)
        by (rewrite sig_after_app; exact HS).
      rewrite <- sig_after_app in HE |- *.
      destruct (IH odd s0 (Pre ++ [o2]) o1 o0 o3 t Pre' o2' o1' o0' Post' HF' HT' HS' HE)
        as [R2 [A1 [A2 [A3 [[X HX] A5]]]]].
      repeat split; try assumption.
      * exact (rc_trans _ _ _ _ _ R1 R2).
      * exists (o2 :: X). rewrite HX, <- app_assoc. reflexivity.
      * rewrite A5, <- app_assoc. reflexivity.
Qed.

Fixpoint rcnt_r (s0 : Sg) (RP : list Q) (q1 : Q) (Rest : list Q) : N :=
  match RP with
  | [] => 0
  | q2 :: RP' => rkcnt s0 (rev RP' ++ [q2]) q1 Rest + rcnt_r s0 RP' q2 (q1 :: Rest)
  end.

Definition rcnt (s0 : Sg) (Pre : list Q) (q1 : Q) (Rest : list Q) : N := rcnt_r s0 (rev Pre) q1 Rest.

Lemma rphaseN : forall Pre odd s0 q1 Rest t,
  rw_ok s0 Pre q1 Rest -> trs_ok s0 Pre q1 ->
  rc (rcnt s0 Pre q1 Rest) (rfc odd s0 Pre q1 Rest t) (rfc odd s0 [] (List.hd q1 Pre) (tl (Pre ++ [q1]) ++ Rest) t).
Proof.
  induction Pre as [| q2 Pre IH] using rev_ind; intros odd s0 q1 Rest t HR HT.
  - apply rc_refl.
  - destruct (trs_ok_app2 _ _ _ _ HT) as [HT' HTR].
    destruct (rstep odd s0 Pre q2 q1 Rest t HR HTR) as [_ HR'].
    pose proof (rstepN odd s0 Pre q2 q1 Rest t HR HTR) as R1.
    pose proof (IH odd s0 q2 (q1 :: Rest) t HR' HT') as R2.
    unfold rcnt. rewrite rev_unit. cbn [rcnt_r]. rewrite rev_involutive.
    rewrite hd_app1, tl_app2.
    exact (rc_trans _ _ _ _ _ R1 R2).
Qed.

(* ---------- one bounce, counted ---------- *)

Definition sweep_cnt (odd : bool) (P2 : list Q) : N :=
  match P2 with
  | oC :: o3 :: R3 =>
      match fend R3 [Q0] (sig_after (inj odd) [Q0]) Q0 oC o3 with
      | (Pre', o2', o1', o0', Post') =>
          match rev Pre' with
          | q3 :: rP0 =>
              kS odd Q0 oC + (kF (sig_after (inj odd) []) Q0 Q0 oC + (fcnt R3 (sig_after (inj odd) [Q0]) Q0 oC o3
              + (kT (sig_after (inj odd) Pre') o2' o1' o0'
              + (rcnt (inj odd) (rev rP0) q3 (o2' :: o1' :: o0' :: Post') + kE odd Q0 oC))))
          | [] => 0
          end
      end
  | _ => 0
  end.

Lemma rev_cons_split : forall (l : list Q) x r, rev l = x :: r -> l = rev r ++ [x].
Proof. intros l x r H. rewrite <- (rev_involutive l), H. reflexivity. Qed.

Theorem sweep_turnN : forall odd P2 t,
  sig_after (inj odd) (removelast (Q0 :: Q0 :: P2)) = SN ->
  rc (sweep_cnt odd P2) (start odd (Q0 :: Q0 :: P2) t)
     (start (negb odd) (newwall odd (new_states (inj odd) (Q0 :: Q0 :: P2))) t).
Proof.
  intros odd P2 t HS.
  destruct P2 as [| oC [| o3 R3]].
  - exfalso. destruct odd; discriminate HS.
  - exfalso. destruct odd; discriminate HS.
  - unfold sweep_cnt.
    set (s0 := inj odd) in *.
    pose proof (sstepN odd oC (o3 :: R3) t) as R0.
    assert (HT0 : turns (sig_after s0 []) Q0 Q0 oC = false) by apply first_noturn.
    assert (HF0 : FW (sig_after s0 []) Q0 Q0 oC <> None) by apply fw_wall.
    destruct (fstep odd s0 [] Q0 Q0 oC o3 R3 t HF0 HT0) as [_ [HF1 HTR1]].
    pose proof (fstepN odd s0 [] Q0 Q0 oC o3 R3 t HF0 HT0) as R1.
    assert (HT1 : trs_ok s0 [Q0] Q0) by (simpl; split; [exact HTR1 | exact I]).
    assert (HS1 : sig_after (sig_after s0 [Q0]) (removelast (Q0 :: oC :: o3 :: R3)) = SN)
      by (destruct odd; exact HS).
    change ([] ++ [Q0]) with [Q0] in HF1, R1.
    destruct (fend R3 [Q0] (sig_after s0 [Q0]) Q0 oC o3) as [[[[Pre' o2'] o1'] o0'] Post'] eqn:EF.
    destruct (fphaseN R3 odd s0 [Q0] Q0 oC o3 t Pre' o2' o1' o0' Post' HF1 HT1 HS1 EF)
      as [R2 [A1 [A2 [A3 [[X HX] A5]]]]].
    destruct (rev Pre') as [| q3 rP0] eqn:ER.
    { exfalso. rewrite HX in ER. apply (f_equal (@length Q)) in ER. rewrite length_rev in ER. simpl in ER. discriminate. }
    apply rev_cons_split in ER.
    set (Pre0 := rev rP0) in *.
    rewrite ER in R2, A1, A2, A3, A5.
    destruct (trs_ok_app2 _ _ _ _ A3) as [HT3 HTR3].
    destruct (tstep odd s0 Pre0 q3 o2' o1' o0' Post' t A1 A2 HTR3) as [_ HR4].
    pose proof (tstepN odd s0 Pre0 q3 o2' o1' o0' Post' t A1 A2 HTR3) as R4.
    pose proof (rphaseN Pre0 odd s0 q3 (o2' :: o1' :: o0' :: Post') t HR4 HT3) as R5.
    rewrite <- app_assoc in A5. simpl in A5.
    destruct (hd_tl_split Pre0 q3 (o2' :: o1' :: o0' :: Post') Q0 (Q0 :: oC :: o3 :: R3) A5) as [H1 H2].
    rewrite H1, H2 in R5.
    pose proof (estepN odd Q0 oC (o3 :: R3) t) as R6.
    rewrite ER.
    eapply rc_trans; [exact R0 |].
    eapply rc_trans; [exact R1 |].
    eapply rc_trans; [exact R2 |].
    eapply rc_trans; [exact R4 |].
    eapply rc_trans; [exact R5 |].
    exact R6.
Qed.

(* check against the literal machine: the sweep that ends at bounce 350 takes 774,046 - 773,919 steps *)
Example sweep_350 : sweep_cnt false (Q3 :: Q0 :: repeat Q2 163) = 127.
Proof. vm_compute. reflexivity. Qed.

(* and the sweep that ends at bounce 352 (from the state after the visit at bounce 351): 779,314 - 779,209 *)
Example sweep_352 : sweep_cnt false (Q0 :: Q2 :: Q0 :: Q3 :: Q0 :: repeat Q2 161) = 105.
Proof. vm_compute. reflexivity. Qed.
