(* Layer 2: one bounce of the machine is one stage-model update, for a sweep that turns inside
   the counter.

   The sweep is the head's trip from the leftmost cell (state E) out to where the signal stops
   and back. Its configurations are described by the stage model on the list P of pair states
   (wall pairs first, then the counter's pairs, up to the tail):
     ffc  a forward front (Wall.start_all, then Counter.fwd_all), with the pairs already passed
          in their transit encodings (TR) to the left,
     rfc  a return front (Counter.turn_all, then Counter.ret_all), whose window and right part
          are the new states, computed by the stage rule from the old ones,
   and Wall.end_all closes the sweep. The main theorem, sweep_turn, says: from the start of a
   sweep with pair states P (two wall pairs at least) and any tape t beyond them, if the stage
   model's signal stops before the last pair of P, the machine reaches the start of the next
   sweep, with the wall one b longer and the pair states updated by the stage rule. *)

From Stdlib Require Import List NArith Bool.
Import ListNotations.
From BB6 Require Import TM Reach Counter Wall.

(* ---------- the stage model on a list of pairs ---------- *)

Fixpoint upd (s : Sg) (P : list Q) : list Q * Sg :=
  match P with
  | [] => ([], s)
  | q :: P' => let r := upd (snd (stage q s)) P' in (fst (stage q s) :: fst r, snd r)
  end.
(* (the let shares the recursive call: without it, computing upd on a long list takes 2^n steps) *)

Definition sig_after (s : Sg) (P : list Q) : Sg := snd (upd s P).
Definition new_states (s : Sg) (P : list Q) : list Q := fst (upd s P).

Lemma sig_after_app : forall P s x, sig_after s (P ++ [x]) = snd (stage x (sig_after s P)).
Proof. induction P as [| q P IH]; intros s x; [reflexivity | exact (IH _ x)]. Qed.

Lemma stage_SN : forall q, stage q SN = (q, SN).
Proof. destruct q; reflexivity. Qed.

Lemma new_states_SN : forall P, new_states SN P = P.
Proof.
  induction P as [| q P IH]; [reflexivity |].
  unfold new_states in *. simpl. f_equal. exact IH.
Qed.

(* ---------- tapes ---------- *)

Definition pairs (P : list Q) : list bool := concat (map rest P).

Lemma pairs_cons : forall q P, pairs (q :: P) = rest q ++ pairs P.
Proof. reflexivity. Qed.

(* the cells a pair is left in by the forward sweep (its transit encoding) *)
Definition trc (s : Sg) (q nx : Q) : list bool := match TR s q nx with Some t => t | None => [] end.

(* transit cells of the pairs P, left to right, for signal s entering P and next pair nx *)
Fixpoint trs (s : Sg) (P : list Q) (nx : Q) : list bool :=
  match P with
  | [] => []
  | q :: P' => trc s q (List.hd nx P') ++ trs (snd (stage q s)) P' nx
  end.

Fixpoint trs_ok (s : Sg) (P : list Q) (nx : Q) : Prop :=
  match P with
  | [] => True
  | q :: P' => TR s q (List.hd nx P') <> None /\ trs_ok (snd (stage q s)) P' nx
  end.

Lemma hd_app1 : forall (P : list Q) x y, List.hd y (P ++ [x]) = List.hd x P.
Proof. destruct P; reflexivity. Qed.

Lemma trs_app : forall P s x y, trs s (P ++ [x]) y = trs s P x ++ trc (sig_after s P) x y.
Proof.
  induction P as [| q P IH]; intros s x y; simpl.
  - rewrite app_nil_r. reflexivity.
  - rewrite hd_app1, IH, app_assoc. reflexivity.
Qed.

Lemma trs_ok_app1 : forall P s x y,
  trs_ok s P x -> TR (sig_after s P) x y <> None -> trs_ok s (P ++ [x]) y.
Proof.
  induction P as [| q P IH]; intros s x y H1 H2; simpl in *.
  - split; [exact H2 | exact I].
  - destruct H1 as [H1a H1b]. rewrite hd_app1. split; [exact H1a | exact (IH _ _ _ H1b H2)].
Qed.

Lemma trs_ok_app2 : forall P s x y,
  trs_ok s (P ++ [x]) y -> trs_ok s P x /\ TR (sig_after s P) x y <> None.
Proof.
  induction P as [| q P IH]; intros s x y H; simpl in *.
  - destruct H as [H _]. split; [exact I | exact H].
  - destruct H as [Ha Hb]. rewrite hd_app1 in Ha. destruct (IH _ _ _ Hb) as [H1 H2].
    split; [split; [exact Ha | exact H1] | exact H2].
Qed.

(* ---------- finite facts about the tables, checked by computation ---------- *)

Lemma noturn_pass : forall s o2 o1 o0,
  FW s o2 o1 o0 <> None -> turns s o2 o1 o0 = false -> snd (stage o1 (snd (stage o2 s))) <> SN.
Proof. intros s o2 o1 o0; destruct s, o2, o1, o0; vm_compute; congruence. Qed.

Lemma turn_stops : forall s o2 o1 o0,
  FW s o2 o1 o0 <> None -> turns s o2 o1 o0 = true ->
  snd (stage o0 (snd (stage o1 (snd (stage o2 s))))) = SN.
Proof. intros s o2 o1 o0; destruct s, o2, o1, o0; vm_compute; congruence. Qed.

Lemma first_noturn : forall odd x, turns (inj odd) Q0 Q0 x = false.
Proof. destruct odd, x; reflexivity. Qed.

Lemma fw_wall : forall odd oB oC, FW (inj odd) Q0 oB oC <> None.
Proof. destruct odd, oB, oC; vm_compute; congruence. Qed.

Lemma sg_eqb_refl : forall x, sg_eqb x x = true.
Proof. destruct x; reflexivity. Qed.

(* ---------- the configurations of a sweep ---------- *)

Definition start (odd : bool) (P : list Q) (t : list bool) : Conf :=
  mk E [] false (extra odd ++ pairs P ++ t).

Definition newwall (odd : bool) (P : list Q) : list Q := if odd then Q0 :: P else P.

(* forward front: the pairs Pre are behind (transit), the window is o2 o1 o0, Post is ahead *)
Definition ffc (odd : bool) (s0 : Sg) (Pre : list Q) (o2 o1 o0 : Q) (Post : list Q) (t : list bool) : Conf :=
  match FW (sig_after s0 Pre) o2 o1 o0 with
  | Some (st, w) => at_ st w 12 (rev (trs s0 Pre o2) ++ region odd) (pairs Post ++ t)
  | None => blank
  end.

(* return front: the pairs Pre are still in transit, the window is pair q1 (transit) and the
   first two new states of Rest; the rest of Rest is to the right in its new states *)
Definition rfc (odd : bool) (s0 : Sg) (Pre : list Q) (q1 : Q) (Rest : list Q) (t : list bool) : Conf :=
  match new_states (snd (stage q1 (sig_after s0 Pre))) Rest with
  | m0 :: m1 :: NP =>
      match RW (sig_after s0 Pre) q1 m0 m1 with
      | Some (st, w) => at_ st w 5 (rev (trs s0 Pre q1) ++ region odd) (pairs NP ++ t)
      | None => blank
      end
  | _ => blank
  end.

Definition rw_ok (s0 : Sg) (Pre : list Q) (q1 : Q) (Rest : list Q) : Prop :=
  match new_states (snd (stage q1 (sig_after s0 Pre))) Rest with
  | m0 :: m1 :: _ => RW (sig_after s0 Pre) q1 m0 m1 <> None
  | _ => False
  end.

(* ---------- one step each ---------- *)

Lemma fstep : forall odd s0 Pre o2 o1 o0 o3 Post t,
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  turns (sig_after s0 Pre) o2 o1 o0 = false ->
  reaches (ffc odd s0 Pre o2 o1 o0 (o3 :: Post) t) (ffc odd s0 (Pre ++ [o2]) o1 o0 o3 Post t)
  /\ FW (sig_after s0 (Pre ++ [o2])) o1 o0 o3 <> None
  /\ TR (sig_after s0 Pre) o2 o1 <> None.
Proof.
  intros odd s0 Pre o2 o1 o0 o3 Post t HF HT.
  pose proof (fwd_all (sig_after s0 Pre) o2 o1 o0 o3 (rev (trs s0 Pre o2) ++ region odd) (pairs Post ++ t)) as F.
  unfold fwd_spec in F. unfold ffc. rewrite sig_after_app, trs_app.
  destruct (FW (sig_after s0 Pre) o2 o1 o0) as [[st w] |] eqn:E1; [| congruence].
  rewrite HT in F.
  destruct (FW (snd (stage o2 (sig_after s0 Pre))) o1 o0 o3) as [[st' w'] |] eqn:E2; [| contradiction].
  destruct (TR (sig_after s0 Pre) o2 o1) as [tr |] eqn:E3; [| contradiction].
  split; [| split; congruence].
  apply run_reaches with (n := kF (sig_after s0 Pre) o2 o1 o0).
  unfold trc. rewrite E3.
  replace (rev (trs s0 Pre o2 ++ tr) ++ region odd) with (rev tr ++ (rev (trs s0 Pre o2) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (o3 :: Post) ++ t) with (rest o3 ++ (pairs Post ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

Lemma tstep : forall odd s0 Pre q3 o2 o1 o0 Post t,
  FW (sig_after s0 (Pre ++ [q3])) o2 o1 o0 <> None ->
  turns (sig_after s0 (Pre ++ [q3])) o2 o1 o0 = true ->
  TR (sig_after s0 Pre) q3 o2 <> None ->
  reaches (ffc odd s0 (Pre ++ [q3]) o2 o1 o0 Post t) (rfc odd s0 Pre q3 (o2 :: o1 :: o0 :: Post) t)
  /\ rw_ok s0 Pre q3 (o2 :: o1 :: o0 :: Post).
Proof.
  intros odd s0 Pre q3 o2 o1 o0 Post t HF HT HTR.
  rewrite sig_after_app in HF, HT.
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
  unfold ffc, rfc, rw_ok. rewrite sig_after_app, trs_app. fold s3. fold s2. rewrite Hns.
  destruct (FW s2 o2 o1 o0) as [[st w] |] eqn:E1; [| congruence].
  rewrite HT, sg_eqb_refl in F.
  destruct (TR s3 q3 o2) as [t3 |] eqn:E3; [| congruence].
  destruct (RW s3 q3 (fst (stage o2 s2)) (fst (stage o1 (snd (stage o2 s2))))) as [[st' w'] |] eqn:E4;
    [| contradiction].
  split; [| congruence].
  apply run_reaches with (n := kT s2 o2 o1 o0).
  unfold trc. rewrite E3.
  replace (rev (trs s0 Pre q3 ++ t3) ++ region odd) with (rev t3 ++ (rev (trs s0 Pre q3) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (fst (stage o0 (snd (stage o1 (snd (stage o2 s2))))) :: Post) ++ t)
    with (rest (fst (stage o0 (snd (stage o1 (snd (stage o2 s2)))))) ++ (pairs Post ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

Lemma rstep : forall odd s0 Pre q2 q1 Rest t,
  rw_ok s0 (Pre ++ [q2]) q1 Rest ->
  TR (sig_after s0 Pre) q2 q1 <> None ->
  reaches (rfc odd s0 (Pre ++ [q2]) q1 Rest t) (rfc odd s0 Pre q2 (q1 :: Rest) t)
  /\ rw_ok s0 Pre q2 (q1 :: Rest).
Proof.
  intros odd s0 Pre q2 q1 Rest t HR HTR.
  unfold rw_ok, rfc in *. rewrite sig_after_app, trs_app in *.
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
  split; [| congruence].
  apply run_reaches with (n := kR s1 q1 m0 m1).
  unfold trc. rewrite E3.
  replace (rev (trs s0 Pre q2 ++ t2) ++ region odd) with (rev t2 ++ (rev (trs s0 Pre q2) ++ region odd))
    by (rewrite rev_app_distr, app_assoc; reflexivity).
  replace (pairs (m1 :: NP) ++ t) with (rest m1 ++ (pairs NP ++ t))
    by (rewrite pairs_cons, app_assoc; reflexivity).
  exact F.
Qed.

(* ---------- the two phases ---------- *)

Lemma fphase : forall Post odd s0 Pre o2 o1 o0 t,
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  trs_ok s0 Pre o2 ->
  sig_after (sig_after s0 Pre) (removelast (o2 :: o1 :: o0 :: Post)) = SN ->
  exists Pre' o2' o1' o0' Post',
    reaches (ffc odd s0 Pre o2 o1 o0 Post t) (ffc odd s0 Pre' o2' o1' o0' Post' t)
    /\ FW (sig_after s0 Pre') o2' o1' o0' <> None
    /\ turns (sig_after s0 Pre') o2' o1' o0' = true
    /\ trs_ok s0 Pre' o2'
    /\ (exists X, Pre' = Pre ++ X)
    /\ Pre' ++ o2' :: o1' :: o0' :: Post' = Pre ++ o2 :: o1 :: o0 :: Post.
Proof.
  induction Post as [| o3 Post IH]; intros odd s0 Pre o2 o1 o0 t HF HT HS.
  - destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET.
    + exists Pre, o2, o1, o0, []. repeat split; try assumption.
      * apply reaches_refl.
      * exists []. rewrite app_nil_r. reflexivity.
    + exfalso. apply (noturn_pass _ _ _ _ HF ET). exact HS.
  - destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET.
    + exists Pre, o2, o1, o0, (o3 :: Post). repeat split; try assumption.
      * apply reaches_refl.
      * exists []. rewrite app_nil_r. reflexivity.
    + destruct (fstep odd s0 Pre o2 o1 o0 o3 Post t HF ET) as [R1 [HF' HTR]].
      assert (HT' : trs_ok s0 (Pre ++ [o2]) o1) by (apply trs_ok_app1; assumption).
      assert (HS' : sig_after (sig_after s0 (Pre ++ [o2])) (removelast (o1 :: o0 :: o3 :: Post)) = SN)
        by (rewrite sig_after_app; exact HS).
      destruct (IH odd s0 (Pre ++ [o2]) o1 o0 o3 t HF' HT' HS')
        as [Pre' [o2' [o1' [o0' [Post' [R2 [A1 [A2 [A3 [[X HX] A5]]]]]]]]]].
      exists Pre', o2', o1', o0', Post'. repeat split; try assumption.
      * exact (reaches_trans _ _ _ R1 R2).
      * exists (o2 :: X). rewrite HX, <- app_assoc. reflexivity.
      * rewrite A5, <- app_assoc. reflexivity.
Qed.

Lemma tl_app2 : forall (P : list Q) a b R, tl ((P ++ [a]) ++ [b]) ++ R = tl (P ++ [a]) ++ b :: R.
Proof. destruct P; intros; simpl; [reflexivity | rewrite <- app_assoc; reflexivity]. Qed.

Lemma rphase : forall Pre odd s0 q1 Rest t,
  rw_ok s0 Pre q1 Rest -> trs_ok s0 Pre q1 ->
  reaches (rfc odd s0 Pre q1 Rest t) (rfc odd s0 [] (List.hd q1 Pre) (tl (Pre ++ [q1]) ++ Rest) t)
  /\ rw_ok s0 [] (List.hd q1 Pre) (tl (Pre ++ [q1]) ++ Rest).
Proof.
  induction Pre as [| q2 Pre IH] using rev_ind; intros odd s0 q1 Rest t HR HT.
  - simpl. split; [apply reaches_refl | exact HR].
  - destruct (trs_ok_app2 _ _ _ _ HT) as [HT' HTR].
    destruct (rstep odd s0 Pre q2 q1 Rest t HR HTR) as [R1 HR'].
    destruct (IH odd s0 q2 (q1 :: Rest) t HR' HT') as [R2 HR2].
    rewrite hd_app1, tl_app2.
    split; [exact (reaches_trans _ _ _ R1 R2) | exact HR2].
Qed.

(* ---------- the two ends ---------- *)

Lemma sstep : forall odd oC R2 t,
  reaches (start odd (Q0 :: Q0 :: oC :: R2) t) (ffc odd (inj odd) [] Q0 Q0 oC R2 t).
Proof.
  intros odd oC R2 t.
  pose proof (start_all odd Q0 oC (pairs R2 ++ t)) as S. unfold start_spec in S.
  unfold ffc, start. unfold sig_after at 1. simpl upd. simpl snd.
  destruct (FW (inj odd) Q0 Q0 oC) as [[st w] |] eqn:E; [| exfalso; exact (fw_wall odd Q0 oC E)].
  apply run_reaches with (n := kS odd Q0 oC).
  replace (extra odd ++ pairs (Q0 :: Q0 :: oC :: R2) ++ t)
    with (extra odd ++ rest Q0 ++ rest Q0 ++ rest oC ++ pairs R2 ++ t)
    by (rewrite !pairs_cons, <- !app_assoc; reflexivity).
  exact S.
Qed.

Lemma estep : forall odd oB oC R2 t,
  reaches (rfc odd (inj odd) [] Q0 (oB :: oC :: R2) t)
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
  apply run_reaches with (n := kE odd oB oC).
  change (rev (trs (inj odd) [] Q0) ++ region odd) with (region odd).
  rewrite F. unfold start. f_equal. f_equal.
  change (new_states (inj odd) (Q0 :: oB :: oC :: R2))
    with (fst (stage Q0 (inj odd)) :: nB :: nC :: NP).
  destruct odd; simpl newwall; simpl negb; simpl extra;
    rewrite ?pairs_cons; simpl (fst (stage Q0 _)); simpl rest; simpl b;
    repeat rewrite <- app_assoc; reflexivity.
Qed.

(* ---------- one bounce ---------- *)

Lemma hd_tl_split : forall (Pre : list Q) q L x M,
  Pre ++ q :: L = x :: M -> List.hd q Pre = x /\ tl (Pre ++ [q]) ++ L = M.
Proof.
  intros [| y Pre] q L x M H; simpl in *.
  - inversion H; subst. split; reflexivity.
  - inversion H; subst. split; [reflexivity | rewrite <- app_assoc; reflexivity].
Qed.

Theorem sweep_turn : forall odd P2 t,
  sig_after (inj odd) (removelast (Q0 :: Q0 :: P2)) = SN ->
  reaches (start odd (Q0 :: Q0 :: P2) t)
          (start (negb odd) (newwall odd (new_states (inj odd) (Q0 :: Q0 :: P2))) t).
Proof.
  intros odd P2 t HS.
  set (s0 := inj odd).
  destruct P2 as [| oC [| o3 R3]].
  - exfalso. destruct odd; discriminate HS.
  - exfalso. destruct odd; discriminate HS.
  - pose proof (sstep odd oC (o3 :: R3) t) as R0.
    assert (HT0 : turns (sig_after s0 []) Q0 Q0 oC = false) by apply first_noturn.
    assert (HF0 : FW (sig_after s0 []) Q0 Q0 oC <> None) by apply fw_wall.
    destruct (fstep odd s0 [] Q0 Q0 oC o3 R3 t HF0 HT0) as [R1 [HF1 HTR1]].
    assert (HT1 : trs_ok s0 [Q0] Q0) by (simpl; split; [exact HTR1 | exact I]).
    assert (HS1 : sig_after (sig_after s0 [Q0]) (removelast (Q0 :: oC :: o3 :: R3)) = SN)
      by (destruct odd; exact HS).
    destruct (fphase R3 odd s0 [Q0] Q0 oC o3 t HF1 HT1 HS1)
      as [Pre' [o2' [o1' [o0' [Post' [R2 [A1 [A2 [A3 [[X HX] A5]]]]]]]]]].
    assert (Hne : Pre' <> []) by (rewrite HX; simpl; discriminate).
    destruct (exists_last Hne) as [Pre0 [q3 HP]].
    rewrite HP in R2, A1, A2, A3, A5.
    destruct (trs_ok_app2 _ _ _ _ A3) as [HT3 HTR3].
    destruct (tstep odd s0 Pre0 q3 o2' o1' o0' Post' t A1 A2 HTR3) as [R4 HR4].
    destruct (rphase Pre0 odd s0 q3 (o2' :: o1' :: o0' :: Post') t HR4 HT3) as [R5 _].
    rewrite <- app_assoc in A5. simpl in A5.
    destruct (hd_tl_split Pre0 q3 (o2' :: o1' :: o0' :: Post') Q0 (Q0 :: oC :: o3 :: R3) A5) as [H1 H2].
    rewrite H1, H2 in R5.
    pose proof (estep odd Q0 oC (o3 :: R3) t) as R6.
    eapply reaches_trans; [exact R0 |].
    eapply reaches_trans; [exact R1 |].
    eapply reaches_trans; [exact R2 |].
    eapply reaches_trans; [exact R4 |].
    eapply reaches_trans; [exact R5 |].
    exact R6.
Qed.
