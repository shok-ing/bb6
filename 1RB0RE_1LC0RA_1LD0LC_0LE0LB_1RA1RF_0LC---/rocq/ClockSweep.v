(* The clock identity: a sweep that turns inside the counter takes

     26 * (stages the signal reaches) + 4 * (change in the number of 1-bits) - 3

   steps (with k wall pairs, d stages of the counter reached: 26 k + 26 d + 4 dDelta - 3, the
   per-bounce clock of hybrid2.py).

   sweep_cnt (CountSweep.v) adds up the window rules' step counts: the start rule, a forward step
   per pair, the turn, a return step per pair, the end rule. No single window obeys a local
   identity. But pairing the forward step at pair p with the return step at pair p - 1 (they see the
   same three pairs), each pair costs 26 + 4 * (its bit change) + phi(next window) - phi(window) for
   a potential phi on (signal, two old states), and the start and turn are exact against phi:

     pair_id    kF L + kR (return label of L) = 26 + 4 * delta + phi (next) - phi (this)
     start_id   kS + kF (first window) + kE = phi (second window)
     turn_id    kT L + phi L = 4 * (bit change in the window) + 26 * (stages reached in it + 1) - 3

   each checked over all labels. phi was found by clock_potential.py (a linear system over the
   label tables: 128 equations, consistent). fr_split turns fcnt + rcnt (forward and return sums,
   separate recursions) into one forward recursion frcnt; frcnt_tele telescopes it. *)

From Stdlib Require Import List NArith ZArith Bool Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Wall Sweep CountSweep.

(* ---------- the stage model's two quantities ---------- *)

Definition bq (q : Q) : Z := match q with Q0 => 0 | Q1 => 1 | Q2 => 1 | Q3 => 2 end.

Fixpoint bsum (l : list Q) : Z := match l with [] => 0 | q :: l' => bq q + bsum l' end.

(* the number of stages the signal s reaches in l (it stops at the stage that sends SN) *)
Fixpoint vis (s : Sg) (l : list Q) : nat :=
  match s with
  | SN => O
  | _ => match l with [] => O | q :: l' => S (vis (snd (stage q s)) l') end
  end.

Lemma bsum_app : forall A B, bsum (A ++ B) = (bsum A + bsum B)%Z.
Proof. induction A as [| q A IH]; intros B; simpl; [reflexivity | rewrite IH; lia]. Qed.

Lemma sig_after_cons : forall s q l, sig_after s (q :: l) = sig_after (snd (stage q s)) l.
Proof. reflexivity. Qed.

Lemma new_states_cons : forall s q l, new_states s (q :: l) = fst (stage q s) :: new_states (snd (stage q s)) l.
Proof. reflexivity. Qed.

Lemma sig_after_app2 : forall A s B, sig_after s (A ++ B) = sig_after (sig_after s A) B.
Proof. induction A as [| q A IH]; intros s B; [reflexivity | exact (IH _ B)]. Qed.

Lemma new_states_app2 : forall A s B, new_states s (A ++ B) = new_states s A ++ new_states (sig_after s A) B.
Proof.
  induction A as [| q A IH]; intros s B; [reflexivity |].
  simpl app. rewrite !new_states_cons, IH. reflexivity.
Qed.

Lemma vis_SN : forall l, vis SN l = O.
Proof. intros [| q l]; reflexivity. Qed.

Lemma sig_SN_stays : forall l, sig_after SN l = SN.
Proof. induction l as [| q l IH]; [reflexivity | rewrite sig_after_cons, stage_SN; exact IH]. Qed.

Lemma vis_app : forall A s B, vis s (A ++ B) = (vis s A + vis (sig_after s A) B)%nat.
Proof.
  induction A as [| q A IH]; intros s B; [destruct s; reflexivity |].
  destruct s.
  1-3: simpl app; cbn [vis]; rewrite IH, sig_after_cons; reflexivity.
  rewrite sig_SN_stays, !vis_SN. reflexivity.
Qed.

(* ---------- the potential and the three finite identities ---------- *)

(* from clock_potential.py; labels that never occur get 0 *)
Definition phi (s : Sg) (o2 o1 : Q) : Z :=
  match s, o2, o1 with
  | SE, Q0, Q0 => 56
  | SE, Q0, Q1 => 56
  | SE, Q0, Q2 => 64
  | SE, Q0, Q3 => 64
  | SE, Q1, Q0 => 56
  | SE, Q1, Q1 => 56
  | SE, Q1, Q2 => 64
  | SE, Q1, Q3 => 64
  | SE, Q3, Q0 => 50
  | SE, Q3, Q1 => 50
  | SE, Q3, Q2 => 58
  | SE, Q3, Q3 => 58
  | SO0, Q0, Q0 => 76
  | SO0, Q0, Q1 => 76
  | SO0, Q0, Q2 => 62
  | SO0, Q0, Q3 => 62
  | SO0, Q1, Q2 => 70
  | SO0, Q1, Q3 => 70
  | SO0, Q2, Q0 => 76
  | SO0, Q2, Q1 => 76
  | SO0, Q2, Q2 => 62
  | SO0, Q2, Q3 => 62
  | SO0, Q3, Q2 => 70
  | SO0, Q3, Q3 => 70
  | SO1, Q2, Q0 => 72
  | SO1, Q2, Q1 => 72
  | SO1, Q2, Q2 => 58
  | SO1, Q2, Q3 => 58
  | SO1, Q3, Q2 => 66
  | SO1, Q3, Q3 => 66
  | _, _, _ => 0
  end.

(* the steps of the return step that sees the same three pairs as the forward window (s, o2, o1, o0) *)
Definition kRM (s : Sg) (o2 o1 o0 : Q) : N :=
  kR s o2 (fst (stage o1 (snd (stage o2 s)))) (fst (stage o0 (snd (stage o1 (snd (stage o2 s)))))).

Lemma pair_id : forall s o2 o1 o0, FW s o2 o1 o0 <> None -> turns s o2 o1 o0 = false ->
  Z.of_N (kF s o2 o1 o0 + kRM s o2 o1 o0)
  = (26 + 4 * (bq (fst (stage o2 s)) - bq o2) + phi (snd (stage o2 s)) o1 o0 - phi s o2 o1)%Z.
Proof. intros s o2 o1 o0; destruct s, o2, o1, o0; vm_compute; congruence. Qed.

Lemma start_id : forall odd oC,
  Z.of_N (kS odd Q0 oC + kF (sig_after (inj odd) []) Q0 Q0 oC + kE odd Q0 oC)
  = phi (sig_after (inj odd) [Q0]) Q0 oC.
Proof. intros [|] [| | |]; vm_compute; reflexivity. Qed.

Lemma turn_id : forall s o2 o1 o0, FW s o2 o1 o0 <> None -> turns s o2 o1 o0 = true ->
  (Z.of_N (kT s o2 o1 o0) + phi s o2 o1
   = 4 * (bsum (new_states s [o2; o1; o0]) - bsum [o2; o1; o0]) + 26 * (Z.of_nat (vis s [o2; o1; o0]) + 1) - 3)%Z.
Proof. intros s o2 o1 o0; destruct s, o2, o1, o0; vm_compute; congruence. Qed.

Lemma FW_SN : forall o2 o1 o0, FW SN o2 o1 o0 = None.
Proof. intros o2 o1 o0; destruct o2, o1, o0; reflexivity. Qed.

(* ---------- forward and return sums as one forward recursion ---------- *)

Fixpoint frcnt (Post : list Q) (s : Sg) (o2 o1 o0 : Q) : N :=
  if turns s o2 o1 o0 then 0 else
  match Post with
  | [] => 0
  | o3 :: Post' => kF s o2 o1 o0 + kRM s o2 o1 o0 + frcnt Post' (snd (stage o2 s)) o1 o0 o3
  end.

Lemma rkcnt_kRM : forall s0 Pre o2 o1 o0 Rest,
  rkcnt s0 Pre o2 (o1 :: o0 :: Rest) = kRM (sig_after s0 Pre) o2 o1 o0.
Proof. reflexivity. Qed.

Lemma rcnt_unit : forall s0 Pre q o2 Rest,
  rcnt s0 (Pre ++ [q]) o2 Rest = (rkcnt s0 (Pre ++ [q]) o2 Rest + rcnt s0 Pre q (o2 :: Rest))%N.
Proof. intros. unfold rcnt. rewrite rev_unit. cbn [rcnt_r]. rewrite rev_involutive. reflexivity. Qed.

Lemma rcnt_nil : forall s0 q Rest, rcnt s0 [] q Rest = 0%N.
Proof. reflexivity. Qed.

(* as the forward phase moves on by a pair, the return sum gains that pair's return step *)
Lemma fr_split : forall Post s0 Pre0 q o2 o1 o0 Pre0' q' o2' o1' o0' Post',
  fend Post (Pre0 ++ [q]) (sig_after s0 (Pre0 ++ [q])) o2 o1 o0 = (Pre0' ++ [q'], o2', o1', o0', Post') ->
  (fcnt Post (sig_after s0 (Pre0 ++ [q])) o2 o1 o0 + rcnt s0 Pre0' q' (o2' :: o1' :: o0' :: Post')
   = frcnt Post (sig_after s0 (Pre0 ++ [q])) o2 o1 o0 + rcnt s0 Pre0 q (o2 :: o1 :: o0 :: Post))%N.
Proof.
  induction Post as [| o3 Post IH]; intros s0 Pre0 q o2 o1 o0 Pre0' q' o2' o1' o0' Post' HE;
    cbn [fend fcnt frcnt] in HE |- *;
    destruct (turns (sig_after s0 (Pre0 ++ [q])) o2 o1 o0) eqn:ET.
  1-3: injection HE as H1 H2 H3 H4 H5; apply app_inj_tail in H1 as [H6 H7]; subst; reflexivity.
  rewrite <- sig_after_app in HE |- *.
  specialize (IH s0 (Pre0 ++ [q]) o2 o1 o0 o3 Pre0' q' o2' o1' o0' Post' HE).
  rewrite rcnt_unit, rkcnt_kRM in IH. lia.
Qed.

(* the telescoping: frcnt over the pairs X the forward phase passes *)
Lemma frcnt_tele : forall Post s0 Pre o2 o1 o0 Pre' o2' o1' o0' Post',
  FW (sig_after s0 Pre) o2 o1 o0 <> None ->
  fend Post Pre (sig_after s0 Pre) o2 o1 o0 = (Pre', o2', o1', o0', Post') ->
  exists X, Pre' = Pre ++ X /\ vis (sig_after s0 Pre) X = length X /\
    Z.of_N (frcnt Post (sig_after s0 Pre) o2 o1 o0)
    = (26 * Z.of_nat (length X) + 4 * (bsum (new_states (sig_after s0 Pre) X) - bsum X)
       + phi (sig_after s0 Pre') o2' o1' - phi (sig_after s0 Pre) o2 o1)%Z.
Proof.
  induction Post as [| o3 Post IH]; intros s0 Pre o2 o1 o0 Pre' o2' o1' o0' Post' HF HE;
    cbn [fend frcnt] in HE |- *;
    destruct (turns (sig_after s0 Pre) o2 o1 o0) eqn:ET.
  1-3: injection HE as H1 H2 H3 H4 H5; subst; exists [];
       rewrite app_nil_r; split; [reflexivity | split; [destruct (sig_after s0 Pre'); reflexivity |]];
       cbn; lia.
  destruct (fstep false s0 Pre o2 o1 o0 o3 Post [] HF ET) as [_ [HF' _]].
  rewrite <- sig_after_app in HE |- *.
  destruct (IH s0 (Pre ++ [o2]) o1 o0 o3 Pre' o2' o1' o0' Post' HF' HE) as [X [HX [HV HZ]]].
  exists (o2 :: X). split; [rewrite HX, <- app_assoc; reflexivity |].
  assert (Hs : sig_after s0 Pre <> SN) by (intro E0; rewrite E0, FW_SN in HF; congruence).
  rewrite sig_after_app in HV, HZ |- *.
  split.
  - cbn [length]. rewrite <- HV.
    destruct (sig_after s0 Pre); [reflexivity | reflexivity | reflexivity | congruence].
  - rewrite N2Z.inj_add, pair_id by assumption. rewrite HZ.
    rewrite new_states_cons. cbn [bsum length]. lia.
Qed.

(* ---------- the clock identity ---------- *)

Theorem clock_turn : forall odd P2,
  sig_after (inj odd) (removelast (Q0 :: Q0 :: P2)) = SN ->
  Z.of_N (sweep_cnt odd P2)
  = (26 * Z.of_nat (vis (inj odd) (Q0 :: Q0 :: P2))
     + 4 * (bsum (new_states (inj odd) (Q0 :: Q0 :: P2)) - bsum (Q0 :: Q0 :: P2)) - 3)%Z.
Proof.
  intros odd P2 HS.
  destruct P2 as [| oC [| o3 R3]]; [destruct odd; discriminate HS | destruct odd; discriminate HS |].
  unfold sweep_cnt.
  assert (HT0 : turns (sig_after (inj odd) []) Q0 Q0 oC = false) by apply first_noturn.
  assert (HF0 : FW (sig_after (inj odd) []) Q0 Q0 oC <> None) by apply fw_wall.
  destruct (fstep false (inj odd) [] Q0 Q0 oC o3 R3 [] HF0 HT0) as [_ [HF1 HTR1]].
  assert (HT1 : trs_ok (inj odd) [Q0] Q0) by (simpl; split; [exact HTR1 | exact I]).
  assert (HS1 : sig_after (sig_after (inj odd) [Q0]) (removelast (Q0 :: oC :: o3 :: R3)) = SN)
    by (destruct odd; exact HS).
  change ([] ++ [Q0]) with [Q0] in HF1.
  destruct (fend R3 [Q0] (sig_after (inj odd) [Q0]) Q0 oC o3) as [[[[Pre' o2'] o1'] o0'] Post'] eqn:EF.
  destruct (fphaseN R3 false (inj odd) [Q0] Q0 oC o3 [] Pre' o2' o1' o0' Post' HF1 HT1 HS1 EF)
    as [_ [A1 [A2 [_ [_ A5]]]]].
  destruct (frcnt_tele R3 (inj odd) [Q0] Q0 oC o3 Pre' o2' o1' o0' Post' HF1 EF) as [X [HX [HV HZ]]].
  destruct (rev Pre') as [| q3 rP0] eqn:ER.
  { exfalso. rewrite HX in ER. apply (f_equal (@length Q)) in ER. rewrite length_rev in ER. simpl in ER. discriminate. }
  apply rev_cons_split in ER.
  assert (EF' : fend R3 ([] ++ [Q0]) (sig_after (inj odd) ([] ++ [Q0])) Q0 oC o3
                = (rev rP0 ++ [q3], o2', o1', o0', Post')) by (rewrite <- ER; exact EF).
  pose proof (fr_split R3 (inj odd) [] Q0 Q0 oC o3 (rev rP0) q3 o2' o1' o0' Post' EF') as FS.
  rewrite rcnt_nil in FS. change ([] ++ [Q0]) with [Q0] in FS.
  apply (f_equal Z.of_N) in FS. rewrite !N2Z.inj_add in FS.
  pose proof (start_id odd oC) as SI. rewrite !N2Z.inj_add in SI.
  pose proof (turn_id _ _ _ _ A1 A2) as TI.
  (* the whole list: the pairs before the turn window, the window, the pairs after *)
  assert (HL : Q0 :: Q0 :: oC :: o3 :: R3 = Pre' ++ [o2'; o1'; o0'] ++ Post') by exact (eq_sym A5).
  assert (HSN : sig_after (sig_after (inj odd) Pre') [o2'; o1'; o0'] = SN) by exact (turn_stops _ _ _ _ A1 A2).
  assert (F1 : vis (inj odd) Pre' = S (length X)).
  { rewrite HX, vis_app, HV. destruct odd; reflexivity. }
  assert (F2 : (bsum (new_states (inj odd) Pre') - bsum Pre'
                = bsum (new_states (sig_after (inj odd) [Q0]) X) - bsum X)%Z).
  { assert (N0 : new_states (inj odd) [Q0] = [Q0]) by (destruct odd; reflexivity).
    rewrite HX, new_states_app2, N0, !bsum_app. cbn [bsum bq]. lia. }
  rewrite HL, !vis_app, !new_states_app2, HSN, vis_SN, new_states_SN, !bsum_app.
  rewrite !N2Z.inj_add.
  lia.
Qed.

(* the two sweeps checked against the literal machine (CountSweep.v), now from the formula *)
Example clock_350 : (26 * Z.of_nat (vis SE (Q0 :: Q0 :: Q3 :: Q0 :: repeat Q2 163))
  + 4 * (bsum (new_states SE (Q0 :: Q0 :: Q3 :: Q0 :: repeat Q2 163)) - bsum (Q0 :: Q0 :: Q3 :: Q0 :: repeat Q2 163)) - 3
  = 127)%Z.
Proof. vm_compute. reflexivity. Qed.

Example clock_352 : (26 * Z.of_nat (vis SE (Q0 :: Q0 :: Q0 :: Q2 :: Q0 :: Q3 :: Q0 :: repeat Q2 161))
  + 4 * (bsum (new_states SE (Q0 :: Q0 :: Q0 :: Q2 :: Q0 :: Q3 :: Q0 :: repeat Q2 161))
         - bsum (Q0 :: Q0 :: Q0 :: Q2 :: Q0 :: Q3 :: Q0 :: repeat Q2 161)) - 3
  = 105)%Z.
Proof. vm_compute. reflexivity. Qed.

(* ---------- with the wall written out: only the counter part C matters ---------- *)

Lemma inj_not_SN : forall odd, inj odd <> SN.
Proof. intros [|]; discriminate. Qed.

Lemma wall_pass : forall odd n,
  sig_after (inj odd) (repeat Q0 n) = inj odd /\ new_states (inj odd) (repeat Q0 n) = repeat Q0 n
  /\ vis (inj odd) (repeat Q0 n) = n.
Proof.
  intros odd n. induction n as [| n [IH1 [IH2 IH3]]]; [destruct odd; repeat split |].
  cbn [repeat]. rewrite sig_after_cons, new_states_cons.
  assert (E0 : stage Q0 (inj odd) = (Q0, inj odd)) by (destruct odd; reflexivity).
  rewrite E0. cbn [fst snd]. rewrite IH1, IH2. split; [reflexivity | split; [reflexivity |]].
  destruct odd; cbn [vis inj stage snd]; f_equal; exact IH3.
Qed.

Lemma bsum_wall : forall n, bsum (repeat Q0 n) = 0%Z.
Proof. induction n as [| n IH]; [reflexivity | cbn [repeat bsum bq]; rewrite IH; reflexivity]. Qed.

Corollary clock_wall : forall odd m C,
  sig_after (inj odd) (removelast (Q0 :: Q0 :: repeat Q0 m ++ C)) = SN ->
  Z.of_N (sweep_cnt odd (repeat Q0 m ++ C))
  = (26 * (Z.of_nat (m + 2) + Z.of_nat (vis (inj odd) C))
     + 4 * (bsum (new_states (inj odd) C) - bsum C) - 3)%Z.
Proof.
  intros odd m C HS. rewrite (clock_turn odd _ HS).
  change (Q0 :: Q0 :: repeat Q0 m ++ C) with (repeat Q0 (S (S m)) ++ C).
  destruct (wall_pass odd (S (S m))) as [W1 [W2 W3]].
  rewrite vis_app, new_states_app2, !bsum_app, W1, W2, W3, bsum_wall. lia.
Qed.
