(* The engine's run (Fallback.prun) with exact step counts.

   In a stream period (4^B bounces) the GPU runs the low stages Low = Base ++ Mid and the CPU the
   upper pairs Up, the cut and the literal cells. Each bounce b costs

     26 k_b + 26 (stages of Low its signal reaches) + 4 (Low's change in 1-bits) - 3 + u_b

   (the clock identity and HybridCount.int_count), where u_b depends only on what the CPU sees: the
   signal Low sends up (u_b = 0 if there is none), Up, and the literal run. So a period costs

     26 * wsum + 26 * V + 4 * (bit change of Mid) - 3 * 4^B + (the CPU's sum of u_b)

   with wsum the wall pairs summed over the period's bounces (it depends only on the bounce numbers)
   and V the number of stage visits in Low, which is the total length of the words entering the
   low stages (vcount; bvis_vcount). The base stages return to their state every period, so only
   Mid's bits change. A period whose stream gets stuck or reaches the halt is redone bounce by
   bounce with the counted checker hrun2N (for the halt, so that the last bounce is counted up to
   the halting step).

   prunN_halt: if prunN reports a halt after n steps, the machine halts after exactly n steps. *)

From Stdlib Require Import List NArith ZArith Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Wall Sweep VisitSweep Hybrid Period PeriodLink Stream Fallback
  CountSweep ClockSweep HybridCount.

(* ---------- what the low stages contribute ---------- *)

(* the wall pairs, summed over n bounces *)
Fixpoint wsum (n : nat) (odd : bool) (k : nat) : nat :=
  match n with O => O | S n' => (k + wsum n' (negb odd) (kwall odd k))%nat end.

(* the same sum in binary, from the wall size at the start (wsumZ_ok) *)
Fixpoint wsumZ (n : nat) (odd : bool) (kz : Z) : Z :=
  match n with O => 0%Z | S n' => (kz + wsumZ n' (negb odd) (if odd then kz + 1 else kz))%Z end.

Lemma wsumZ_ok : forall n odd k, Z.of_nat (wsum n odd k) = wsumZ n odd (Z.of_nat k).
Proof.
  induction n as [| n IH]; intros odd k; [reflexivity |].
  cbn [wsum wsumZ]. rewrite Nat2Z.inj_add, IH. f_equal. f_equal. destruct odd; simpl; lia.
Qed.

(* stage visits in P over the bounces with inputs u, bounce by bounce *)
Fixpoint bvis (P : list Q) (u : list Sg) : nat :=
  match u with [] => O | s :: u' => (vis s P + bvis (new_states s P) u')%nat end.

(* the same, word by word: each stage is visited once per signal of the word that enters it *)
Fixpoint vcount (P : list Q) (u : list Sg) : nat :=
  match P with [] => O | q :: P' => (length u + vcount P' (snd (feed1 q u)))%nat end.

Lemma bvis_nil : forall u, bvis [] u = O.
Proof.
  induction u as [| s u IH]; [reflexivity |]. cbn [bvis].
  change (new_states s []) with (@nil Q). rewrite IH. destruct s; reflexivity.
Qed.

Lemma bvis_cascade : forall u q P, noSN u -> bvis (q :: P) u = (length u + bvis P (snd (feed1 q u)))%nat.
Proof.
  induction u as [| s u IH]; intros q P Hn; [reflexivity |].
  inversion Hn as [| s' u' Hs Hu]; subst.
  cbn [bvis feed1 length]. rewrite new_states_cons.
  assert (Hv : vis s (q :: P) = S (vis (snd (stage q s)) P)) by (destruct s; [reflexivity | reflexivity | reflexivity | contradiction]).
  rewrite Hv, IH by exact Hu.
  destruct (snd (stage q s)) eqn:Eo; cbn [bvis snd]; [lia | lia | lia |].
  rewrite vis_SN, new_states_SN. lia.
Qed.

Theorem bvis_vcount : forall P u, noSN u -> bvis P u = vcount P u.
Proof.
  induction P as [| q P IH]; intros u Hn; [apply bvis_nil |].
  rewrite bvis_cascade by exact Hn. cbn [vcount]. rewrite (IH _ (feed1_noSN u q)). reflexivity.
Qed.

Lemma vcount_app : forall P1 P2 u, vcount (P1 ++ P2) u = (vcount P1 u + vcount P2 (snd (feedL P1 u)))%nat.
Proof. induction P1 as [| q P1 IH]; intros P2 u; [reflexivity |]. simpl. rewrite IH. lia. Qed.

Lemma vis_full : forall l s, sig_after s l <> SN -> vis s l = length l.
Proof.
  induction l as [| q l IH]; intros s H; [destruct s; reflexivity |].
  destruct s; try (cbn [vis length]; f_equal; apply IH; exact H).
  exfalso. apply H. apply sig_SN_stays.
Qed.

(* ---------- the clock of a sweep the stage model handles, as a number ---------- *)

Lemma abs_cnt_Z : forall odd k C, (2 <= k)%nat -> C <> [] -> sig_after (inj odd) (removelast C) = SN ->
  Z.of_N (abs_cnt odd k C)
  = (26 * (Z.of_nat k + Z.of_nat (vis (inj odd) C)) + 4 * (bsum (new_states (inj odd) C) - bsum C) - 3)%Z.
Proof.
  intros odd k C Hk HC HS.
  destruct k as [| [| k']]; [lia | lia |].
  assert (HS' : sig_after (inj odd) (removelast (Q0 :: Q0 :: repeat Q0 k' ++ C)) = SN).
  { change (Q0 :: Q0 :: repeat Q0 k' ++ C) with (repeat Q0 (S (S k')) ++ C).
    rewrite removelast_app by exact HC. rewrite sig_after_wall. exact HS. }
  pose proof (clock_wall odd k' C HS') as CW.
  pose proof (N2Z.is_nonneg (sweep_cnt odd (repeat Q0 k' ++ C))) as P0. rewrite CW in P0.
  unfold abs_cnt. rewrite Z2N.id; [reflexivity | lia].
Qed.

(* ---------- the CPU's step for one signal, counted ---------- *)

Inductive uresN := UNextN (d : Z) (Up : list Q) (L : list bool) | UHaltN | UStuckN (code : nat).

(* the CPU's part of a sweep through the cut (int_count, minus what the low stages contribute) *)
Definition ucut (s : Sg) (Upre : list Q) (q3 q2 q1 m0 m1 : Q) (n : N) : Z :=
  (26 * (Z.of_nat (length Upre) - 1) + 4 * (bsum (new_states s Upre) - bsum Upre)
   + top (sig_after s (removelast Upre)) (last Upre Q0) q3 q2 q1 m0 m1 + Z.of_N n + 3)%Z.

Fixpoint uinteractN (cm lf : nat) (s : Sg) (Up : list Q) (L : list bool) : uresN :=
  match cm with
  | O => UStuckN 3
  | S cm' =>
    if Nat.ltb (length Up) 4 then UStuckN 4 else
    if sg_eqb (sig_after s Up) SN
    then uinteractN cm' lf s (removelast Up) (rest (last Up Q0) ++ L)
    else
    match split3 Up, L with
    | Some (Upre, q3, q2, q1), x :: r =>
        match FW (snd (stage q3 (sig_after s Upre))) q2 q1 Q0, TR (sig_after s Upre) q3 q2 with
        | Some (qa, wa), Some t3 =>
            match lrunN lf qa (rev (firstn 12 wa)) x r with
            | LHaltN _ => UHaltN
            | LOutN => UStuckN 5
            | LExitN n qx Ex =>
                match find_m (sig_after s Upre) q3 qx t3 (firstn 12 Ex) with
                | Some (m0, m1) =>
                    UNextN (ucut s Upre q3 q2 q1 m0 m1 n) (new_states s (Upre ++ [q3]) ++ [m0; m1]) (skipn 12 Ex)
                | None => uinteractN cm' lf s (removelast Up) (rest (last Up Q0) ++ L)
                end
            end
        | _, _ => UStuckN 6
        end
    | _, _ => UStuckN 7
    end
  end.

(* the CPU's part of a sweep that stops below the cut *)
Definition uabs (s : Sg) (Up : list Q) : Z := (26 * Z.of_nat (vis s Up) + 4 * (bsum (new_states s Up) - bsum Up))%Z.

Definition ustepN (cm lf : nat) (s : Sg) (Up : list Q) (L : list bool) : uresN :=
  match Up with
  | [] => UStuckN 2
  | _ :: _ =>
      match s with
      | SN => UNextN 0 Up L
      | _ => if sg_eqb (sig_after s (removelast Up)) SN
             then UNextN (uabs s Up) (new_states s Up) L
             else uinteractN cm lf s Up L
      end
  end.

(* the bounce's steps apart from the CPU's part *)
Definition lowcnt (odd : bool) (k : nat) (Low : list Q) : Z :=
  (26 * Z.of_nat k + 26 * Z.of_nat (vis (inj odd) Low) + 4 * (bsum (new_states (inj odd) Low) - bsum Low) - 3)%Z.

Lemma uinteractN_sound : forall cm lf odd k Low Up L d Up' L', (2 <= k)%nat ->
  uinteractN cm lf (sig_after (inj odd) Low) Up L = UNextN d Up' L' ->
  exists n, Z.of_N n = (lowcnt odd k Low + d)%Z
    /\ rc n (hconf odd k (Low ++ Up) L) (hconf (negb odd) (kwall odd k) (new_states (inj odd) Low ++ Up') L')
    /\ Up' <> [].
Proof.
  induction cm as [| cm IH]; intros lf odd k Low Up L d Up' L' Hk H; cbn [uinteractN] in H; [discriminate |].
  destruct (Nat.ltb (length Up) 4) eqn:Elen; [discriminate |].
  apply Nat.ltb_ge in Elen.
  assert (HU : Up <> []) by (intro Z; subst; simpl in Elen; lia).
  destruct (sg_eqb (sig_after (sig_after (inj odd) Low) Up) SN) eqn:ES.
  - rewrite (cut_move_up odd k Low Up L HU). exact (IH lf odd k Low (removelast Up) (rest (last Up Q0) ++ L) d Up' L' Hk H).
  - destruct (split3 Up) as [[[[Upre q3] q2] q1] |] eqn:E3; [| discriminate].
    destruct L as [| x r]; [discriminate |].
    destruct (FW (snd (stage q3 (sig_after (sig_after (inj odd) Low) Upre))) q2 q1 Q0) as [[qa wa] |] eqn:EFa;
      [| discriminate].
    destruct (TR (sig_after (sig_after (inj odd) Low) Upre) q3 q2) as [t3 |] eqn:ETa; [| discriminate].
    apply split3_ok in E3. subst Up.
    apply sg_eqb_false in ES.
    assert (HUp : Upre <> []) by (intros ->; simpl in Elen; lia).
    assert (HsL : sig_after (inj odd) Low <> SN) by (intro Z; apply ES; rewrite Z; apply sig_SN_stays).
    rewrite <- sig_after_cat in EFa, ETa.
    assert (HS : sig_after (inj odd) ((Low ++ Upre) ++ [q3; q2; q1]) <> SN)
      by (rewrite <- app_assoc, sig_after_cat; exact ES).
    replace (Low ++ Upre ++ [q3; q2; q1]) with ((Low ++ Upre) ++ [q3; q2; q1]) by (symmetry; apply app_assoc).
    destruct k as [| [| k']]; [lia | lia |].
    destruct (repeat Q0 k' ++ (Low ++ Upre) ++ [q3; q2; q1]) as [| y R2] eqn:EY.
    { exfalso. apply app_eq_nil in EY as [_ EY]. apply app_eq_nil in EY as [_ EY]. discriminate. }
    destruct (lrunN lf qa (rev (firstn 12 wa)) x r) as [n0 | | n qx Ex] eqn:ELr; try discriminate.
    destruct (find_m (sig_after (sig_after (inj odd) Low) Upre) q3 qx t3 (firstn 12 Ex)) as [[m0 m1] |] eqn:EM.
    + injection H as <- <- <-.
      rewrite <- sig_after_cat in EM.
      pose proof (arrive_nextN lf odd k' (Low ++ Upre) q3 q2 q1 x r qa wa t3 qx Ex m0 m1 y R2 n HS EFa ETa EY ELr EM) as R.
      destruct (to_arrivalN odd k' (Low ++ Upre) q3 q2 q1 x r qa wa t3 y R2 HS EFa ETa EY) as [_ [_ HE]].
      assert (HCp : Low ++ Upre <> []) by (intro Z; apply app_eq_nil in Z as [_ Z]; contradiction).
      pose proof (int_count odd k' (Low ++ Upre) q3 q2 q1 y R2 m0 m1 HCp EY HE) as IC.
      replace (new_states (inj odd) ((Low ++ Upre) ++ [q3]) ++ [m0; m1])
        with (new_states (inj odd) Low ++ (new_states (sig_after (inj odd) Low) (Upre ++ [q3]) ++ [m0; m1])) in R
        by (rewrite <- (app_assoc Low Upre [q3]), (new_states_cat Low (Upre ++ [q3]) (inj odd)), <- app_assoc; reflexivity).
      eexists. split; [| split; [exact R |]].
      * rewrite !N2Z.inj_add in IC. rewrite !N2Z.inj_add.
        rewrite length_app, new_states_cat, !bsum_app, removelast_app, last_app_ne in IC by exact HUp.
        rewrite !sig_after_cat in IC. rewrite !sig_after_cat.
        unfold lowcnt, ucut. rewrite (vis_full Low (inj odd) HsL). lia.
      * intro Z. apply app_eq_nil in Z as [_ Z]. discriminate Z.
    + rewrite <- app_assoc.
      rewrite (cut_move_up odd (S (S k')) Low (Upre ++ [q3; q2; q1]) (x :: r))
        by (intro Z; apply app_eq_nil in Z as [_ Z]; discriminate).
      exact (IH lf odd (S (S k')) Low (removelast (Upre ++ [q3; q2; q1])) (rest (last (Upre ++ [q3; q2; q1]) Q0) ++ x :: r)
                d Up' L' Hk H).
Qed.

Theorem ustepN_sound : forall cm lf odd k Low Up L d Up' L', (2 <= k)%nat ->
  ustepN cm lf (sig_after (inj odd) Low) Up L = UNextN d Up' L' ->
  exists n, Z.of_N n = (lowcnt odd k Low + d)%Z
    /\ rc n (hconf odd k (Low ++ Up) L) (hconf (negb odd) (kwall odd k) (new_states (inj odd) Low ++ Up') L')
    /\ Up' <> [].
Proof.
  intros cm lf odd k Low Up L d Up' L' Hk H.
  destruct Up as [| u0 Up0] eqn:EU; [discriminate |].
  rewrite <- EU in *.
  assert (HU : Up <> []) by (rewrite EU; discriminate).
  assert (HC : Low ++ Up <> []) by (intro Z; apply app_eq_nil in Z as [_ Z]; contradiction).
  unfold ustepN in H. rewrite EU in H. rewrite <- EU in H.
  destruct (sig_after (inj odd) Low) eqn:Es.
  4: { (* the signal stopped inside Low *)
    injection H as <- <- <-.
    assert (HS : sig_after (inj odd) (removelast (Low ++ Up)) = SN)
      by (rewrite removelast_app, sig_after_cat, Es by exact HU; apply sig_after_SN).
    exists (abs_cnt odd k (Low ++ Up)). split; [| split; [| exact HU]].
    - rewrite (abs_cnt_Z odd k (Low ++ Up) Hk HC HS), vis_app, new_states_cat, !bsum_app, Es, vis_SN, new_states_SN.
      unfold lowcnt. lia.
    - pose proof (abstract_soundN odd k (Low ++ Up) L Hk HC HS) as R.
      rewrite new_states_cat, Es, new_states_SN in R. exact R. }
  all: destruct (sg_eqb (sig_after _ (removelast Up)) SN) eqn:EA;
       [ injection H as <- <- <-; apply sg_eqb_true in EA;
         assert (HS : sig_after (inj odd) (removelast (Low ++ Up)) = SN)
           by (rewrite removelast_app, sig_after_cat, Es by exact HU; exact EA);
         exists (abs_cnt odd k (Low ++ Up)); split; [| split];
         [ rewrite (abs_cnt_Z odd k (Low ++ Up) Hk HC HS), vis_app, new_states_cat, !bsum_app, Es;
           unfold lowcnt, uabs; lia
         | pose proof (abstract_soundN odd k (Low ++ Up) L Hk HC HS) as R;
           rewrite new_states_cat, Es in R; exact R
         | intro Z; apply (f_equal (@length Q)) in Z; rewrite new_states_length in Z; rewrite EU in Z; discriminate ]
       | rewrite <- Es in H; exact (uinteractN_sound cm lf odd k Low Up L d Up' L' Hk H) ].
Qed.

(* ---------- the CPU's run over what the low stages send up, counted ---------- *)

Fixpoint sfoldN (cm lf tgt : nat) (w : list Sg) (Up : list Q) (L : list bool) (acc : Z) : uresN :=
  match w with
  | [] => UNextN acc Up L
  | s :: w2 =>
      match ustepN cm lf s Up L with
      | UNextN d Up2 L2 => let p := reabs (tgt - length Up2) Up2 L2 in sfoldN cm lf tgt w2 (fst p) (snd p) (acc + d)
      | res => res
      end
  end.

Theorem stream_nextN : forall n cm lf tgt odd k Low Up L acc D Up2 L2, (2 <= k)%nat -> Up <> [] ->
  sfoldN cm lf tgt (snd (bounces Low (inp odd n))) Up L acc = UNextN D Up2 L2 ->
  exists N, Z.of_N N = (26 * Z.of_nat (wsum n odd k) + 26 * Z.of_nat (bvis Low (inp odd n))
                        + 4 * (bsum (fst (bounces Low (inp odd n))) - bsum Low) - 3 * Z.of_nat n + (D - acc))%Z
    /\ rc N (hconf odd k (Low ++ Up) L)
            (hconf (oddafter n odd) (kafter n odd k) (fst (bounces Low (inp odd n)) ++ Up2) L2).
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k Low Up L acc D Up2 L2 Hk HU H.
  - cbn in H. injection H as <- <- <-. exists 0%N. split; [| apply rc_refl].
    cbn [wsum bvis inp bounces fst]. lia.
  - cbn [inp bounces oddafter kafter wsum bvis fst snd] in H |- *.
    assert (Hk2 : (2 <= kwall odd k)%nat) by (pose proof (kwall_ge odd k); lia).
    change (fst (upd (inj odd) Low)) with (new_states (inj odd) Low) in H |- *.
    change (snd (upd (inj odd) Low)) with (sig_after (inj odd) Low) in H |- *.
    destruct (sig_after (inj odd) Low) eqn:Es.
    4: {
      assert (EU : ustepN cm lf (sig_after (inj odd) Low) Up L = UNextN 0 Up L)
        by (rewrite Es; unfold ustepN; destruct Up; [contradiction | reflexivity]).
      destruct (ustepN_sound cm lf odd k Low Up L 0 Up L Hk EU) as [N1 [EN1 [R1 _]]].
      destruct (IH cm lf tgt (negb odd) (kwall odd k) (new_states (inj odd) Low) Up L acc D Up2 L2 Hk2 HU H)
        as [N2 [EN2 R2]].
      exists (N1 + N2)%N. split; [| exact (rc_trans _ _ _ _ _ R1 R2)].
      rewrite N2Z.inj_add, EN1, EN2. unfold lowcnt. lia. }
    all: cbn [sfoldN] in H.
    all: match type of H with context [ustepN ?a1 ?a2 ?s ?a3 ?a4] =>
           destruct (ustepN a1 a2 s a3 a4) as [d Up1 L1 | | c] eqn:EU end; try discriminate H;
         rewrite <- Es in EU;
         destruct (ustepN_sound cm lf odd k Low Up L d Up1 L1 Hk EU) as [N1 [EN1 [R1 HU1]]];
         rewrite (hconf_reabs (tgt - length Up1) (negb odd) (kwall odd k) (new_states (inj odd) Low) Up1 L1) in R1;
         destruct (IH cm lf tgt (negb odd) (kwall odd k) (new_states (inj odd) Low) _ _ (acc + d)%Z D Up2 L2 Hk2
                     (reabs_nonempty _ _ _ HU1) H) as [N2 [EN2 R2]];
         exists (N1 + N2)%N; split; [| exact (rc_trans _ _ _ _ _ R1 R2)];
         rewrite N2Z.inj_add, EN1, EN2; unfold lowcnt; lia.
Qed.

(* ---------- one period of the engine, counted ---------- *)

Lemma rep1 : forall {X} (w : list X), rep 1 w = w.
Proof. intros X w. simpl. apply app_nil_r. Qed.

Definition period_cnt (odd : bool) (k : nat) (Base Mid : list Q) (D : Z) : Z :=
  (26 * wsumZ (1 * 4 ^ length Base) odd (Z.of_nat k)
   + 26 * Z.of_nat (vcount Base (inp odd (1 * 4 ^ length Base)) + vcount Mid (base_word odd Base))
   + 4 * (bsum (fst (feedL Mid (rep 1 (base_word odd Base)))) - bsum Mid)
   - 3 * Z.of_nat (1 * 4 ^ length Base) + D)%Z.

Theorem engine_periodN : forall cm lf tgt odd k Base Mid Up L D Up2 L2,
  (2 <= k)%nat -> Base <> [] -> Up <> [] ->
  sfoldN cm lf tgt (snd (feedL Mid (rep 1 (base_word odd Base)))) Up L 0 = UNextN D Up2 L2 ->
  exists N, Z.of_N N = period_cnt odd k Base Mid D
    /\ rc N (hconf odd k (Base ++ Mid ++ Up) L)
            (hconf (oddafter (1 * 4 ^ length Base) odd) (kafter (1 * 4 ^ length Base) odd k)
                   (Base ++ fst (feedL Mid (rep 1 (base_word odd Base))) ++ Up2) L2).
Proof.
  intros cm lf tgt odd k Base Mid Up L D Up2 L2 Hk HB HU H.
  assert (Hw : bounces (Base ++ Mid) (inp odd (1 * 4 ^ length Base))
               = (Base ++ fst (feedL Mid (rep 1 (base_word odd Base))), snd (feedL Mid (rep 1 (base_word odd Base))))).
  { rewrite bounces_feedL by apply inp_noSN. rewrite feedL_app_stages, period_output by exact HB. reflexivity. }
  assert (H2 : sfoldN cm lf tgt (snd (bounces (Base ++ Mid) (inp odd (1 * 4 ^ length Base)))) Up L 0 = UNextN D Up2 L2)
    by (rewrite Hw; exact H).
  destruct (stream_nextN _ cm lf tgt odd k (Base ++ Mid) Up L 0 D Up2 L2 Hk HU H2) as [N [EN R]].
  rewrite Hw in EN, R. cbn [fst] in EN, R.
  exists N. split; [| rewrite <- !app_assoc in R; exact R].
  rewrite EN. unfold period_cnt. rewrite wsumZ_ok.
  rewrite bvis_vcount by apply inp_noSN. rewrite vcount_app.
  rewrite period_output by exact HB. cbn [snd].
  fold (base_word odd Base). rewrite !rep1, !bsum_app. lia.
Qed.

(* ---------- the counted checker, run on its own ---------- *)

Theorem hrun2N_next : forall n cm lf tgt odd k C L acc m odd' k' C' L',
  hrun2N n cm lf tgt odd k C L acc = HNextN m odd' k' C' L' ->
  exists d, m = (acc + d)%N /\ rc d (hconf odd k C L) (hconf odd' k' C' L').
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k C L acc m odd' k' C' L' H; cbn [hrun2N] in H.
  - injection H as <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl].
  - destruct (hstepN_sound cm lf odd k C L) as [HN _].
    destruct (hstepN cm lf odd k C L) as [d o2 k2 C2 L2 | d | c] eqn:E; try discriminate.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [d2 [Hm Hd2]].
    rewrite <- reabs_ok in Hd2.
    exists (d + d2)%N. split; [rewrite Hm; lia | exact (rc_trans _ _ _ _ _ (HN _ _ _ _ _ eq_refl) Hd2)].
Qed.

(* ---------- the engine's run, counted ---------- *)

Fixpoint prunN (p cm lf tgt tgt2 B M : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) (acc : N) : hresN :=
  match p with
  | O => HNextN acc odd k C L
  | S p' =>
    if Nat.ltb k 2 then HStuckN 11 else
    if Nat.eqb B 0 then HStuckN 12 else
    let Base := firstn B C in
    let Mid := firstn M (skipn B C) in
    let Up := skipn (B + M) C in
    if Nat.leb (length C) (B + M) then
      (* the cut is inside the GPU stages: this period bounce by bounce *)
      match hrun2N (1 * 4 ^ length Base) cm lf tgt2 odd k C L acc with
      | HNextN a2 o2 k2 C2 L2 => prunN p' cm lf tgt tgt2 B M o2 k2 C2 L2 a2
      | res => res
      end
    else
      match sfoldN cm lf tgt (snd (feedL Mid (rep 1 (base_word odd Base)))) Up L 0 with
      | UNextN Dc Up2 L2 =>
          prunN p' cm lf tgt tgt2 B M (oddafter (1 * 4 ^ length Base) odd) (kafter (1 * 4 ^ length Base) odd k)
                (Base ++ fst (feedL Mid (rep 1 (base_word odd Base))) ++ Up2) L2
                (acc + Z.to_N (period_cnt odd k Base Mid Dc))
      | _ =>
          (* stuck, or the halting period: bounce by bounce, so the halt is counted to its step *)
          match hrun2N (1 * 4 ^ length Base) cm lf tgt2 odd k C L acc with
          | HNextN a2 o2 k2 C2 L2 => prunN p' cm lf tgt tgt2 B M o2 k2 C2 L2 a2
          | res => res
          end
      end
  end.

Theorem prunN_halt : forall p cm lf tgt tgt2 B M odd k C L acc m,
  prunN p cm lf tgt tgt2 B M odd k C L acc = HHaltN m ->
  exists d, m = (acc + d)%N /\ halts_at d (hconf odd k C L).
Proof.
  induction p as [| p IH]; intros cm lf tgt tgt2 B M odd k C L acc m H; cbn [prunN] in H; [discriminate |].
  destruct (Nat.ltb k 2) eqn:Ek; [discriminate |].
  apply Nat.ltb_ge in Ek.
  destruct (Nat.eqb B 0) eqn:EB; [discriminate |].
  apply Nat.eqb_neq in EB.
  assert (Slow : match hrun2N (1 * 4 ^ length (firstn B C)) cm lf tgt2 odd k C L acc with
                 | HNextN a2 o2 k2 C2 L2 => prunN p cm lf tgt tgt2 B M o2 k2 C2 L2 a2
                 | res => res
                 end = HHaltN m -> exists d, m = (acc + d)%N /\ halts_at d (hconf odd k C L)).
  { intro H1.
    destruct (hrun2N (1 * 4 ^ length (firstn B C)) cm lf tgt2 odd k C L acc) as [a2 o2 k2 C2 L2 | a2 | c] eqn:EH;
      try discriminate.
    - destruct (hrun2N_next _ _ _ _ _ _ _ _ _ _ _ _ _ _ EH) as [d1 [Ha2 R1]].
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ H1) as [d2 [Hm R2]].
      exists (d1 + d2)%N. split; [rewrite Hm, Ha2; lia | exact (rc_halts_at _ _ _ _ R1 R2)].
    - injection H1 as <-. exact (hrun2N_halt _ _ _ _ _ _ _ _ _ _ EH). }
  destruct (Nat.leb (length C) (B + M)) eqn:El; [exact (Slow H) |].
  apply Nat.leb_gt in El.
  assert (HBase : firstn B C <> []).
  { intro Z. apply (f_equal (@length Q)) in Z. rewrite length_firstn in Z. simpl in Z. lia. }
  assert (HUp : skipn (B + M) C <> []).
  { intro Z. apply (f_equal (@length Q)) in Z. rewrite length_skipn in Z. simpl in Z. lia. }
  destruct (sfoldN cm lf tgt (snd (feedL (firstn M (skipn B C)) (rep 1 (base_word odd (firstn B C)))))
                   (skipn (B + M) C) L 0) as [D Up2 L2 | | c] eqn:ES; [| exact (Slow H) | exact (Slow H)].
  destruct (engine_periodN cm lf tgt odd k (firstn B C) (firstn M (skipn B C)) (skipn (B + M) C) L D Up2 L2
              Ek HBase HUp ES) as [N [EN R]].
  rewrite gpu_part_ok in R.
  destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ H) as [d2 [Hm R2]].
  rewrite <- EN, N2Z.id in Hm.
  exists (N + d2)%N. split; [rewrite Hm; lia | exact (rc_halts_at _ _ _ _ R R2)].
Qed.

Corollary prunN_halts_at : forall p cm lf tgt tgt2 B M odd k C L m,
  prunN p cm lf tgt tgt2 B M odd k C L 0 = HHaltN m -> halts_at m (hconf odd k C L).
Proof.
  intros p cm lf tgt tgt2 B M odd k C L m H.
  destruct (prunN_halt _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [d [-> Hd]]. exact Hd.
Qed.
