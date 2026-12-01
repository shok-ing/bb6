(* The end of the oracle checker's run: single bounces it computes itself, and the halting bounce.

   Near the halt the engine descends to shorter records; the last stretch the checker does bounce
   by bounce with records it builds itself (self_rec: nothing to trust, its claim is proved), and
   the bounce in which the machine halts it counts with uhaltN: the forward front through the wall
   (in closed form, fcnt_wall, since the wall has ~10^19 pairs by then), the low and upper pairs,
   the arrival at the cut, and the literal run up to the halt (HybridCount.arrive_haltN).

     prunS          the checker over a list of records: the engine's (RGpu), a bounce it computes
                    itself (RSelf), or a move of the GPU/CPU boundary (RPart, for deep disturbances)
     prunS_sound    only the engine's records need their claims
     uhaltN_sound   if uhaltN reports m, the machine halts after exactly m steps from the
                    configuration at the start of that bounce
     halts_oracle   the chain from any proved starting point: halts after exactly
                    start + (records' count) + (halting bounce's count) steps
     machine_halts_oracle  the same from the blank tape *)

From Stdlib Require Import List NArith ZArith Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Count Counter Wall Sweep VisitSweep Hybrid Period PeriodLink Stream
  CountSweep ClockSweep HybridCount EngineCount RealMachine RealCount OracleRun.

(* ---------- one bounce, computed by the checker ---------- *)

Definition self_rec (odd : bool) (Low : list Q) : orec :=
  (1%Z, (match sig_after (inj odd) Low with SN => [] | s => [s] end), N.of_nat (vis (inj odd) Low),
   new_states (inj odd) Low).

Lemma self_rec_ok : forall odd Low,
  let '(nz, w, V, Low') := self_rec odd Low in exists n, Z.of_nat n = nz /\ ok_claim n odd Low w V Low'.
Proof.
  intros odd Low. unfold self_rec. exists 1%nat. split; [reflexivity |]. split.
  - cbn [inp bounces]. change (fst (upd (inj odd) Low)) with (new_states (inj odd) Low).
    change (snd (upd (inj odd) Low)) with (sig_after (inj odd) Low).
    cbn [fst snd]. destruct (sig_after (inj odd) Low); reflexivity.
  - cbn [inp bvis]. rewrite Nat.add_0_r. reflexivity.
Qed.

(* the records the checker reads: the engine's (trusted claims), one bounce it computes itself, or
   a move of the boundary between the GPU's low stages and the CPU's stages (the configuration is
   the same: hconf depends only on Low ++ Up) *)
Inductive rec := RGpu (r : orec) | RSelf | RPart (j : nat).

Definition orec_of (r : rec) (odd : bool) (Low : list Q) : orec :=
  match r with RGpu x => x | _ => self_rec odd Low end.

(* one engine or self record *)
Definition pstep (cm lf tgt : nat) (r : orec) (odd : bool) (k : N) (Low Up : list Q) (L : list bool) (acc : N)
  : ores + (bool * N * list Q * list Q * list bool * N) :=
  let '(nz, w, V, Low') := r in
  if N.ltb k 2 then inl (ORes 1 acc odd k Low Up L) else
  match Up with
  | [] => inl (ORes 2 acc odd k Low Up L)
  | _ :: _ =>
      match sfoldN cm lf tgt w Up L 0 with
      | UNextN Dc Up2 L2 => inr (oddC nz odd, kC nz odd k, Low', Up2, L2, (acc + Z.to_N (ocnt nz odd k Low Low' V Dc))%N)
      | UHaltN => inl (ORes 3 acc odd k Low Up L)
      | UStuckN c => inl (ORes (4 + c) acc odd k Low Up L)
      end
  end.

Lemma pstep_sound : forall cm lf tgt r odd k Low Up L acc,
  (let '(nz, w, V, Low') := r in exists n, Z.of_nat n = nz /\ ok_claim n odd Low w V Low') ->
  match pstep cm lf tgt r odd k Low Up L acc with
  | inl (ORes _ acc' odd' k' Low2 Up' L') =>
      acc' = acc /\ odd' = odd /\ k' = k /\ Low2 = Low /\ Up' = Up /\ L' = L
  | inr (odd', k', Low2, Up', L', acc') =>
      exists d, acc' = (acc + d)%N /\ rc d (hconf odd (N.to_nat k) (Low ++ Up) L) (hconf odd' (N.to_nat k') (Low2 ++ Up') L')
  end.
Proof.
  intros cm lf tgt [[[nz w] V] Low'] odd k Low Up L acc [n [Hn Hc]]. unfold pstep.
  destruct (N.ltb k 2) eqn:Ek; [repeat split; reflexivity |].
  assert (Hk : (2 <= N.to_nat k)%nat)
    by (apply N.ltb_ge in Ek; apply N2Z.inj_le in Ek; rewrite <- N_nat_Z in Ek; change (Z.of_N 2) with 2%Z in Ek; lia).
  destruct Up as [| u0 Up0] eqn:EU; [repeat split; reflexivity |].
  rewrite <- EU.
  assert (HU : Up <> []) by (rewrite EU; discriminate).
  destruct (sfoldN cm lf tgt w Up L 0) as [Dc Up2 L2 | | c] eqn:ES; [| repeat split; reflexivity | repeat split; reflexivity].
  subst nz.
  destruct (oracle_step cm lf tgt n odd k Low Up L w V Low' Dc Up2 L2 Hk HU Hc ES) as [N [EN R]].
  exists N. split; [rewrite <- EN, N2Z.id; reflexivity | exact R].
Qed.

Fixpoint prunS (cm lf tgt : nat) (recs : list rec) (odd : bool) (k : N) (Low Up : list Q) (L : list bool) (acc : N) : ores :=
  match recs with
  | [] => ORes 0 acc odd k Low Up L
  | RPart j :: recs' => prunS cm lf tgt recs' odd k (firstn j (Low ++ Up)) (skipn j (Low ++ Up)) L acc
  | r :: recs' =>
      match pstep cm lf tgt (orec_of r odd Low) odd k Low Up L acc with
      | inl res => res
      | inr (odd', k', Low', Up', L', acc') => prunS cm lf tgt recs' odd' k' Low' Up' L' acc'
      end
  end.

(* the engine's records' claims, for the states the checker is in *)
Fixpoint all_okS (cm lf tgt : nat) (recs : list rec) (odd : bool) (k : N) (Low Up : list Q) (L : list bool) : Prop :=
  match recs with
  | [] => True
  | RPart j :: recs' => all_okS cm lf tgt recs' odd k (firstn j (Low ++ Up)) (skipn j (Low ++ Up)) L
  | r :: recs' =>
      (match r with
       | RGpu x => let '(nz, w, V, Low') := x in exists n, Z.of_nat n = nz /\ ok_claim n odd Low w V Low'
       | _ => True
       end) /\
      match pstep cm lf tgt (orec_of r odd Low) odd k Low Up L 0 with
      | inl _ => True
      | inr (odd', k', Low', Up', L', _) => all_okS cm lf tgt recs' odd' k' Low' Up' L'
      end
  end.

Lemma pstep_acc : forall cm lf tgt r odd k Low Up L acc,
  match pstep cm lf tgt r odd k Low Up L acc, pstep cm lf tgt r odd k Low Up L 0 with
  | inr (o1, k1, Lo1, U1, L1, _), inr (o2, k2, Lo2, U2, L2, _) => o1 = o2 /\ k1 = k2 /\ Lo1 = Lo2 /\ U1 = U2 /\ L1 = L2
  | inl _, inl _ => True
  | _, _ => False
  end.
Proof.
  intros cm lf tgt [[[nz w] V] Low'] odd k Low Up L acc. unfold pstep.
  destruct (N.ltb k 2); [exact I |]. destruct Up; [exact I |].
  destruct (sfoldN cm lf tgt w (q :: Up) L 0); [repeat split | exact I | exact I].
Qed.

Theorem prunS_sound : forall recs cm lf tgt odd k Low Up L acc s acc' odd' k' Low2 Up' L',
  all_okS cm lf tgt recs odd k Low Up L ->
  prunS cm lf tgt recs odd k Low Up L acc = ORes s acc' odd' k' Low2 Up' L' ->
  exists d, acc' = (acc + d)%N /\ rc d (hconf odd (N.to_nat k) (Low ++ Up) L) (hconf odd' (N.to_nat k') (Low2 ++ Up') L').
Proof.
  induction recs as [| r recs IH];
    intros cm lf tgt odd k Low Up L acc s acc' odd' k' Low2 Up' L' HA H.
  - cbn [prunS] in H. injection H as <- <- <- <- <- <- <-. exists 0%N. split; [lia | apply rc_refl].
  - assert (Hgen : forall x, orec_of r odd Low = x ->
              (let '(nz, w, V, Low') := x in exists n, Z.of_nat n = nz /\ ok_claim n odd Low w V Low') ->
              (match pstep cm lf tgt x odd k Low Up L 0 with
               | inl _ => True
               | inr (odd2, k2, Low3, Up3, L3, _) => all_okS cm lf tgt recs odd2 k2 Low3 Up3 L3
               end) ->
              match pstep cm lf tgt x odd k Low Up L acc with
              | inl res => res
              | inr (odd2, k2, Low3, Up3, L3, acc2) => prunS cm lf tgt recs odd2 k2 Low3 Up3 L3 acc2
              end = ORes s acc' odd' k' Low2 Up' L' ->
              exists d, acc' = (acc + d)%N /\ rc d (hconf odd (N.to_nat k) (Low ++ Up) L) (hconf odd' (N.to_nat k') (Low2 ++ Up') L')).
    { intros x _ Hc HR H1.
      pose proof (pstep_sound cm lf tgt x odd k Low Up L acc Hc) as PS.
      pose proof (pstep_acc cm lf tgt x odd k Low Up L acc) as PA.
      destruct (pstep cm lf tgt x odd k Low Up L acc) as [[s1 a1 o1 k1 Lo1 U1 L1] | [[[[[o1 k1] Lo1] U1] L1] a1]];
        destruct (pstep cm lf tgt x odd k Low Up L 0) as [r0 | [[[[[o2 k2] Lo2] U2] L2] a2]]; try contradiction.
      - injection H1 as <- <- <- <- <- <- <-. destruct PS as [-> [-> [-> [-> [-> ->]]]]].
        exists 0%N. split; [lia | apply rc_refl].
      - destruct PA as [<- [<- [<- [<- <-]]]].
        destruct PS as [d1 [Ha1 R1]].
        destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HR H1) as [d2 [Hd2 R2]].
        exists (d1 + d2)%N. split; [rewrite Hd2, Ha1; lia | exact (rc_trans _ _ _ _ _ R1 R2)]. }
    destruct r as [x | | j].
    + cbn [prunS all_okS orec_of] in HA, H. destruct HA as [Hc HR]. exact (Hgen x eq_refl Hc HR H).
    + cbn [prunS all_okS orec_of] in HA, H. destruct HA as [_ HR].
      exact (Hgen (self_rec odd Low) eq_refl (self_rec_ok odd Low) HR H).
    + cbn [prunS all_okS] in HA, H.
      assert (E : hconf odd (N.to_nat k) (Low ++ Up) L
                  = hconf odd (N.to_nat k) (firstn j (Low ++ Up) ++ skipn j (Low ++ Up)) L)
        by (rewrite firstn_skipn; reflexivity).
      rewrite E. exact (IH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA H).
Qed.

(* ---------- the halting bounce ---------- *)

Lemma fcnt_wall : forall m X odd,
  fcnt (repeat Q0 m ++ X) (inj odd) Q0 Q0 Q0 = (N.of_nat m * kF (inj odd) Q0 Q0 Q0 + fcnt X (inj odd) Q0 Q0 Q0)%N.
Proof.
  induction m as [| m IH]; intros X odd; [reflexivity |].
  cbn [repeat app fcnt]. rewrite (first_noturn odd Q0).
  change (snd (stage Q0 (inj odd))) with (snd (stage Q0 (inj odd))). rewrite inj_Q0. cbn [snd].
  rewrite IH. lia.
Qed.

(* the forward front's steps up to the cut (C' = all abstract pairs), the arrival, the literal run *)
Definition hcnt (odd : bool) (k : N) (C' : list Q) (kfa n0 : N) : N :=
  if N.eqb k 2 then
    match C' with y :: R2 => (kS odd Q0 y + fcnt R2 (inj odd) Q0 Q0 y + kfa + n0)%N | [] => 0%N end
  else (kS odd Q0 Q0 + (k - 3) * kF (inj odd) Q0 Q0 Q0 + fcnt C' (inj odd) Q0 Q0 Q0 + kfa + n0)%N.

Lemma hcnt_ok : forall odd k C' kfa n0 y R2, (2 <= N.to_nat k)%nat ->
  repeat Q0 (N.to_nat k - 2) ++ C' = y :: R2 ->
  hcnt odd k C' kfa n0 = (kS odd Q0 y + fcnt R2 (sig_after (inj odd) []) Q0 Q0 y + kfa + n0)%N.
Proof.
  intros odd k C' kfa n0 y R2 Hk EY. unfold hcnt.
  change (sig_after (inj odd) []) with (inj odd).
  destruct (N.eqb k 2) eqn:E.
  - apply N.eqb_eq in E. subst k. change (repeat Q0 (N.to_nat 2 - 2) ++ C') with C' in EY. rewrite EY. reflexivity.
  - apply N.eqb_neq in E.
    assert (Hk3 : (3 <= N.to_nat k)%nat).
    { destruct (Nat.eq_dec (N.to_nat k) 2) as [E2 | E2]; [| lia].
      exfalso. apply E. rewrite <- (N2Nat.id k), E2. reflexivity. }
    replace (N.to_nat k - 2)%nat with (S (N.to_nat k - 3)) in EY by lia.
    cbn [repeat app] in EY. injection EY as <- <-.
    rewrite fcnt_wall.
    replace (k - 3)%N with (N.of_nat (N.to_nat k - 3)) by (rewrite Nat2N.inj_sub, N2Nat.id; reflexivity).
    lia.
Qed.

Fixpoint uhaltN (cm lf : nat) (odd : bool) (k : N) (Low Up : list Q) (L : list bool) : option N :=
  match cm with
  | O => None
  | S cm' =>
    if N.ltb k 2 then None else
    if Nat.ltb (length Up) 4 then None else
    if sg_eqb (sig_after (sig_after (inj odd) Low) Up) SN
    then uhaltN cm' lf odd k Low (removelast Up) (rest (last Up Q0) ++ L)
    else
    match split3 Up, L with
    | Some (Upre, q3, q2, q1), x :: r =>
        match FW (snd (stage q3 (sig_after (sig_after (inj odd) Low) Upre))) q2 q1 Q0,
              TR (sig_after (sig_after (inj odd) Low) Upre) q3 q2 with
        | Some (qa, wa), Some t3 =>
            match lrunN lf qa (rev (firstn 12 wa)) x r with
            | LHaltN n0 =>
                Some (hcnt odd k ((Low ++ Upre) ++ [q3; q2; q1]) (kF (sig_after (sig_after (inj odd) Low) Upre) q3 q2 q1) n0)
            | _ => None
            end
        | _, _ => None
        end
    | _, _ => None
    end
  end.

Theorem uhaltN_sound : forall cm lf odd k Low Up L m,
  uhaltN cm lf odd k Low Up L = Some m -> halts_at m (hconf odd (N.to_nat k) (Low ++ Up) L).
Proof.
  induction cm as [| cm IH]; intros lf odd k Low Up L m H; cbn [uhaltN] in H; [discriminate |].
  destruct (N.ltb k 2) eqn:Ek; [discriminate |].
  assert (Hk : (2 <= N.to_nat k)%nat).
  { apply N.ltb_ge in Ek. apply N2Z.inj_le in Ek. rewrite <- N_nat_Z in Ek. change (Z.of_N 2) with 2%Z in Ek. lia. }
  destruct (Nat.ltb (length Up) 4) eqn:Elen; [discriminate |].
  apply Nat.ltb_ge in Elen.
  assert (HU : Up <> []) by (intro Z; subst; simpl in Elen; lia).
  destruct (sg_eqb (sig_after (sig_after (inj odd) Low) Up) SN) eqn:ES.
  - rewrite (cut_move_up odd (N.to_nat k) Low Up L HU). exact (IH _ _ _ _ _ _ _ H).
  - destruct (split3 Up) as [[[[Upre q3] q2] q1] |] eqn:E3; [| discriminate].
    destruct L as [| x r]; [discriminate |].
    destruct (FW (snd (stage q3 (sig_after (sig_after (inj odd) Low) Upre))) q2 q1 Q0) as [[qa wa] |] eqn:EFa;
      [| discriminate].
    destruct (TR (sig_after (sig_after (inj odd) Low) Upre) q3 q2) as [t3 |] eqn:ETa; [| discriminate].
    destruct (lrunN lf qa (rev (firstn 12 wa)) x r) as [n0 | | n0 qx Ex] eqn:ELr; try discriminate.
    injection H as <-.
    apply split3_ok in E3. subst Up.
    apply sg_eqb_false in ES.
    rewrite <- sig_after_cat in EFa, ETa.
    assert (HS : sig_after (inj odd) ((Low ++ Upre) ++ [q3; q2; q1]) <> SN)
      by (rewrite <- app_assoc, sig_after_cat; exact ES).
    replace (Low ++ Upre ++ [q3; q2; q1]) with ((Low ++ Upre) ++ [q3; q2; q1]) by (symmetry; apply app_assoc).
    destruct (N.to_nat k) as [| [| k']] eqn:EK; [lia | lia |].
    destruct (repeat Q0 k' ++ (Low ++ Upre) ++ [q3; q2; q1]) as [| y R2] eqn:EY.
    { exfalso. apply app_eq_nil in EY as [_ EY]. apply app_eq_nil in EY as [_ EY]. discriminate. }
    rewrite <- sig_after_cat.
    assert (EY' : repeat Q0 (N.to_nat k - 2) ++ ((Low ++ Upre) ++ [q3; q2; q1]) = y :: R2)
      by (rewrite EK; replace (S (S k') - 2)%nat with k' by lia; exact EY).
    rewrite (hcnt_ok odd k _ _ n0 y R2 ltac:(rewrite EK; lia) EY').
    exact (arrive_haltN lf odd k' (Low ++ Upre) q3 q2 q1 x r qa wa t3 y R2 n0 HS EFa ETa EY ELr).
Qed.

(* ---------- the whole chain ---------- *)

Theorem halts_oracle : forall X s0 Up0 L0 S0 cm lf tgt recs acc odd' k' Low2 Up' L' m,
  rc s0 X (hconf false 2 (low1 S0 ++ Up0) L0) ->
  all_okS cm lf tgt recs false 2 (low1 S0) Up0 L0 ->
  prunS cm lf tgt recs false 2 (low1 S0) Up0 L0 0 = ORes 0 acc odd' k' Low2 Up' L' ->
  uhaltN cm lf odd' k' Low2 Up' L' = Some m ->
  halts_at (s0 + acc + m) X.
Proof.
  intros X s0 Up0 L0 S0 cm lf tgt recs acc odd' k' Low2 Up' L' m H0 HA H HH.
  destruct (prunS_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA H) as [d [Hd R]].
  rewrite Hd, N.add_0_l. change (N.to_nat 2) with 2%nat in R.
  exact (rc_halts_at _ _ _ _ (rc_trans _ _ _ _ _ H0 R) (uhaltN_sound _ _ _ _ _ _ _ _ HH)).
Qed.

(* from the blank tape: the engine's first record from the anchor, converted (OracleRun.first_rec) *)
Theorem machine_halts_oracle : forall S0 c cm lf tgt recs acc odd' k' Low2 Up' L' m,
  (2 <= S0)%nat -> (S0 < c <= 165)%nat ->
  all_okS cm lf tgt recs false 2 (low1 S0) (repeat Q2 (c - S0)) (real_L c) ->
  prunS cm lf tgt recs false 2 (low1 S0) (repeat Q2 (c - S0)) (real_L c) 0 = ORes 0 acc odd' k' Low2 Up' L' ->
  uhaltN cm lf odd' k' Low2 Up' L' = Some m ->
  halts_at (773919 + acc + m) blank.
Proof.
  intros S0 c cm lf tgt recs acc odd' k' Low2 Up' L' m HS Hc HA H HH.
  assert (EC : low1 S0 ++ repeat Q2 (c - S0) = real_C c).
  { unfold low1, real_C. cbn [app]. f_equal. f_equal. rewrite <- repeat_app. f_equal. lia. }
  assert (H0 : rc 773919 blank (hconf false 2 (low1 S0 ++ repeat Q2 (c - S0)) (real_L c)))
    by (rewrite EC; exact (real_startN c ltac:(lia))).
  exact (halts_oracle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 HA H HH).
Qed.

(* the engine's first record, from the anchor, satisfies the converted claim (OracleRun) *)
Lemma first_rec_claim : forall S0 r1 n1, (2 <= S0)%nat ->
  (let '(nz, w, V, Low') := r1 in Z.of_nat (S n1) = nz /\ ok_claim (S n1) true (low0 S0) w V Low') ->
  let '(nz, w, V, Low') := first_rec S0 r1 in exists n, Z.of_nat n = nz /\ ok_claim n false (low1 S0) w V Low'.
Proof.
  intros S0 [[[nz w] V] Low'] n1 HS [Hn Hc]. cbn [first_rec].
  exists n1. split; [lia | exact (first_rec_ok S0 n1 w V Low' HS Hc)].
Qed.
