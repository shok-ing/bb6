(* Layer 5: the stream interface between the GPU stages and the CPU hybrid.

   The engine splits the abstract pairs into Low (the stages it runs, word by word) and Up (the
   stages the CPU stream hybrid runs, with the cut and the literal tape above them). Each period
   the GPU sends up the signals that leave Low, in order; the CPU processes them one at a time.

     ustep        the CPU's step for one incoming signal: the stage update of Up, or (when the
                  signal reaches the cut) the literal run and return front of Hybrid.v, moving the
                  cut left inside Up if needed
     ustep_sound  for ANY low stages Low whose escaping signal is s, a sweep of the whole machine
                  is: Low takes the stage update, and Up, L take ustep s
     stream_sound so n bounces of the machine are: Low after n bounces (Period.bounces), and Up, L
                  after ustep is applied to the signals Low sends up, in order
     engine_stream with Low = Base ++ Mid (Base returns every period, Period.v): m periods are
                  Mid fed m times with the base word, and the CPU processing what Mid sends up.
                  If the CPU reaches a halt, the machine halts. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Counter Wall Sweep VisitSweep Hybrid Period PeriodLink.

Inductive ures := UNext (Up : list Q) (L : list bool) | UHalt | UStuck (code : nat).

Fixpoint uinteract (cm lf : nat) (s : Sg) (Up : list Q) (L : list bool) : ures :=
  match cm with
  | O => UStuck 3
  | S cm' =>
    if Nat.ltb (length Up) 4 then UStuck 4 else
    if sg_eqb (sig_after s Up) SN
    then uinteract cm' lf s (removelast Up) (rest (last Up Q0) ++ L)
    else
    match split3 Up, L with
    | Some (Upre, q3, q2, q1), x :: r =>
        match FW (snd (stage q3 (sig_after s Upre))) q2 q1 Q0, TR (sig_after s Upre) q3 q2 with
        | Some (qa, wa), Some t3 =>
            match lrun lf qa (rev (firstn 12 wa)) x r with
            | LHalt => UHalt
            | LOut => UStuck 5
            | LExit qx Ex =>
                match find_m (sig_after s Upre) q3 qx t3 (firstn 12 Ex) with
                | Some (m0, m1) => UNext (new_states s (Upre ++ [q3]) ++ [m0; m1]) (skipn 12 Ex)
                | None => uinteract cm' lf s (removelast Up) (rest (last Up Q0) ++ L)
                end
            end
        | _, _ => UStuck 6
        end
    | _, _ => UStuck 7
    end
  end.

Definition ustep (cm lf : nat) (s : Sg) (Up : list Q) (L : list bool) : ures :=
  match Up with
  | [] => UStuck 2
  | _ :: _ =>
      match s with
      | SN => UNext Up L
      | _ => if sg_eqb (sig_after s (removelast Up)) SN then UNext (new_states s Up) L
             else uinteract cm lf s Up L
      end
  end.

(* the CPU's run over the signals sent up, moving the cut back right towards tgt upper pairs after
   each one (Hybrid.reabs) *)
Fixpoint sfold (cm lf tgt : nat) (w : list Sg) (Up : list Q) (L : list bool) : ures :=
  match w with
  | [] => UNext Up L
  | s :: w2 =>
      match ustep cm lf s Up L with
      | UNext Up2 L2 => let p := reabs (tgt - length Up2) Up2 L2 in sfold cm lf tgt w2 (fst p) (snd p)
      | res => res
      end
  end.

(* ---------- soundness ---------- *)

Lemma last_app_ne : forall (Low Up : list Q) d, Up <> [] -> last (Low ++ Up) d = last Up d.
Proof.
  induction Low as [| a Low IH]; intros Up d HU; [reflexivity |].
  simpl. destruct (Low ++ Up) eqn:Z.
  - apply app_eq_nil in Z as [_ Z]. contradiction.
  - rewrite <- Z. apply IH. exact HU.
Qed.

Lemma cut_move_up : forall odd k Low Up L, Up <> [] ->
  hconf odd k (Low ++ Up) L = hconf odd k (Low ++ removelast Up) (rest (last Up Q0) ++ L).
Proof.
  intros odd k Low Up L HU.
  assert (HC : Low ++ Up <> []) by (intro Z; apply app_eq_nil in Z as [_ Z]; contradiction).
  rewrite (cut_move odd k (Low ++ Up) L HC), removelast_app, last_app_ne by exact HU. reflexivity.
Qed.

Lemma uinteract_sound : forall cm lf odd k Low Up L, 2 <= k ->
  (forall Up' L', uinteract cm lf (sig_after (inj odd) Low) Up L = UNext Up' L' ->
     reaches (hconf odd k (Low ++ Up) L) (hconf (negb odd) (kwall odd k) (new_states (inj odd) Low ++ Up') L'))
  /\ (uinteract cm lf (sig_after (inj odd) Low) Up L = UHalt -> halts (hconf odd k (Low ++ Up) L)).
Proof.
  induction cm as [| cm IH]; intros lf odd k Low Up L Hk; cbn [uinteract]; [split; intros; discriminate |].
  destruct (Nat.ltb (length Up) 4) eqn:Elen; [split; intros; discriminate |].
  apply Nat.ltb_ge in Elen.
  assert (HU : Up <> []) by (intro Z; subst; simpl in Elen; lia).
  destruct (sg_eqb (sig_after (sig_after (inj odd) Low) Up) SN) eqn:ES.
  - rewrite (cut_move_up odd k Low Up L HU). exact (IH lf odd k Low (removelast Up) (rest (last Up Q0) ++ L) Hk).
  - destruct (split3 Up) as [[[[Upre q3] q2] q1] |] eqn:E3; [| split; intros; discriminate].
    destruct L as [| x r]; [split; intros; discriminate |].
    destruct (FW (snd (stage q3 (sig_after (sig_after (inj odd) Low) Upre))) q2 q1 Q0) as [[qa wa] |] eqn:EFa;
      [| split; intros; discriminate].
    destruct (TR (sig_after (sig_after (inj odd) Low) Upre) q3 q2) as [t3 |] eqn:ETa; [| split; intros; discriminate].
    apply split3_ok in E3. subst Up.
    apply sg_eqb_false in ES.
    rewrite <- sig_after_cat in EFa, ETa.
    assert (HS : sig_after (inj odd) ((Low ++ Upre) ++ [q3; q2; q1]) <> SN)
      by (rewrite <- app_assoc, sig_after_cat; exact ES).
    replace (Low ++ Upre ++ [q3; q2; q1]) with ((Low ++ Upre) ++ [q3; q2; q1]) by (symmetry; apply app_assoc).
    destruct k as [| [| k']]; [lia | lia |].
    destruct (lrun lf qa (rev (firstn 12 wa)) x r) as [| | qx Ex] eqn:ELr.
    + split; [intros; discriminate | intros _].
      exact (arrive_halt lf odd k' (Low ++ Upre) q3 q2 q1 x r qa wa t3 HS EFa ETa ELr).
    + split; intros; discriminate.
    + destruct (find_m (sig_after (sig_after (inj odd) Low) Upre) q3 qx t3 (firstn 12 Ex)) as [[m0 m1] |] eqn:EM.
      * split; [| intros; discriminate].
        intros Up' L' H. injection H as <- <-.
        rewrite <- sig_after_cat in EM.
        pose proof (arrive_next lf odd k' (Low ++ Upre) q3 q2 q1 x r qa wa t3 qx Ex m0 m1 HS EFa ETa ELr EM) as R.
        replace (new_states (inj odd) ((Low ++ Upre) ++ [q3]) ++ [m0; m1])
          with (new_states (inj odd) Low ++ (new_states (sig_after (inj odd) Low) (Upre ++ [q3]) ++ [m0; m1])) in R
          by (rewrite <- (app_assoc Low Upre [q3]), (new_states_cat Low (Upre ++ [q3]) (inj odd)), <- app_assoc; reflexivity).
        exact R.
      * rewrite <- app_assoc.
        rewrite (cut_move_up odd (S (S k')) Low (Upre ++ [q3; q2; q1]) (x :: r))
          by (intro Z; apply app_eq_nil in Z as [_ Z]; discriminate).
        exact (IH lf odd (S (S k')) Low (removelast (Upre ++ [q3; q2; q1])) (rest (last (Upre ++ [q3; q2; q1]) Q0) ++ x :: r) Hk).
Qed.

Theorem ustep_sound : forall cm lf odd k Low Up L, 2 <= k ->
  (forall Up' L', ustep cm lf (sig_after (inj odd) Low) Up L = UNext Up' L' ->
     reaches (hconf odd k (Low ++ Up) L) (hconf (negb odd) (kwall odd k) (new_states (inj odd) Low ++ Up') L')
     /\ Up' <> [])
  /\ (ustep cm lf (sig_after (inj odd) Low) Up L = UHalt -> halts (hconf odd k (Low ++ Up) L)).
Proof.
  intros cm lf odd k Low Up L Hk. unfold ustep.
  destruct Up as [| u0 Up0] eqn:EU; [split; intros; discriminate |].
  rewrite <- EU.
  assert (HU : Up <> []) by (rewrite EU; discriminate).
  assert (HC : Low ++ Up <> []) by (intro Z; apply app_eq_nil in Z as [_ Z]; contradiction).
  destruct (sig_after (inj odd) Low) eqn:Es.
  4: { (* the signal stopped inside Low *)
    split; [| intros; discriminate].
    intros Up' L' H. injection H as <- <-. split; [| exact HU].
    assert (HS : sig_after (inj odd) (removelast (Low ++ Up)) = SN)
      by (rewrite removelast_app, sig_after_cat, Es by exact HU; apply sig_after_SN).
    pose proof (abstract_sound odd k (Low ++ Up) L Hk HC HS) as R.
    rewrite new_states_cat, Es, new_states_SN in R. exact R. }
  all: destruct (sg_eqb (sig_after _ (removelast Up)) SN) eqn:EA;
       [ split; [| intros; discriminate];
         intros Up' L' H; injection H as <- <-;
         split; [| intro Z; apply (f_equal (@length Q)) in Z; rewrite new_states_length in Z; rewrite EU in Z; discriminate];
         apply sg_eqb_true in EA;
         assert (HS : sig_after (inj odd) (removelast (Low ++ Up)) = SN)
           by (rewrite removelast_app, sig_after_cat, Es by exact HU; exact EA);
         pose proof (abstract_sound odd k (Low ++ Up) L Hk HC HS) as R;
         rewrite new_states_cat, Es in R; exact R
       | rewrite <- Es; destruct (uinteract_sound cm lf odd k Low Up L Hk) as [HN HH];
         split; [| exact HH];
         intros Up' L' H; split; [exact (HN Up' L' H) |] ].
  all: rewrite Es in H.
  all: clear - H; revert Up L Up' L' H; induction cm as [| cm IH]; intros Up L Up' L' H; cbn [uinteract] in H;
       [discriminate |];
       destruct (Nat.ltb (length Up) 4); [discriminate |];
       destruct (sg_eqb _ SN); [exact (IH _ _ _ _ H) |];
       destruct (split3 Up) as [[[[Upre q3] q2] q1] |]; [| discriminate];
       destruct L as [| x r]; [discriminate |];
       destruct (FW _ q2 q1 Q0) as [[qa wa] |]; [| discriminate];
       destruct (TR _ q3 q2) as [t3 |]; [| discriminate];
       destruct (lrun lf qa (rev (firstn 12 wa)) x r) as [| | qx Ex]; try discriminate;
       destruct (find_m _ q3 qx t3 (firstn 12 Ex)) as [[m0 m1] |];
       [ injection H as <- <-; intro Z; apply app_eq_nil in Z as [_ Z]; discriminate
       | exact (IH _ _ _ _ H) ].
Qed.

(* ---------- the stream run ---------- *)

Lemma reabs_app : forall n Low Up L,
  reabs n (Low ++ Up) L = (Low ++ fst (reabs n Up L), snd (reabs n Up L)).
Proof.
  induction n as [| n IH]; intros Low Up L; [reflexivity |].
  cbn [reabs]. destruct (rest_of (firstn 6 L)) as [q |]; [| reflexivity].
  rewrite <- app_assoc. apply IH.
Qed.

Lemma reabs_nonempty : forall n Up L, Up <> [] -> fst (reabs n Up L) <> [].
Proof.
  induction n as [| n IH]; intros Up L HU; [exact HU |].
  cbn [reabs]. destruct (rest_of (firstn 6 L)) as [q |]; [| exact HU].
  apply IH. intro Z. apply app_eq_nil in Z as [_ Z]. discriminate.
Qed.

Lemma hconf_reabs : forall n odd k Low Up L,
  hconf odd k (Low ++ Up) L = hconf odd k (Low ++ fst (reabs n Up L)) (snd (reabs n Up L)).
Proof.
  intros n odd k Low Up L. rewrite (reabs_ok n odd k (Low ++ Up) L), reabs_app. reflexivity.
Qed.

Theorem stream_halt : forall n cm lf tgt odd k Low Up L, 2 <= k -> Up <> [] ->
  sfold cm lf tgt (snd (bounces Low (inp odd n))) Up L = UHalt -> halts (hconf odd k (Low ++ Up) L).
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k Low Up L Hk HU H; [discriminate |].
  cbn [inp bounces fst snd] in H.
  assert (Hk2 : 2 <= kwall odd k) by (pose proof (kwall_ge odd k); lia).
  destruct (ustep_sound cm lf odd k Low Up L Hk) as [HN HH].
  change (sig_after (inj odd) Low) with (snd (upd (inj odd) Low)) in HN, HH.
  destruct (snd (upd (inj odd) Low)) eqn:Es; try rewrite Es in H; cbv beta iota in H.
  4: {
    assert (EU : ustep cm lf SN Up L = UNext Up L)
      by (unfold ustep; destruct Up; [contradiction | reflexivity]).
    destruct (HN Up L EU) as [R1 _].
    eapply reaches_halts; [exact R1 |].
    exact (IH cm lf tgt (negb odd) (kwall odd k) (new_states (inj odd) Low) Up L Hk2 HU H). }
  all: cbn [sfold] in H.
  all: match type of H with context [ustep ?a1 ?a2 ?s ?a3 ?a4] =>
         destruct (ustep a1 a2 s a3 a4) as [Up1 L1 | | c] eqn:EU end; try discriminate H;
       [ destruct (HN Up1 L1 eq_refl) as [R1 HU1];
         eapply reaches_halts; [exact R1 |];
         rewrite (hconf_reabs (tgt - length Up1));
         exact (IH cm lf tgt (negb odd) (kwall odd k) (new_states (inj odd) Low) _ _ Hk2
                   (reabs_nonempty _ _ _ HU1) H)
       | exact (HH eq_refl) ].
Qed.

Theorem stream_next : forall n cm lf tgt odd k Low Up L Up2 L2, 2 <= k -> Up <> [] ->
  sfold cm lf tgt (snd (bounces Low (inp odd n))) Up L = UNext Up2 L2 ->
  reaches (hconf odd k (Low ++ Up) L) (hconf (oddafter n odd) (kafter n odd k) (fst (bounces Low (inp odd n)) ++ Up2) L2).
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k Low Up L Up2 L2 Hk HU H.
  - cbn in H. injection H as <- <-. apply reaches_refl.
  - cbn [inp bounces oddafter kafter fst snd] in H |- *.
    assert (Hk2 : 2 <= kwall odd k) by (pose proof (kwall_ge odd k); lia).
    destruct (ustep_sound cm lf odd k Low Up L Hk) as [HN HH].
    change (sig_after (inj odd) Low) with (snd (upd (inj odd) Low)) in HN, HH.
    destruct (snd (upd (inj odd) Low)) eqn:Es; try rewrite Es in H; cbv beta iota in H.
    4: {
      assert (EU : ustep cm lf SN Up L = UNext Up L)
        by (unfold ustep; destruct Up; [contradiction | reflexivity]).
      destruct (HN Up L EU) as [R1 _].
      exact (reaches_trans _ _ _ R1 (IH cm lf tgt (negb odd) (kwall odd k) (new_states (inj odd) Low) Up L Up2 L2 Hk2 HU H)). }
    all: cbn [sfold] in H.
    all: match type of H with context [ustep ?a1 ?a2 ?s ?a3 ?a4] =>
           destruct (ustep a1 a2 s a3 a4) as [Up1 L1 | | c] eqn:EU end; try discriminate H;
         destruct (HN Up1 L1 eq_refl) as [R1 HU1];
         eapply reaches_trans; [exact R1 |];
         rewrite (hconf_reabs (tgt - length Up1));
         exact (IH cm lf tgt (negb odd) (kwall odd k) (new_states (inj odd) Low) _ _ Up2 L2 Hk2
                   (reabs_nonempty _ _ _ HU1) H).
Qed.

(* ---------- the engine plus the CPU ---------- *)

(* Low = Base ++ Mid: Base returns every period (Period.v), so over m periods the GPU feeds Mid with
   the base word m times, and what Mid sends up is what the CPU processes. *)
Definition base_word (odd : bool) (Base : list Q) : list Sg := snd (feedL Base (inp odd (4 ^ length Base))).

Theorem engine_stream_halt : forall m cm lf tgt odd k Base Mid Up L,
  2 <= k -> Base <> [] -> Up <> [] ->
  sfold cm lf tgt (snd (feedL Mid (rep m (base_word odd Base)))) Up L = UHalt ->
  halts (hconf odd k (Base ++ Mid ++ Up) L).
Proof.
  intros m cm lf tgt odd k Base Mid Up L Hk HB HU H.
  rewrite app_assoc.
  apply (stream_halt (m * 4 ^ length Base) cm lf tgt odd k (Base ++ Mid) Up L Hk HU).
  rewrite bounces_feedL by apply inp_noSN.
  rewrite feedL_app_stages, period_output by exact HB. exact H.
Qed.

Theorem engine_stream_next : forall m cm lf tgt odd k Base Mid Up L Up2 L2,
  2 <= k -> Base <> [] -> Up <> [] ->
  sfold cm lf tgt (snd (feedL Mid (rep m (base_word odd Base)))) Up L = UNext Up2 L2 ->
  reaches (hconf odd k (Base ++ Mid ++ Up) L)
          (hconf (oddafter (m * 4 ^ length Base) odd) (kafter (m * 4 ^ length Base) odd k)
                 (Base ++ fst (feedL Mid (rep m (base_word odd Base))) ++ Up2) L2).
Proof.
  intros m cm lf tgt odd k Base Mid Up L Up2 L2 Hk HB HU H.
  rewrite app_assoc.
  assert (H2 : sfold cm lf tgt (snd (bounces (Base ++ Mid) (inp odd (m * 4 ^ length Base)))) Up L = UNext Up2 L2).
  { rewrite bounces_feedL by apply inp_noSN. rewrite feedL_app_stages, period_output by exact HB. exact H. }
  pose proof (stream_next _ cm lf tgt odd k (Base ++ Mid) Up L Up2 L2 Hk HU H2) as R.
  rewrite bounces_feedL in R by apply inp_noSN.
  rewrite feedL_app_stages, period_output in R by exact HB.
  cbn [fst snd] in R. rewrite (app_assoc Base). exact R.
Qed.
