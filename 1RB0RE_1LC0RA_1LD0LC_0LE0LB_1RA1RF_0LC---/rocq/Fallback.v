(* Layer 5: the engine's run with its fallback for deep disturbances.

   prun runs one period of 4^B bounces at a time, as the engine does:
     - normally the stream step: the B base stages give the period's base word (recomputed from
       whatever state they are in, so a disturbance that shifts their phase is harmless), the M
       middle stages are fed it, and the CPU (Stream.sfold) processes what they send up;
     - if the CPU gets stuck (the disturbance needs the cut inside the GPU stages), or the cut is
       already there, the same period is redone bounce by bounce with the full checker
       (Hybrid.hrun2), which may move the cut anywhere;
     - streaming resumes at the next period once the cut is back above the GPU stages.
   prun_halt: if prun reaches a halt, the machine halts. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Counter Wall Sweep Hybrid Period PeriodLink Stream.

Theorem hrun2_reaches : forall n cm lf tgt odd k C L odd' k' C' L',
  hrun2 n cm lf tgt odd k C L = HNext odd' k' C' L' -> reaches (hconf odd k C L) (hconf odd' k' C' L').
Proof.
  induction n as [| n IH]; intros cm lf tgt odd k C L odd' k' C' L' H; cbn [hrun2] in H.
  - injection H as <- <- <- <-. apply reaches_refl.
  - destruct (hstep_sound cm lf odd k C L) as [HN _].
    destruct (hstep cm lf odd k C L) as [o2 k2 C2 L2 | | c] eqn:EH; try discriminate.
    pose proof (IH _ _ _ _ _ _ _ _ _ _ _ H) as Z. rewrite <- reabs_ok in Z.
    exact (reaches_trans _ _ _ (HN _ _ _ _ eq_refl) Z).
Qed.

Definition gpu_part (B M : nat) (C : list Q) : list Q * list Q * list Q :=
  (firstn B C, firstn M (skipn B C), skipn (B + M) C).

Lemma gpu_part_ok : forall B M (C : list Q), firstn B C ++ firstn M (skipn B C) ++ skipn (B + M) C = C.
Proof.
  intros B M C. rewrite <- (firstn_skipn B C) at 4. f_equal.
  rewrite (Nat.add_comm B M), <- (skipn_skipn M B C). apply firstn_skipn.
Qed.

Fixpoint prun (p cm lf tgt tgt2 B M : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool) : hres :=
  match p with
  | O => HNext odd k C L
  | S p' =>
    if Nat.ltb k 2 then HStuck 11 else
    if Nat.eqb B 0 then HStuck 12 else
    let Base := firstn B C in
    let Mid := firstn M (skipn B C) in
    let Up := skipn (B + M) C in
    if Nat.leb (length C) (B + M) then
      (* the cut is inside the GPU stages: this period bounce by bounce *)
      match hrun2 (1 * 4 ^ length Base) cm lf tgt2 odd k C L with
      | HNext o2 k2 C2 L2 => prun p' cm lf tgt tgt2 B M o2 k2 C2 L2
      | res => res
      end
    else
      match sfold cm lf tgt (snd (feedL Mid (rep 1 (base_word odd Base)))) Up L with
      | UNext Up2 L2 =>
          prun p' cm lf tgt tgt2 B M (oddafter (1 * 4 ^ length Base) odd) (kafter (1 * 4 ^ length Base) odd k)
               (Base ++ fst (feedL Mid (rep 1 (base_word odd Base))) ++ Up2) L2
      | UHalt => HHalt
      | UStuck _ =>
          (* the disturbance went too deep for the stream: redo this period bounce by bounce *)
          match hrun2 (1 * 4 ^ length Base) cm lf tgt2 odd k C L with
          | HNext o2 k2 C2 L2 => prun p' cm lf tgt tgt2 B M o2 k2 C2 L2
          | res => res
          end
      end
  end.

Theorem prun_halt : forall p cm lf tgt tgt2 B M odd k C L,
  prun p cm lf tgt tgt2 B M odd k C L = HHalt -> halts (hconf odd k C L).
Proof.
  induction p as [| p IH]; intros cm lf tgt tgt2 B M odd k C L H; cbn [prun] in H; [discriminate |].
  destruct (Nat.ltb k 2) eqn:Ek; [discriminate |].
  apply Nat.ltb_ge in Ek.
  destruct (Nat.eqb B 0) eqn:EB; [discriminate |].
  apply Nat.eqb_neq in EB.
  destruct (Nat.leb (length C) (B + M)) eqn:El.
  - destruct (hrun2 (1 * 4 ^ length (firstn B C)) cm lf tgt2 odd k C L) as [o2 k2 C2 L2 | | c] eqn:EH;
      try discriminate.
    + exact (reaches_halts _ _ (hrun2_reaches _ _ _ _ _ _ _ _ _ _ _ _ EH) (IH _ _ _ _ _ _ _ _ _ _ H)).
    + exact (hrun2_halt _ _ _ _ _ _ _ _ EH).
  - apply Nat.leb_gt in El.
    assert (HBase : firstn B C <> []).
    { intro Z. apply (f_equal (@length Q)) in Z. rewrite length_firstn in Z. simpl in Z. lia. }
    assert (HUp : skipn (B + M) C <> []).
    { intro Z. apply (f_equal (@length Q)) in Z. rewrite length_skipn in Z. simpl in Z. lia. }
    rewrite <- (gpu_part_ok B M C).
    destruct (sfold cm lf tgt (snd (feedL (firstn M (skipn B C)) (rep 1 (base_word odd (firstn B C)))))
                    (skipn (B + M) C) L) as [Up2 L2 | | c] eqn:ES.
    + pose proof (engine_stream_next 1 cm lf tgt odd k (firstn B C) (firstn M (skipn B C)) (skipn (B + M) C) L
                    Up2 L2 Ek HBase HUp ES) as R.
      exact (reaches_halts _ _ R (IH _ _ _ _ _ _ _ _ _ _ H)).
    + exact (engine_stream_halt 1 cm lf tgt odd k (firstn B C) (firstn M (skipn B C)) (skipn (B + M) C) L
               Ek HBase HUp ES).
    + rewrite gpu_part_ok.
      destruct (hrun2 (1 * 4 ^ length (firstn B C)) cm lf tgt2 odd k C L) as [o2 k2 C2 L2 | | c2] eqn:EH;
        try discriminate.
      * exact (reaches_halts _ _ (hrun2_reaches _ _ _ _ _ _ _ _ _ _ _ _ EH) (IH _ _ _ _ _ _ _ _ _ _ H)).
      * exact (hrun2_halt _ _ _ _ _ _ _ _ EH).
Qed.

(* the same run, counting the periods and the periods that needed the fallback *)
Fixpoint prun_count (p cm lf tgt tgt2 B M : nat) (odd : bool) (k : nat) (C : list Q) (L : list bool)
                    (done fb : nat) : nat * nat * hres :=
  match p with
  | O => (done, fb, HNext odd k C L)
  | S p' =>
    if Nat.ltb k 2 then (done, fb, HStuck 11) else
    if Nat.eqb B 0 then (done, fb, HStuck 12) else
    let Base := firstn B C in
    let Mid := firstn M (skipn B C) in
    let Up := skipn (B + M) C in
    if Nat.leb (length C) (B + M) then
      match hrun2 (1 * 4 ^ length Base) cm lf tgt2 odd k C L with
      | HNext o2 k2 C2 L2 => prun_count p' cm lf tgt tgt2 B M o2 k2 C2 L2 (S done) (S fb)
      | res => (S done, S fb, res)
      end
    else
      match sfold cm lf tgt (snd (feedL Mid (rep 1 (base_word odd Base)))) Up L with
      | UNext Up2 L2 =>
          prun_count p' cm lf tgt tgt2 B M (oddafter (1 * 4 ^ length Base) odd) (kafter (1 * 4 ^ length Base) odd k)
               (Base ++ fst (feedL Mid (rep 1 (base_word odd Base))) ++ Up2) L2 (S done) fb
      | UHalt => (S done, fb, HHalt)
      | UStuck _ =>
          match hrun2 (1 * 4 ^ length Base) cm lf tgt2 odd k C L with
          | HNext o2 k2 C2 L2 => prun_count p' cm lf tgt tgt2 B M o2 k2 C2 L2 (S done) (S fb)
          | res => (S done, S fb, res)
          end
      end
  end.
