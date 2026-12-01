(* Layer 5: why the engine may store only half of the base word (the folded level walk).

   The engine keeps the depth-B base word W(B) as a level walk (one bit per step: O0 = stay at 0,
   O1 = stay at 1, E = fall 1 -> 0, and a silent rise 0 -> 1 wherever the next event needs level 1;
   gpu/engine4.cu WalkWriter), stores only its first half T, reads the second half as the
   complement of T, and decodes events from consecutive bits, cyclically (walk_bits32: a step
   (b, b') is O0 for 00, O1 for 11, E for 10, nothing for 01). This file proves that is exact at
   every depth B >= 2:

     base_walk   wenc false W(B) = T ++ map negb T, and decoding T ++ map negb T cyclically gives W(B)

   The proof:
     walk_trace     the walk of what a stage emits is that stage's y-trace (its y before each
                    event that reads or changes y), up to one rise owed at either end
     etrace_flip    the same stage run with y flipped has the complemented trace
     A2             a summary with p = e = 1, applied twice, flips y
     fold_period    so a stage fed a word four times (its period) from a state with y = 0 emits a
                    walk T ++ map negb T: the second two copies are the first two with y flipped
     fold_parity    and that word's summary again has p = e = 1 (the counts of O1 and of E are odd)
     wdec_wenc      decoding consecutive bits gives the word back *)

From Stdlib Require Import List Bool Arith Lia Btauto.
Import ListNotations.
From BB6 Require Import TM Counter Wall Sweep Period Stream Tables.

(* ---------- the summary's p and e are parities ---------- *)

Fixpoint par (t : Sg) (u : list Sg) : bool :=
  match u with [] => false | s :: u' => xorb (sg_eqb s t) (par t u') end.

Lemma summ_pe : forall u, fst (fst (summ u)) = par SO1 u /\ snd (summ u) = par SE u.
Proof.
  induction u as [| s u [IH1 IH2]]; [split; reflexivity |].
  cbn [summ par]. destruct (summ u) as [[p c] e]. cbn [fst snd] in IH1, IH2. subst.
  destruct s; cbn; split; reflexivity.
Qed.

Lemma par_app : forall t u v, par t (u ++ v) = xorb (par t u) (par t v).
Proof. induction u as [| s u IH]; intros v; [reflexivity |]. cbn [app par]. rewrite IH, xorb_assoc. reflexivity. Qed.

(* ---------- flipping y ---------- *)

Definition flipy (q : Q) : Q := mkq (qx q) (negb (qy q)).

Lemma A2 : forall c q, apply3 (true, c, true) (apply3 (true, c, true) q) = flipy q.
Proof. intros c q. destruct c, q; reflexivity. Qed.

Lemma stage_flip : forall q s, fst (stage (flipy q) s) = flipy (fst (stage q s)).
Proof. intros q s. destruct q, s; reflexivity. Qed.

Lemma feed1_fst : forall q s u, fst (feed1 q (s :: u)) = fst (feed1 (fst (stage q s)) u).
Proof. reflexivity. Qed.

Lemma feed1_snd : forall q s u, snd (feed1 q (s :: u))
  = match snd (stage q s) with SN => snd (feed1 (fst (stage q s)) u) | _ => snd (stage q s) :: snd (feed1 (fst (stage q s)) u) end.
Proof. reflexivity. Qed.

(* ---------- the emitter's y-trace ---------- *)

Definition steps (q : Q) (s : Sg) : list bool :=
  match s with
  | SO0 => [qy q]
  | SO1 => if qx q then [qy q] else []
  | SE => if qx q then [qy q] else [qy q; negb (qy q)]
  | SN => []
  end.

Fixpoint etrace (q : Q) (u : list Sg) : list bool :=
  match u with [] => [] | s :: u' => steps q s ++ etrace (fst (stage q s)) u' end.

Lemma etrace_flip : forall u q, etrace (flipy q) u = map negb (etrace q u).
Proof.
  induction u as [| s u IH]; intros q; [reflexivity |].
  cbn [etrace]. rewrite stage_flip, IH, map_app. f_equal. destruct q, s; reflexivity.
Qed.

Lemma etrace_app : forall u v q, etrace q (u ++ v) = etrace q u ++ etrace (fst (feed1 q u)) v.
Proof.
  induction u as [| s u IH]; intros v q; [reflexivity |].
  cbn [app etrace]. rewrite IH, <- app_assoc. reflexivity.
Qed.

(* ---------- the level walk (the engine's encoding) ---------- *)

Definition need (s : Sg) : bool := match s with SO0 => false | _ => true end.
Definition lnext (l : bool) (o : Sg) : bool := match o with SN => l | SE => false | _ => l || need o end.
Definition wout (l : bool) (o : Sg) : list bool :=
  match o with SN => [] | _ => (if negb l && need o then [false] else []) ++ [l || need o] end.

Fixpoint wenc (l : bool) (w : list Sg) : list bool :=
  match w with [] => [] | s :: w' => wout l s ++ wenc (lnext l s) w' end.

Fixpoint wlvl (l : bool) (w : list Sg) : bool :=
  match w with [] => l | s :: w' => wlvl (lnext l s) w' end.

(* the rise the walk still owes when its level is 0 and the emitter's y is 1 *)
Definition owed (l : bool) (q : Q) : list bool := if negb l && qy q then [false] else [].

Lemma event_ok : forall q s l, implb l (qy q) = true ->
  owed l q ++ steps q s = wout l (snd (stage q s)) ++ owed (lnext l (snd (stage q s))) (fst (stage q s))
  /\ implb (lnext l (snd (stage q s))) (qy (fst (stage q s))) = true.
Proof. intros q s l. destruct q, s, l; cbn; intro H; try discriminate H; split; reflexivity. Qed.

Lemma wenc_out : forall l o rest,
  wenc l (match o with SN => rest | _ => o :: rest end) = wout l o ++ wenc (lnext l o) rest
  /\ wlvl l (match o with SN => rest | _ => o :: rest end) = wlvl (lnext l o) rest.
Proof. intros l o rest. destruct o; split; reflexivity. Qed.

Theorem walk_trace : forall u q l, implb l (qy q) = true ->
  owed l q ++ etrace q u = wenc l (snd (feed1 q u)) ++ owed (wlvl l (snd (feed1 q u))) (fst (feed1 q u))
  /\ implb (wlvl l (snd (feed1 q u))) (qy (fst (feed1 q u))) = true.
Proof.
  induction u as [| s u IH]; intros q l H.
  - cbn. rewrite app_nil_r. split; [reflexivity | exact H].
  - rewrite feed1_snd, feed1_fst.
    destruct (event_ok q s l H) as [E1 I1].
    destruct (IH (fst (stage q s)) (lnext l (snd (stage q s))) I1) as [E2 I2].
    destruct (wenc_out l (snd (stage q s)) (snd (feed1 (fst (stage q s)) u))) as [W1 W2].
    rewrite W1, W2. split; [| exact I2].
    cbn [etrace]. rewrite app_assoc, E1, <- app_assoc, E2, app_assoc. reflexivity.
Qed.

(* ---------- one period of a stage ---------- *)

Lemma apply3_twice : forall u q, fst (feed1 q (rep 2 u)) = apply3 (summ u) (apply3 (summ u) q).
Proof.
  intros u q. rewrite feed1_summ. change (rep 2 u) with (u ++ (u ++ [])). rewrite app_nil_r, summ_app, apply3_comp. reflexivity.
Qed.

Theorem fold_period : forall u c q0, summ u = (true, c, true) -> qy q0 = false ->
  wenc false (snd (feed1 q0 (rep 4 u))) = etrace q0 (rep 2 u) ++ map negb (etrace q0 (rep 2 u))
  /\ wlvl false (snd (feed1 q0 (rep 4 u))) = false.
Proof.
  intros u c q0 Hs Hy.
  destruct (walk_trace (rep 4 u) q0 false eq_refl) as [E I].
  rewrite feed1_rep4 in E, I. rewrite Hy in I.
  assert (Hl : wlvl false (snd (feed1 q0 (rep 4 u))) = false) by (destruct (wlvl false _); [discriminate I | reflexivity]).
  rewrite Hl in E. unfold owed in E. rewrite Hy in E. cbn [negb andb app] in E. rewrite app_nil_r in E.
  split; [| exact Hl].
  rewrite <- E. change 4%nat with (2 + 2)%nat. rewrite rep_add, etrace_app.
  rewrite apply3_twice, Hs, A2, etrace_flip. reflexivity.
Qed.

(* ---------- the parities, one level up ---------- *)

Fixpoint xpar (t : Sg) (q : Q) (u : list Sg) : bool :=
  match u with [] => false | s :: u' => xorb (andb (sg_eqb s t) (qx q)) (xpar t (fst (stage q s)) u') end.

Lemma xpar_comp : forall t u q q', qx q' = negb (qx q) -> xpar t q' u = xorb (par t u) (xpar t q u).
Proof.
  intros t. induction u as [| s u IH]; intros q q' H; [reflexivity |].
  cbn [xpar par]. rewrite (IH (fst (stage q s)) (fst (stage q' s))).
  - rewrite H. destruct (sg_eqb s t), (qx q); cbn; destruct (par t u), (xpar t (fst (stage q s)) u); reflexivity.
  - rewrite !stage_sig3. destruct s, q, q'; cbn in H |- *; try discriminate H; reflexivity.
Qed.

Lemma par_out_E : forall u q, xorb (par SE (snd (feed1 (flipy q) u))) (par SE (snd (feed1 q u))) = xpar SE q u.
Proof.
  induction u as [| s u IH]; intros q; [reflexivity |].
  rewrite !feed1_snd. rewrite stage_flip. cbn [xpar].
  rewrite <- IH.
  destruct q, s; cbn [stage fst snd flipy mkq qx qy negb sg_eqb andb];
    cbn [par sg_eqb]; destruct (par SE (snd (feed1 _ u))), (par SE (snd (feed1 _ u))); reflexivity.
Qed.

Lemma xorb_solve : forall a b c, xorb a b = c -> a = xorb c b.
Proof. intros a b c H. subst c. destruct a, b; reflexivity. Qed.

Lemma par_out_O1 : forall u q,
  xorb (par SO1 (snd (feed1 (flipy q) u))) (par SO1 (snd (feed1 q u))) = xorb (par SO0 u) (xpar SO1 q u).
Proof.
  induction u as [| s u IH]; intros q; [reflexivity |].
  rewrite !feed1_snd. rewrite stage_flip. cbn [xpar par].
  pose proof (xorb_solve _ _ _ (IH (fst (stage q s)))) as I.
  destruct q, s; cbn [stage fst snd flipy mkq qx qy negb sg_eqb andb par] in I |- *; try rewrite I; btauto.
Qed.

Lemma feed1_out_app : forall u v q, snd (feed1 q (u ++ v)) = snd (feed1 q u) ++ snd (feed1 (fst (feed1 q u)) v).
Proof. intros u v q. rewrite feed1_app. reflexivity. Qed.

Theorem fold_parity : forall u c q0, summ u = (true, c, true) ->
  exists c', summ (snd (feed1 q0 (rep 4 u))) = (true, c', true).
Proof.
  intros u c q0 Hs.
  destruct (summ_pe u) as [Hp He]. rewrite Hs in Hp, He. cbn in Hp, He.
  set (q1 := fst (feed1 q0 u)).
  assert (Hq1 : qx q1 = negb (qx q0)) by (unfold q1; rewrite feed1_summ, Hs; destruct c, q0; reflexivity).
  assert (Hq2 : fst (feed1 q1 u) = flipy q0)
    by (unfold q1; rewrite !feed1_summ, Hs, A2; reflexivity).
  assert (Hq3 : fst (feed1 (flipy q0) u) = flipy q1)
    by (unfold q1; rewrite !feed1_summ, Hs; destruct c, q0; reflexivity).
  change (rep 4 u) with (u ++ (u ++ (u ++ (u ++ [])))). rewrite app_nil_r.
  rewrite !feed1_out_app. fold q1. rewrite Hq2, Hq3.
  set (o0 := snd (feed1 q0 u)). set (o1 := snd (feed1 q1 u)).
  set (o2 := snd (feed1 (flipy q0) u)). set (o3 := snd (feed1 (flipy q1) u)).
  destruct (summ_pe (o0 ++ o1 ++ o2 ++ o3)) as [P1 P2].
  exists (snd (fst (summ (o0 ++ o1 ++ o2 ++ o3)))).
  destruct (summ (o0 ++ o1 ++ o2 ++ o3)) as [[p c'] e]. cbn [fst snd] in P1, P2 |- *.
  rewrite P1, P2, !par_app.
  pose proof (par_out_E u q0) as E0. pose proof (par_out_E u q1) as E1.
  pose proof (par_out_O1 u q0) as O0. pose proof (par_out_O1 u q1) as O1.
  rewrite (xpar_comp SE u q0 q1 Hq1), <- He in E1. rewrite (xpar_comp SO1 u q0 q1 Hq1), <- Hp in O1.
  fold o0 o1 o2 o3 in E0, E1, O0, O1.
  rewrite (xorb_solve _ _ _ E0), (xorb_solve _ _ _ E1), (xorb_solve _ _ _ O0), (xorb_solve _ _ _ O1).
  f_equal; [f_equal |]; btauto.
Qed.

(* ---------- decoding ---------- *)

Definition code_of (b b' : bool) : option Sg :=
  match b, b' with false, false => Some SO0 | true, true => Some SO1 | true, false => Some SE | false, true => None end.

(* events from consecutive bits; nxt is the bit after the last one (the walk is read cyclically) *)
Fixpoint wdec (bs : list bool) (nxt : bool) : list Sg :=
  match bs with
  | [] => []
  | b :: bs' =>
      let n := match bs' with [] => nxt | b2 :: _ => b2 end in
      match code_of b n with Some s => s :: wdec bs' nxt | None => wdec bs' nxt end
  end.

Lemma wdec_app : forall bs1 bs2 nxt, wdec (bs1 ++ bs2) nxt = wdec bs1 (List.hd nxt bs2) ++ wdec bs2 nxt.
Proof.
  induction bs1 as [| b bs1 IH]; intros bs2 nxt; [reflexivity |].
  cbn [app wdec]. rewrite IH.
  destruct bs1 as [| b1 bs1']; cbn [app List.hd].
  - destruct bs2 as [| b2 bs2']; cbn [List.hd]; destruct (code_of b _); reflexivity.
  - destruct (code_of b b1); reflexivity.
Qed.

(* the walk's first bit is the level it starts from *)
Lemma wenc_hd : forall l s w nxt, s <> SN -> List.hd nxt (wenc l (s :: w)) = l.
Proof. intros l s w nxt H. cbn [wenc]. destruct s, l; try reflexivity; congruence. Qed.

(* no O0 while the walk is at level 1 (true of everything a stage emits from a valid start) *)
Fixpoint valid (l : bool) (w : list Sg) : Prop :=
  match w with [] => True | s :: w' => s <> SN /\ (s = SO0 -> l = false) /\ valid (lnext l s) w' end.

Theorem wdec_wenc : forall w l, valid l w -> wdec (wenc l w) (wlvl l w) = w.
Proof.
  induction w as [| s w IH]; intros l HV; [reflexivity |]. destruct HV as [Hs [H0 Hv]].
  cbn [wenc wlvl]. rewrite wdec_app, IH by exact Hv.
  assert (Hn : List.hd (wlvl (lnext l s) w) (wenc (lnext l s) w) = lnext l s).
  { destruct w as [| s2 w2]; [reflexivity | apply wenc_hd; exact (proj1 Hv)]. }
  rewrite Hn.
  destruct s, l; cbn; try (specialize (H0 eq_refl); discriminate H0); try congruence; reflexivity.
Qed.

Lemma valid_out : forall u q l, implb l (qy q) = true -> valid l (snd (feed1 q u)).
Proof.
  induction u as [| s u IH]; intros q l H; [exact I |].
  rewrite feed1_snd.
  destruct (event_ok q s l H) as [_ I1].
  pose proof (IH (fst (stage q s)) (lnext l (snd (stage q s))) I1) as V.
  destruct q, s, l; cbn in H, I1, V |- *; try discriminate H;
    first [exact V | (split; [discriminate | split; [intro Z; first [discriminate Z | reflexivity] | exact V]])].
Qed.


(* ---------- the base words ---------- *)

(* the base stages at the anchor (bounce 348): stage 0 = Q3, the others fresh *)
Definition anchor (B : nat) : list Q := Q3 :: repeat Q2 (B - 1).

Lemma anchor_S : forall B, (1 <= B)%nat -> anchor (S B) = anchor B ++ [Q2].
Proof.
  intros B HB. unfold anchor. replace (S B - 1)%nat with ((B - 1) + 1)%nat by lia.
  rewrite repeat_app. reflexivity.
Qed.

(* the base word one level up is the top stage's output over four copies *)
Lemma base_word_S : forall B, (1 <= B)%nat ->
  base_word true (anchor (S B)) = snd (feed1 Q2 (rep 4 (base_word true (anchor B)))).
Proof.
  intros B HB. unfold base_word. rewrite anchor_S by exact HB.
  rewrite feedL_app_stages, length_app. cbn [length]. rewrite Nat.add_1_r, Nat.pow_succ_r'.
  rewrite period_output by discriminate. reflexivity.
Qed.

Theorem base_summ : forall B, (1 <= B)%nat -> exists c, summ (base_word true (anchor B)) = (true, c, true).
Proof.
  induction B as [| B IH]; intros HB; [lia |].
  destruct B as [| B'].
  - exists (snd (fst (summ (base_word true (anchor 1))))). vm_compute. reflexivity.
  - rewrite base_word_S by lia. destruct (IH ltac:(lia)) as [c Hc]. exact (fold_parity _ c Q2 Hc).
Qed.

(* what the engine relies on: the walk of W(B) is T ++ (complement of T), so storing T is
   enough, and decoding consecutive bits of T ++ map negb T, read cyclically (the bit after the
   last is the first), gives W(B) back *)
Theorem base_walk : forall B, (2 <= B)%nat -> exists T,
  wenc false (base_word true (anchor B)) = T ++ map negb T
  /\ wdec (T ++ map negb T) (List.hd false (T ++ map negb T)) = base_word true (anchor B).
Proof.
  intros B HB. destruct B as [| [| B']]; [lia | lia |].
  rewrite base_word_S by lia.
  destruct (base_summ (S B') ltac:(lia)) as [c Hc].
  set (W := snd (feed1 Q2 (rep 4 (base_word true (anchor (S B')))))).
  destruct (fold_period _ c Q2 Hc eq_refl) as [E Hl]. fold W in E, Hl.
  exists (etrace Q2 (rep 2 (base_word true (anchor (S B'))))).
  split; [exact E |].
  assert (HV : valid false W) by (apply valid_out; reflexivity).
  assert (Hh : List.hd false (wenc false W) = false).
  { destruct W as [| s w] eqn:EW; [reflexivity |]. apply wenc_hd. exact (proj1 HV). }
  rewrite <- E, Hh. rewrite <- Hl at 2. apply wdec_wenc. exact HV.
Qed.
