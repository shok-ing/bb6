(* Layer 5: the mathematics behind the GPU engine's period-level algorithm.

   The engine does not run the stage model bounce by bounce. It keeps one word per period: the
   signals the lowest B stages pass upward during 4^B bounces, and feeds the stages above with it,
   period after period. It processes 32 events at once with bit masks, and it summarizes the effect
   of a stretch of events on a stage by 3 bits. This file proves the facts that make that correct:

     bounces_feedL     running the stage model one bounce at a time (what the machine does, and
                       what the checker's sweeps do) gives the same states and the same escaping
                       signals as feeding the whole input word through the stages one stage at a
                       time (what the engine does)
     feed1_summ        the effect of any word on one stage is the affine map given by 3 bits
                       (p, q, e): x' = x + p, y' = y + q + x e (mod 2); summ_app: summaries compose
     pow4              every such map applied four times is the identity
     period_return     for any depth k and any states of the k lowest stages, after 4^k bounces
                       (inputs E, O0 alternating, either parity first) the stages are back where
                       they started (the guide checked this for k <= 16; here it is for all k)
     period_output     so every period passes the same word upward: n periods pass it n times
     bitslice_ok       the engine's bit formulas for one stage on 32 events are the stage rule *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Counter Wall Sweep.

(* ---------- feeding words through stages ---------- *)

(* one stage fed a word; signals it absorbs produce no output *)
Fixpoint feed1 (q : Q) (u : list Sg) : Q * list Sg :=
  match u with
  | [] => (q, [])
  | s :: u' =>
      let q1 := fst (stage q s) in
      let o := snd (stage q s) in
      let r := feed1 q1 u' in
      (fst r, match o with SN => snd r | _ => o :: snd r end)
  end.

(* a list of stages, lowest first: each stage's output is the next one's input *)
Fixpoint feedL (P : list Q) (u : list Sg) : list Q * list Sg :=
  match P with
  | [] => ([], u)
  | q :: P' =>
      let r1 := feed1 q u in
      let r2 := feedL P' (snd r1) in
      (fst r1 :: fst r2, snd r2)
  end.

(* the machine's order: one input at a time through all stages (Sweep.upd is one bounce) *)
Fixpoint bounces (P : list Q) (u : list Sg) : list Q * list Sg :=
  match u with
  | [] => (P, [])
  | s :: u' =>
      let r := upd s P in
      let r2 := bounces (fst r) u' in
      (fst r2, match snd r with SN => snd r2 | o => o :: snd r2 end)
  end.

Lemma upd_SN : forall P, upd SN P = (P, SN).
Proof.
  induction P as [| q P IH]; [reflexivity |].
  simpl. rewrite IH. reflexivity.
Qed.

Lemma bounces_cascade : forall u q P,
  bounces (q :: P) u =
    (fst (feed1 q u) :: fst (bounces P (snd (feed1 q u))), snd (bounces P (snd (feed1 q u)))).
Proof.
  induction u as [| s u IH]; intros q P; [reflexivity |].
  cbn [bounces feed1]. simpl upd.
  destruct (stage q s) as [q1 o] eqn:ES. simpl fst. simpl snd.
  rewrite IH.
  destruct o.
  - simpl. destruct (upd SE P) as [P1 o'] eqn:EU. simpl.
    destruct o'; reflexivity.
  - simpl. destruct (upd SO0 P) as [P1 o'] eqn:EU. simpl.
    destruct o'; reflexivity.
  - simpl. destruct (upd SO1 P) as [P1 o'] eqn:EU. simpl.
    destruct o'; reflexivity.
  - rewrite upd_SN. reflexivity.
Qed.

Definition noSN (u : list Sg) : Prop := Forall (fun s => s <> SN) u.

Lemma feed1_noSN : forall u q, noSN (snd (feed1 q u)).
Proof.
  induction u as [| s u IH]; intros q; simpl; [constructor |].
  destruct (snd (stage q s)) eqn:E; try (constructor; [discriminate | apply IH]). apply IH.
Qed.

Lemma bounces_nil : forall u, noSN u -> bounces [] u = ([], u).
Proof.
  induction u as [| s u IH]; intros H; [reflexivity |].
  inversion H as [| s' u' Hs Hu]; subst. simpl. rewrite (IH Hu). simpl.
  destruct s; [reflexivity | reflexivity | reflexivity | contradiction].
Qed.

Theorem bounces_feedL : forall P u, noSN u -> bounces P u = feedL P u.
Proof.
  induction P as [| q P IH]; intros u H.
  - exact (bounces_nil u H).
  - rewrite bounces_cascade. simpl. rewrite (IH _ (feed1_noSN u q)). reflexivity.
Qed.

(* ---------- concatenation ---------- *)

Lemma feed1_app : forall u v q,
  feed1 q (u ++ v) = (fst (feed1 (fst (feed1 q u)) v), snd (feed1 q u) ++ snd (feed1 (fst (feed1 q u)) v)).
Proof.
  induction u as [| s u IH]; intros v q; [simpl; destruct (feed1 q v); reflexivity |].
  simpl. rewrite IH. destruct (snd (stage q s)); reflexivity.
Qed.

Lemma feedL_app_word : forall P u v,
  feedL P (u ++ v) = (fst (feedL (fst (feedL P u)) v), snd (feedL P u) ++ snd (feedL (fst (feedL P u)) v)).
Proof.
  induction P as [| q P IH]; intros u v; [reflexivity |].
  simpl. rewrite feed1_app. simpl. rewrite IH. reflexivity.
Qed.

Lemma feedL_app_stages : forall P1 P2 u,
  feedL (P1 ++ P2) u = (fst (feedL P1 u) ++ fst (feedL P2 (snd (feedL P1 u))), snd (feedL P2 (snd (feedL P1 u)))).
Proof.
  induction P1 as [| q P1 IH]; intros P2 u; [simpl; destruct (feedL P2 u); reflexivity |].
  simpl. rewrite IH. reflexivity.
Qed.

(* ---------- the 3-bit summary of a word's effect on one stage ---------- *)

Definition qx (q : Q) : bool := match q with Q2 | Q3 => true | _ => false end.
Definition qy (q : Q) : bool := match q with Q1 | Q3 => true | _ => false end.
Definition mkq (x y : bool) : Q :=
  match x, y with false, false => Q0 | false, true => Q1 | true, false => Q2 | true, true => Q3 end.

Definition summ3 : Type := (bool * bool * bool)%type.

(* (p, c, e) acts as x' = x + p, y' = y + c + x e (mod 2) *)
Definition apply3 (a : summ3) (q : Q) : Q :=
  let '(p, c, e) := a in mkq (xorb (qx q) p) (xorb (xorb (qy q) c) (andb (qx q) e)).

(* first a, then b *)
Definition comp3 (a b : summ3) : summ3 :=
  let '(p1, c1, e1) := a in
  let '(p2, c2, e2) := b in
  (xorb p1 p2, xorb (xorb c1 c2) (andb p1 e2), xorb e1 e2).

Definition id3 : summ3 := (false, false, false).

Definition sig3 (s : Sg) : summ3 :=
  match s with SE => (false, false, true) | SO1 => (true, false, false) | _ => id3 end.

Fixpoint summ (u : list Sg) : summ3 :=
  match u with [] => id3 | s :: u' => comp3 (sig3 s) (summ u') end.

Lemma apply3_comp : forall a b q, apply3 (comp3 a b) q = apply3 b (apply3 a q).
Proof. intros [[p1 c1] e1] [[p2 c2] e2] q; destruct p1, c1, e1, p2, c2, e2, q; reflexivity. Qed.

Lemma apply3_id : forall q, apply3 id3 q = q.
Proof. destruct q; reflexivity. Qed.

Lemma stage_sig3 : forall q s, fst (stage q s) = apply3 (sig3 s) q.
Proof. destruct q, s; reflexivity. Qed.

Theorem feed1_summ : forall u q, fst (feed1 q u) = apply3 (summ u) q.
Proof.
  induction u as [| s u IH]; intros q; simpl.
  - symmetry. apply apply3_id.
  - rewrite IH, apply3_comp, stage_sig3. reflexivity.
Qed.

Lemma comp3_assoc : forall a b c, comp3 a (comp3 b c) = comp3 (comp3 a b) c.
Proof.
  intros [[p1 c1] e1] [[p2 c2] e2] [[p3 c3] e3].
  destruct p1, c1, e1, p2, c2, e2, p3, c3, e3; reflexivity.
Qed.

Lemma comp3_id_l : forall a, comp3 id3 a = a.
Proof. intros [[p c] e]; destruct p, c, e; reflexivity. Qed.

Lemma comp3_id_r : forall a, comp3 a id3 = a.
Proof. intros [[p c] e]; destruct p, c, e; reflexivity. Qed.

Theorem summ_app : forall u v, summ (u ++ v) = comp3 (summ u) (summ v).
Proof.
  induction u as [| s u IH]; intros v; simpl.
  - symmetry. apply comp3_id_l.
  - rewrite IH. apply comp3_assoc.
Qed.

(* every summary applied four times is the identity *)
Theorem pow4 : forall a, comp3 a (comp3 a (comp3 a (comp3 a id3))) = id3.
Proof. intros [[p c] e]; destruct p, c, e; reflexivity. Qed.

Lemma summ_rep : forall n u, summ (rep n u) = match n with O => id3 | _ => comp3 (summ u) (summ (rep (pred n) u)) end.
Proof. intros [| n] u; [reflexivity |]. simpl. apply summ_app. Qed.

Theorem feed1_rep4 : forall u q, fst (feed1 q (rep 4 u)) = q.
Proof.
  intros u q. rewrite feed1_summ.
  rewrite (summ_rep 4), (summ_rep 3), (summ_rep 2), (summ_rep 1), (summ_rep 0). cbn [pred].
  rewrite pow4. apply apply3_id.
Qed.

(* ---------- the period theorem ---------- *)

(* the inputs of n bounces, the first with parity odd: O0 for odd, E for even *)
Fixpoint inp (odd : bool) (n : nat) : list Sg :=
  match n with O => [] | S n' => inj odd :: inp (negb odd) n' end.

Lemma inp_app : forall a b odd, inp odd (a + b) = inp odd a ++ inp (if Nat.even a then odd else negb odd) b.
Proof.
  induction a as [| a IH]; intros b odd; [reflexivity |].
  change (inp odd (S a + b)) with (inj odd :: inp (negb odd) (a + b)).
  change (inp odd (S a)) with (inj odd :: inp (negb odd) a).
  rewrite IH.
  assert (Hp : (if Nat.even (S a) then odd else negb odd) = (if Nat.even a then negb odd else negb (negb odd))).
  { rewrite Nat.even_succ, <- Nat.negb_even. destruct (Nat.even a); simpl; [reflexivity | rewrite negb_involutive; reflexivity]. }
  rewrite Hp. reflexivity.
Qed.

Lemma inp_rep : forall n m odd, Nat.even m = true -> inp odd (n * m) = rep n (inp odd m).
Proof.
  induction n as [| n IH]; intros m odd Hm; [reflexivity |].
  change (S n * m) with (m + n * m). rewrite inp_app, Hm, IH by exact Hm. reflexivity.
Qed.

Lemma inp_noSN : forall n odd, noSN (inp odd n).
Proof.
  induction n as [| n IH]; intros odd; simpl; constructor; [destruct odd; discriminate | apply IH].
Qed.

Lemma even_pow4 : forall n, Nat.even (4 ^ S n) = true.
Proof. intros n. rewrite Nat.pow_succ_r', Nat.even_mul. reflexivity. Qed.

Lemma feedL_nil : forall P, feedL P [] = (P, []).
Proof. induction P as [| q P IH]; [reflexivity | simpl; rewrite IH; reflexivity]. Qed.

Lemma feedL_rep : forall n P w, fst (feedL P w) = P -> feedL P (rep n w) = (P, rep n (snd (feedL P w))).
Proof.
  induction n as [| n IH]; intros P w H; simpl.
  - apply feedL_nil.
  - rewrite feedL_app_word, H, (IH P w H). simpl. reflexivity.
Qed.

Theorem period_return : forall L odd, fst (feedL L (inp odd (4 ^ length L))) = L.
Proof.
  induction L as [| q L IH] using rev_ind; intros odd; [reflexivity |].
  rewrite feedL_app_stages, length_app. simpl length. rewrite Nat.add_1_r.
  destruct L as [| q0 L0].
  - simpl. destruct q, odd; reflexivity.
  - set (n := length (q0 :: L0)) in *.
    assert (Hn : n = S (length L0)) by reflexivity.
    assert (E4 : 4 ^ S n = 4 * 4 ^ n) by apply Nat.pow_succ_r'.
    rewrite E4, (inp_rep 4 (4 ^ n) odd) by (rewrite Hn; apply even_pow4).
    rewrite (feedL_rep 4 _ _ (IH odd)). cbn [fst snd feedL]. rewrite feed1_rep4. reflexivity.
Qed.

(* so every period passes the same word upward *)
Theorem period_output : forall L odd m, L <> [] ->
  feedL L (inp odd (m * 4 ^ length L)) = (L, rep m (snd (feedL L (inp odd (4 ^ length L))))).
Proof.
  intros L odd m HL. destruct L as [| q L]; [congruence |].
  rewrite inp_rep by apply even_pow4. apply feedL_rep. apply period_return.
Qed.

(* the engine's scheme: n periods of the low stages Low, bounce by bounce, leave Low where it was
   and feed the stages above with the same word n times *)
Theorem engine_period : forall Low High odd m, Low <> [] ->
  bounces (Low ++ High) (inp odd (m * 4 ^ length Low))
  = (Low ++ fst (feedL High (rep m (snd (feedL Low (inp odd (4 ^ length Low)))))),
     snd (feedL High (rep m (snd (feedL Low (inp odd (4 ^ length Low))))))).
Proof.
  intros Low High odd m HL.
  rewrite bounces_feedL by apply inp_noSN.
  rewrite feedL_app_stages, period_output by exact HL. reflexivity.
Qed.

(* ---------- the bit-sliced stage ---------- *)

(* one event as three masks at one position (at most one set; none set = an empty slot) *)
Definition masks (s : Sg) : bool * bool * bool :=
  match s with SE => (true, false, false) | SO1 => (false, true, false) | SO0 => (false, false, true) | SN => (false, false, false) end.

(* the engine's formulas, with (x, y) the stage state before the event *)
Definition bs_out (x y mE mO1 mO0 : bool) : bool * bool * bool :=
  let pass := mO0 || (mO1 && x) in (mE && (negb x || y), pass && y, pass && negb y).
Definition bs_next (x y mE mO1 mO0 : bool) : bool * bool := (xorb x mO1, xorb y (mE && x)).

Theorem bitslice_ok : forall q s,
  let '(mE, mO1, mO0) := masks s in
  bs_out (qx q) (qy q) mE mO1 mO0 = masks (snd (stage q s))
  /\ mkq (fst (bs_next (qx q) (qy q) mE mO1 mO0)) (snd (bs_next (qx q) (qy q) mE mO1 mO0)) = fst (stage q s).
Proof. destruct q, s; split; reflexivity. Qed.

(* the engine keeps a fixed slot per event, padding absorbed ones with "none" (SN); dropping the
   empty slots gives feed1 *)
Fixpoint feed_slots (q : Q) (u : list Sg) : Q * list Sg :=
  match u with
  | [] => (q, [])
  | s :: u' => let r := feed_slots (fst (stage q s)) u' in (fst r, snd (stage q s) :: snd r)
  end.

Definition drop_empty (u : list Sg) : list Sg := filter (fun s => negb (sg_eqb s SN)) u.

Theorem feed_slots_ok : forall u q,
  fst (feed_slots q u) = fst (feed1 q (drop_empty u)) /\ drop_empty (snd (feed_slots q u)) = snd (feed1 q (drop_empty u)).
Proof.
  induction u as [| s u IH]; intros q; [split; reflexivity |].
  pose proof (IH (fst (stage q s))) as [H1 H2].
  pose proof (IH q) as [H3 H4].
  clear IH.
  destruct s, q; simpl in *; split; try assumption; congruence.
Qed.
