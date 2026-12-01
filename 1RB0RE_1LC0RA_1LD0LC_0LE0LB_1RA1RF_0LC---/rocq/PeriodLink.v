(* Layer 5, linked to the machine: the GPU's period-level computation gives machine configurations.

   abstract_run: if no signal reaches the last abstract pair during n bounces, the checker's n
   abstract sweeps take the machine from hconf odd k C L to the configuration whose pair states are
   the stage model's after n bounces (Period.bounces), with the wall grown accordingly.

   engine_step: with C split as Low (the B lowest stages) and High, m periods of 4^B bounces
   take the machine to Low unchanged and High fed m times with the one word Low passes up per
   period. That is the engine's computation (base word reused every period, upper stages fed with
   it), and it is now a statement about the machine. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From BB6 Require Import TM Reach Counter Wall Sweep Hybrid Period.

Fixpoint kafter (n : nat) (odd : bool) (k : nat) : nat :=
  match n with O => k | S n' => kafter n' (negb odd) (kwall odd k) end.

Fixpoint oddafter (n : nat) (odd : bool) : bool :=
  match n with O => odd | S n' => oddafter n' (negb odd) end.

Lemma kwall_ge : forall odd k, k <= kwall odd k.
Proof. destruct odd; simpl; lia. Qed.

Lemma new_states_length : forall P s, length (new_states s P) = length P.
Proof. induction P as [| q P IH]; intros s; [reflexivity |]. unfold new_states in *. simpl. f_equal. apply IH. Qed.

Lemma removelast_new_states : forall C s, C <> [] -> removelast (new_states s C) = new_states s (removelast C).
Proof.
  intros C s HC. rewrite (app_removelast_last Q0 HC) at 1.
  rewrite new_states_app, removelast_last. reflexivity.
Qed.

Theorem abstract_run : forall n odd k C L,
  2 <= k -> C <> [] ->
  snd (bounces (removelast C) (inp odd n)) = [] ->
  reaches (hconf odd k C L) (hconf (oddafter n odd) (kafter n odd k) (fst (bounces C (inp odd n))) L).
Proof.
  induction n as [| n IH]; intros odd k C L Hk HC H; [apply reaches_refl |].
  cbn [inp bounces] in H |- *.
  destruct (snd (upd (inj odd) (removelast C))) eqn:Es; try discriminate H.
  assert (HS : sig_after (inj odd) (removelast C) = SN) by exact Es.
  pose proof (abstract_sound odd k C L Hk HC HS) as R1.
  assert (HC1 : new_states (inj odd) C <> []).
  { intro Z. apply (f_equal (@length Q)) in Z. rewrite new_states_length in Z. destruct C; [congruence | discriminate]. }
  assert (H1 : snd (bounces (removelast (new_states (inj odd) C)) (inp (negb odd) n)) = []).
  { rewrite removelast_new_states by exact HC. exact H. }
  pose proof (IH (negb odd) (kwall odd k) (new_states (inj odd) C) L
                 (Nat.le_trans _ _ _ Hk (kwall_ge odd k)) HC1 H1) as R2.
  exact (reaches_trans _ _ _ R1 R2).
Qed.

Theorem engine_step : forall m odd k Low High L,
  2 <= k -> Low <> [] ->
  snd (bounces (removelast (Low ++ High)) (inp odd (m * 4 ^ length Low))) = [] ->
  reaches (hconf odd k (Low ++ High) L)
          (hconf (oddafter (m * 4 ^ length Low) odd) (kafter (m * 4 ^ length Low) odd k)
                 (Low ++ fst (feedL High (rep m (snd (feedL Low (inp odd (4 ^ length Low))))))) L).
Proof.
  intros m odd k Low High L Hk HL H.
  assert (HC : Low ++ High <> []) by (destruct Low; [congruence | discriminate]).
  pose proof (abstract_run _ odd k (Low ++ High) L Hk HC H) as R.
  rewrite engine_period in R by exact HL. exact R.
Qed.

(* sanity checks *)

(* the guide's count: from fresh stages (Q2), 3^k signals leave k stages per period (k = 8 here) *)
Example count_fresh_8 : length (snd (feedL (repeat Q2 8) (inp false (4 ^ 8)))) = 3 ^ 8.
Proof. vm_compute. reflexivity. Qed.

(* a period returns any low states, here five arbitrary ones, starting on an odd bounce *)
Example return_any : fst (feedL [Q3; Q0; Q1; Q2; Q3] (inp true (4 ^ 5))) = [Q3; Q0; Q1; Q2; Q3].
Proof. exact (period_return [Q3; Q0; Q1; Q2; Q3] true). Qed.
