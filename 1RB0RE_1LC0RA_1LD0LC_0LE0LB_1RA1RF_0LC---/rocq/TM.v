(* The machine 1RB0RE_1LC0RA_1LD0LC_0LE0LB_1RA1RF_0LC--- and its semantics.

   A configuration is a zipper: the state, the cells left of the head (nearest first), the
   symbol under the head, and the cells right of the head (nearest first). Cells beyond the
   ends of the lists are blank (false). *)

From Stdlib Require Import List Bool PArith NArith.
Import ListNotations.

Inductive St := A | B | C | D | E | F.
Inductive Dir := L | R.

(* delta s x = Some (write, move, next), or None for the halting transition (F, 1). *)
Definition delta (s : St) (x : bool) : option (bool * Dir * St) :=
  match s, x with
  | A, false => Some (true,  R, B) | A, true => Some (false, R, E)
  | B, false => Some (true,  L, C) | B, true => Some (false, R, A)
  | C, false => Some (true,  L, D) | C, true => Some (false, L, C)
  | D, false => Some (false, L, E) | D, true => Some (false, L, B)
  | E, false => Some (true,  R, A) | E, true => Some (true,  R, F)
  | F, false => Some (false, L, C) | F, true => None
  end.

Record Conf := mk { st : St; lt : list bool; hd : bool; rt : list bool }.

Definition pop (l : list bool) : bool * list bool :=
  match l with [] => (false, []) | x :: l' => (x, l') end.

(* One step, or None if the machine halts here. *)
Definition step (c : Conf) : option Conf :=
  match delta (st c) (hd c) with
  | None => None
  | Some (w, L, s') => let (h, l') := pop (lt c) in Some (mk s' l' h (w :: rt c))
  | Some (w, R, s') => let (h, r') := pop (rt c) in Some (mk s' (w :: lt c) h r')
  end.

(* run n c = Some c' if the machine makes n steps from c without halting, else None. *)
Fixpoint run_pos (p : positive) (c : Conf) : option Conf :=
  match p with
  | xH => step c
  | xO q => match run_pos q c with Some c' => run_pos q c' | None => None end
  | xI q => match step c with
            | Some c1 => match run_pos q c1 with Some c2 => run_pos q c2 | None => None end
            | None => None
            end
  end.

Definition run (n : N) (c : Conf) : option Conf :=
  match n with N0 => Some c | Npos p => run_pos p c end.

Definition blank : Conf := mk A [] false [].

(* Tapes are compared up to trailing blanks. *)
Definition strip (l : list bool) : list bool :=
  fold_left (fun acc x => match acc, x with [], false => [] | _, _ => x :: acc end) (rev l) [].

(* What the right-hand reading of a configuration looks like: state, left part, and the
   cells from the head rightwards, each without trailing blanks. *)
Definition view (c : Conf) : St * list bool * list bool := (st c, strip (lt c), strip (hd c :: rt c)).

(* Blocks of the counter: a = 010 (bit 1), b = 011 (bit 0). *)
Definition a : list bool := [false; true; false].
Definition b : list bool := [false; true; true].

Fixpoint rep {X} (n : nat) (w : list X) : list X :=
  match n with 0 => [] | S k => w ++ rep k w end.
