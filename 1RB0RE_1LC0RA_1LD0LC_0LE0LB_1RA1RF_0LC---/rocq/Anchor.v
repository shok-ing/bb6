(* Anchor: the configuration at bounce 348 (step 768,762), as stated in the guide.

   From the blank tape, after 768,762 steps the machine is in state E on the leftmost cell it
   has visited, and the tape from the head is 0 b^3 a^2 (a b)^164 T0, where T0 is the
   199-cell tail below (taken from the literal simulator, research/literal.py). Checked here by
   computation in the Rocq kernel's virtual machine. *)

From Stdlib Require Import List NArith.
Import ListNotations.
From BB6 Require Import TM.

Definition T0 : list bool := [false; true; false; true; false; true; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; true; false; true; false; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; true; false; false; true; false; false; true].

Definition anchor_tape : list bool :=
  [false] ++ rep 3 b ++ rep 2 a ++ rep 164 (a ++ b) ++ T0.

Lemma anchor_view :
  option_map view (run 768762%N blank) = Some (E, [], strip anchor_tape).
Proof. vm_compute. reflexivity. Qed.

