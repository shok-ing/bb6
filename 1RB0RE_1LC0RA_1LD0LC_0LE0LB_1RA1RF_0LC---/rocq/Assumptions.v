(* The main theorems and their assumptions. Each should print "Closed under the global context". *)
From BB6 Require Import OracleHalt RealCount Period Tables Fold.

(* If every GPU record's claim about the pair model holds, and the checker run on the records reaches
   a halting bounce, the machine halts from the blank tape after exactly 773,919 + acc + m steps. *)
Print Assumptions machine_halts_oracle.
(* The same for the bounce-by-bounce engine model, without records. *)
Print Assumptions machine_halts_at_if_engine.
(* A period of 4^B bounces returns the lowest B stages and feeds the stages above the same word. *)
Print Assumptions engine_period.
(* The table stages: stage B+k is back after 4^(k+1) periods. *)
Print Assumptions level_return.
(* The stored half of the base word determines the whole word. *)
Print Assumptions base_walk.
