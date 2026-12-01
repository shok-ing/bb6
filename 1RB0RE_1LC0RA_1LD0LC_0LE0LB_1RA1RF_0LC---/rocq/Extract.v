(* Extraction of the oracle checker (OracleRun.prunO, OracleHalt.prunS / uhaltN) to OCaml, for checker/driver.ml. *)
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From BB6 Require Import TM Counter Visits RealMachine OracleRun OracleHalt.
From BB6 Require Family30 Family33.
Set Extraction Output Directory "checker".
Extraction Language OCaml.
Extraction "oracle.ml" prunO prunS uhaltN self_rec first_rec low0 low1 real_L real_C Family30.C1 Family30.L1 Family33.C1 Family33.L1.
