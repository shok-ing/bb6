(* Driver for the extracted checker (oracle.ml, from Extract.v: OracleRun / OracleHalt).

   The checker (Oracle.prunS, Oracle.uhaltN) reads three kinds of record: the engine's (RGpu: n
   bounces of the low stages, trusted), a bounce it computes itself (RSelf), and a move of the
   boundary between the GPU's stages and the CPU's (RPart). This driver decides which records to
   give it, the way the production run does:
     - engine records period by period;
     - a period that contains the halt is redone bounce by bounce, trying uhaltN at each bounce;
     - a period the CPU side gets stuck in (the cut must go into the GPU stages) is redone bounce by
       bounce with all stages on the CPU (RPart 0), and the GPU takes its stages back at the next
       period boundary where the CPU side is long enough (RPart S0).
   At the end the whole list of records it gave is run again in one prunS call, then uhaltN: that
   is the computation OracleHalt.halts_oracle / machine_halts_oracle is about.

   Engine records come from a file (one per line: nz V low code, as written by gen_records.py or
   the engine), or, in the test modes, are made here from the low stages' current states with the
   checker's own one-bounce records (a stand-in for the engine that follows its actual states).

   With records from a file, the file's records after a deep disturbance were made for the states
   before it (the real engine is restarted from the new states instead), so the driver then covers
   the rest of the file's bounces on the CPU, one record's length at a time.

   This file is untrusted glue: parsing, number conversion, printing and the choice of records.
     checker START S0 cm lf tgt SOURCE
       START  = real:C (the real machine, cut C) | fam30 (family length 30, cut 18) | fam33 (cut 20)
              | state:FILE (any configuration at the start of a sweep: lines odd, k, low, up, L; the
                records then start there, and the end state is printed for comparison)
       SOURCE = a records file (nz V low code per line) | make:P (records of P bounces made here) *)

let rec pos_of_int n =
  if n = 1 then Oracle.XH
  else if n land 1 = 1 then Oracle.XI (pos_of_int (n lsr 1))
  else Oracle.XO (pos_of_int (n lsr 1))

let n_of_int n = if n = 0 then Oracle.N0 else Oracle.Npos (pos_of_int n)
let z_of_int n = if n = 0 then Oracle.Z0 else if n > 0 then Oracle.Zpos (pos_of_int n) else Oracle.Zneg (pos_of_int (- n))

let rec big_of_pos = function
  | Oracle.XH -> Z.one
  | Oracle.XO p -> Z.shift_left (big_of_pos p) 1
  | Oracle.XI p -> Z.succ (Z.shift_left (big_of_pos p) 1)

let rec pos_of_big n =
  if Z.equal n Z.one then Oracle.XH
  else if Z.testbit n 0 then Oracle.XI (pos_of_big (Z.shift_right n 1))
  else Oracle.XO (pos_of_big (Z.shift_right n 1))

let n_of_big n = if Z.equal n Z.zero then Oracle.N0 else Oracle.Npos (pos_of_big n)

let big_of_n = function Oracle.N0 -> Z.zero | Oracle.Npos p -> big_of_pos p
let big_of_z = function Oracle.Z0 -> Z.zero | Oracle.Zpos p -> big_of_pos p | Oracle.Zneg p -> Z.neg (big_of_pos p)

let q_of_char = function
  | '0' -> Oracle.Q0 | '1' -> Oracle.Q1 | '2' -> Oracle.Q2 | '3' -> Oracle.Q3
  | ch -> failwith (Printf.sprintf "bad state %c" ch)

let sg_of_char = function
  | '0' -> Oracle.SO0 | '1' -> Oracle.SO1 | '2' -> Oracle.SE
  | ch -> failwith (Printf.sprintf "bad code %c" ch)

let chars s = List.init (String.length s) (String.get s)

let string_of_q = function Oracle.Q0 -> "0" | Oracle.Q1 -> "1" | Oracle.Q2 -> "2" | Oracle.Q3 -> "3"
let string_of_qs l = String.concat "" (List.map string_of_q l)
let string_of_bits l = String.concat "" (List.map (fun b -> if b then "1" else "0") l)

(* a configuration file: one "name value" per line for odd (0/1), k (decimal), low and up (stage
   states 0..3), L (cells 0/1, from the cut on) *)
let read_state file =
  let ic = open_in file in
  let tbl = Hashtbl.create 8 in
  (try while true do
     match String.split_on_char ' ' (String.trim (input_line ic)) with
     | [key; v] -> Hashtbl.replace tbl key v
     | [key] -> Hashtbl.replace tbl key ""
     | _ -> ()
   done with End_of_file -> ());
  close_in ic;
  let get key = try Hashtbl.find tbl key with Not_found -> failwith ("state file: no " ^ key) in
  (get "odd" = "1", n_of_big (Z.of_string (get "k")), List.map q_of_char (chars (get "low")),
   List.map q_of_char (chars (get "up")), List.map (fun c -> c = '1') (chars (get "L")))

let parse line : Oracle.orec =
  match String.split_on_char ' ' (String.trim line) with
  | [nz; v; low; code] ->
      (* rev_map: a period's code has about 3 x 10^5 signals, too many for List.map's stack *)
      let w = if code = "-" then [] else List.rev (List.rev_map sg_of_char (chars code)) in
      (((z_of_int (int_of_string nz), w), n_of_int (int_of_string v)), List.map q_of_char (chars low))
  | _ -> failwith ("bad record: " ^ line)

let read_records file =
  let ic = open_in file in
  let rec read acc = match input_line ic with
    | l -> if String.trim l = "" then read acc else read (parse l :: acc)
    | exception End_of_file -> List.rev acc in
  let r = read [] in
  close_in ic; r

let rec drop n l = if n = 0 then l else match l with [] -> [] | _ :: t -> drop (n - 1) t

(* the stand-in engine: p bounces of the low stages from their current states *)
let make_record odd low p : Oracle.orec =
  let rec go i odd low ws v =
    if i = p then (List.concat (List.rev ws), v, low)
    else
      let (((_, w), vv), low') = Oracle.self_rec odd low in
      go (i + 1) (not odd) low' (w :: ws) (Z.add v (big_of_n vv)) in
  let (w, v, low') = go 0 odd low [] Z.zero in
  (((z_of_int p, w), n_of_int (Z.to_int v)), low')

type st = { odd : bool; k : Oracle.n; low : Oracle.q list; up : Oracle.q list; l : bool list; acc : Oracle.n }

let () =
  if Array.length Sys.argv < 7 then begin
    prerr_endline "usage: checker START S0 cm lf tgt SOURCE   (START = real:C | fam30 | fam33; SOURCE = records file | make:P)";
    exit 2
  end;
  let arg i = int_of_string Sys.argv.(i) in
  let s0, cm, lf, tgt = arg 2, arg 3, arg 4, arg 5 in
  let from_state = match String.split_on_char ':' Sys.argv.(1) with ["state"; f] -> Some (read_state f) | _ -> None in
  let start, up0, l0 =
    match String.split_on_char ':' Sys.argv.(1), from_state with
    | ["real"; c], _ -> let c = int_of_string c in 773919, Oracle.repeat Oracle.Q2 (c - s0), Oracle.real_L c
    | ["fam30"], _ -> 1245, drop s0 Oracle.c1, Oracle.l1
    | ["fam33"], _ -> 1323, drop s0 Oracle.c0, Oracle.l0
    | ["state"; _], Some (_, _, _, up, l) -> 0, up, l
    | _ -> failwith "START must be real:C, fam30, fam33 or state:FILE" in
  let source =
    match String.split_on_char ':' Sys.argv.(6) with
    | ["make"; p] -> let p = int_of_string p in if p <= 0 then failwith "make:P needs P > 0"; `Make p
    | _ -> `File (read_records Sys.argv.(6)) in
  let base = Z.of_int start in
  let total acc m = Z.to_string (Z.add base (Z.add (big_of_n acc) m)) in
  let used = ref [] in
  let run r s =                        (* one record; Ok next state, or Error stop code *)
    match Oracle.prunS cm lf tgt [r] s.odd s.k s.low s.up s.l s.acc with
    | Oracle.ORes (0, acc, odd, k, low, up, l) -> used := r :: !used; Ok { odd; k; low; up; l; acc }
    | Oracle.ORes (stop, _, _, _, _, _, _) -> Error stop in
  let rec_len (r : Oracle.orec) = Z.to_int (big_of_z (fst (fst (fst r)))) in
  (* the engine's first record from the anchor covers bounce 349, which the checker starts after;
     records from a given configuration start exactly there *)
  let file = ref (match source, from_state with
                  | `File recs, Some _ -> recs
                  | `File (r1 :: rest), None -> Oracle.first_rec s0 r1 :: rest
                  | _ -> []) in
  let first = ref true in
  let next_record s = match source with
    | `File _ -> (match !file with r :: rest -> file := rest; Some r | [] -> None)
    | `Make p ->
        if !first then begin
          first := false;
          (* the engine's first record starts at the anchor: P bounces from low0, then converted *)
          Some (Oracle.first_rec s0 (make_record true (Oracle.low0 s0) p))
        end else Some (make_record s.odd s.low p) in
  let periods = ref 0 and selfb = ref 0 and parts = ref 0 in
  (* bounce by bounce through n bounces, checking for the halt *)
  let rec by_bounce s left =
    if left <= 0 then `Ok s else
    match Oracle.uhaltN cm lf s.odd s.k s.low s.up s.l with
    | Some m -> `Halt (s, m)
    | None -> (match run Oracle.RSelf s with
               | Ok s' -> incr selfb; by_bounce s' (left - 1)
               | Error stop -> failwith (Printf.sprintf "bounce by bounce: stop %d" stop)) in
  let print_state tag s =
    Printf.printf "%s odd %d\n%s k %s\n%s low %s\n%s up %s\n%s L %s\n%s acc %s\n"
      tag (if s.odd then 1 else 0) tag (Z.to_string (big_of_n s.k)) tag (string_of_qs s.low)
      tag (string_of_qs s.up) tag (string_of_bits s.l) tag (Z.to_string (big_of_n s.acc)) in
  let finish s =
    Printf.printf "records done: %s steps from the start\n" (total s.acc Z.zero);
    if from_state <> None then print_state "end" s;
    None in
  (* gpu = the engine's stages are on the GPU (engine records); otherwise all stages are on the CPU *)
  let rec go s gpu =
    if gpu then
      match next_record s with
      | None -> finish s
      | Some r ->
          let len = rec_len r in
          (match run (Oracle.RGpu r) s with
           | Ok s' -> incr periods; go s' true
           | Error stop when from_state <> None && len > 65536 ->
               (* from a given configuration, a long record is not redone bounce by bounce here: report
                  where it stopped, with the state at the record's start, so the caller can split it *)
               Printf.printf "stopped in record %d (code %d)\n" !periods stop;
               print_state "stop" s;
               exit 3
           | Error _ ->
               (* a halt (3) or stuck (>= 4) inside this record: redo it bounce by bounce, all on the CPU *)
               let s = match run (Oracle.RPart 0) s with Ok s' -> incr parts; s' | Error _ -> assert false in
               (match by_bounce s len with `Halt (s, m) -> Some (s, m) | `Ok s -> go s false))
    else
      match source with
      | `Make p ->
          if List.length s.up >= s0 + 4 then
            (* the CPU side is long enough again: give the engine its stages back *)
            (match run (Oracle.RPart s0) s with Ok s' -> incr parts; go s' true | Error _ -> assert false)
          else (match by_bounce s p with `Halt (s, m) -> Some (s, m) | `Ok s -> go s false)
      | `File _ ->
          (* the file's later records were made for the states before the disturbance, so they do not
             describe this run any more: cover the same bounces on the CPU, one record's length at a time *)
          (match !file with
           | [] -> finish s
           | r :: rest ->
               file := rest;
               (match by_bounce s (rec_len r) with `Halt (s, m) -> Some (s, m) | `Ok s -> go s false)) in
  let init = match from_state with
    | Some (odd, k, low, up, l) -> { odd; k; low; up; l; acc = Oracle.N0 }
    | None -> { odd = false; k = n_of_int 2; low = Oracle.low1 s0; up = up0; l = l0; acc = Oracle.N0 } in
  match go init true with
  | None -> ()
  | Some (s, m) ->
      Printf.printf "halt: %s steps from the start (%d engine periods, %d bounces computed by the checker, %d boundary moves)\n"
        (total s.acc (big_of_n m)) !periods !selfb !parts;
      let recs = List.rev !used in
      (match Oracle.prunS cm lf tgt recs init.odd init.k init.low init.up init.l Oracle.N0 with
       | Oracle.ORes (0, acc2, odd2, k2, low2, up2, l2) ->
           (match Oracle.uhaltN cm lf odd2 k2 low2 up2 l2 with
            | Some m2 -> Printf.printf "whole run (%d records): halts after exactly %s steps\n" (List.length recs) (total acc2 (big_of_n m2))
            | None -> print_endline "whole run: no halt (inconsistent)")
       | _ -> print_endline "whole run: stopped (inconsistent)")
