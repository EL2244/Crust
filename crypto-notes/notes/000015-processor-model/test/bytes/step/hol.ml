(* One step of the models of s2n-bignum in HOL Light, by their own conversions. In and out: as front.h. hol-x64.ml and hol-a64.ml call serve. *)
let hexn s = String.fold_left (fun n c -> num 16 */ n +/ num (int_of_string ("0x" ^ String.make 1 c))) num_0 s;;
let rec hex n = let d = Printf.sprintf "%x" (Num.int_of_num (mod_num n (num 16))) in if n </ num 16 then d else hex (quo_num n (num 16)) ^ d;;
let wd n v = mk_comb(mk_const("word",[mk_finty (num n),`:N`]),mk_numeral v);;
let value t = dest_numeral (rand t);;
let data a = if a < 0x10000 || a >= 0x12000 then failwith "fault" else if a mod 8 < 5 || a / 64 mod 2 = 0 then (a * 167 + a / 256 * 13 + 5) mod 256 else 0;;
let small n = if n </ num 0x20000 then Num.int_of_num n else failwith "fault";;
(* memory :> bytesN (word a): a and the number of bytes *)
let place c = let f,a = dest_comb (rand c) in let s = name_of f in small (value a), int_of_string (String.sub s 5 (String.length s - 5)) / 8;;
let is_mem c = is_binary ":>" c && name_of (lhand c) = "memory";;
let mem_conv t = if name_of (rator (rator t)) = "read" && is_var (rand t) && is_mem (lhand t) then
  let a,n = place (lhand t) in ASSUME (mk_eq(t,wd (8 * n) (itlist (fun k v -> num (data (a + k)) +/ num 256 */ v) (0--(n - 1)) num_0))) else failwith "";;
let step (ty,rel,exec,conv,loaded,pc,gprs,vec,bits,flags) =
  let s = mk_var("s",ty) and cst n = mk_const(n,[]) and cache = Hashtbl.create 99 and n = length gprs in
  let rd c = list_mk_icomb "read" [cst c;s] in
  let vecs = map (fun k -> vec ^ string_of_int k) (0--(n - 1)) in
  fun line -> let f = Array.of_list (String.split_on_char ' ' line) in
  let code = mk_flist (map (fun k -> wd 8 (hexn (String.sub f.(0) (2 * k) 2))) (0--(String.length f.(0) / 2 - 1))) in
  if not (Hashtbl.mem cache code) then Hashtbl.add cache code (try let e = snd (exec (REFL code)) in if length (filter ((<>) None) (Array.to_list e)) = 1 then Some e else None with Failure _ -> None);
  match Hashtbl.find cache code with None -> "lacks" | Some e -> try
  let st = Hashtbl.create 99 and mem = Hashtbl.create 9 and seen = ref [] and fl = Num.int_of_num (hexn f.(3)) in
  List.iteri (fun k c -> Hashtbl.add st c (wd (if k < n then 64 else bits) (hexn f.(4 + k)))) (gprs @ vecs);
  List.iter (fun (c,b) -> Hashtbl.add st c (if fl lsr b land 1 = 1 then `T` else `F`)) flags;
  let known = Hashtbl.fold (fun c v l -> ASSUME (mk_eq(rd c,v)) :: l) st [ASSUME `pc = 73728`; ASSUME (mk_eq(rd pc,`word pc:int64`))] in
  let ths = ASSUME (list_mk_icomb loaded [s;`word pc:int64`;code]) :: known in
  let ths = if Hashtbl.mem st "SP" then ASSUME (list_mk_icomb "aligned" [`16`;Hashtbl.find st "SP"]) :: ths else ths in (* true of all cases *)
  let eval = rhs o concl o REPEATC (CHANGED_CONV (PURE_REWRITE_CONV known THENC
    DEPTH_CONV (WORD_NUM_RED_CONV ORELSEC INT_RED_CONV ORELSEC apply_extra_word_convs ORELSEC mem_conv) THENC REWRITE_CONV[])) in
  let rec writes t = if t = s then () else match strip_comb t with
      Const("write",_),[c;v;u] -> writes u;
        if is_mem c then let a,k = place (eval c) and v = value (eval v) in
          List.iter (fun j -> Hashtbl.replace mem (a + j) (Num.int_of_num (mod_num (quo_num v (power_num (num 256) (num j))) (num 256)))) (0--(k - 1))
        else if name_of c = "events" then
          List.iter (fun x -> let a,k = dest_pair (rand x) in seen := map ((+) (small (value a))) (0--(dest_small_numeral k - 1)) @ !seen)
            (find_terms (fun x -> is_comb x && List.mem (name_of (rator x)) ["EventLoad";"EventStore"]) (eval v))
        else Hashtbl.replace st (name_of c) (eval v)
    | _ -> failwith ("shape " ^ string_of_term t) in
  let r = snd (strip_exists (rhs (concl (conv e ths (list_mk_icomb rel [s;mk_var("s'",ty)]))))) in
  let r = if is_eq r then r else snd (strip_exists (eval r)) in
  writes (if is_eq r then lhs r else r);
  let show c = hex (mod_num (value (Hashtbl.find st c)) (power_num (num 2) (num 128))) in
  let changed = filter (fun (a,v) -> data a <> v) (sort (<) (Hashtbl.fold (fun a v l -> (a,v) :: l) mem [])) in
  Printf.sprintf "ok %s m:%s | %x %s" (String.concat " " (map show (pc :: gprs @ vecs)))
    (String.concat "" (map (fun (a,v) -> Printf.sprintf "%x=%x," a v) changed))
    (itlist (fun (c,b) v -> let x = Hashtbl.find st c in v lor (if x = `T` then 1 lsl b else if x = `F` then 0 else 0x400)) flags 0)
    (String.concat "" (map (Printf.sprintf "%x,") (setify !seen)))
  with Failure m -> "fault " ^ String.escaped m;;
(* The cases of the file, in parts at once; part k goes to file.k. A case that takes over 20 seconds counts as lacking. *)
exception Late;;
let serve machine file jobs =
  let lines = Array.of_list (strings_of_file file) and step = step machine in
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Late));
  let step l = try ignore (Unix.alarm 20); let r = step l in ignore (Unix.alarm 0); r with Late -> "lacks" in
  List.iter (fun p -> ignore (Unix.waitpid [] p)) (map (fun k -> match Unix.fork () with
      0 -> let oc = open_out (Printf.sprintf "%s.%02d" file k) in
           Array.iteri (fun i l -> if i * jobs / Array.length lines = k then (output_string oc (step l ^ "\n"); flush oc)) lines; Unix.kill (Unix.getpid ()) Sys.sigkill; 0
    | p -> p) (0--(jobs - 1)));;
