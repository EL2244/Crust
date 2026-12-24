needs "arm/proofs/base.ml";;
loadt (Sys.getenv "STEP" ^ "/hol.ml");;
let machine = `:armstate`,"arm",ARM_MK_EXEC_RULE,ARM_CONV,"aligned_bytes_loaded","PC",
  map (fun k -> "X" ^ string_of_int k) (0--30) @ ["SP"],"Q",128,["NF",3;"ZF",2;"CF",1;"VF",0];;
