needs "x86/proofs/base.ml";;
loadt (Sys.getenv "STEP" ^ "/hol.ml");;
x86_zmm_view := true;;
let machine = `:x86state`,"x86",X86_MK_EXEC_RULE,X86_CONV,"bytes_loaded","RIP",
  ["RAX";"RCX";"RDX";"RBX";"RSP";"RBP";"RSI";"RDI"] @ map (fun k -> "R" ^ string_of_int k) (8--15),"ZMM",512,["CF",0;"PF",2;"AF",4;"ZF",6;"SF",7;"OF",11];;
