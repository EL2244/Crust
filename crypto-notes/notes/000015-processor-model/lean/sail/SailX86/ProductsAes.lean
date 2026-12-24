import SailX86.ProductsAesVal
/-! # vaesenc, vaesenclast -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

set_option hygiene false in
macro "aes_close " l:term : tactic => `(tactic| (
  dsimp only
  refine Regs.vec ?_ ?_ ?_ ?_ rfl rfl fun j hj => ?_
  · sail_inv
  · first | omega | exact reg4_lt32 .. | exact reg5_lt ..
  · simp [isVl]
  · simp [isEsize]
  exact aes_elem $l rfl hj (fun t ht => by elems [hr]) (by elems [hr])))
set_option hygiene false in
macro "vex_aes " l:term : tactic => `(tactic| (
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩ := ok
  simp only [vexOps, VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  rm_cases
  all_goals
    vec_sem [show v < 32 by omega, nb, Vec.aes, Vec.unmasked, Vec.isBcast, Option.any_some, Option.any_none, ne_eq, not_true_eq_false, or_self] at h1
    subst h1
    open_access
    refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
    run_rm [aes_round_of_opcode]
    post_plain
    aes_close $l))
set_option hygiene false in
macro "evex_aes " l:term : tactic => `(tactic| (
  obtain ⟨hv, -, -, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [evexOkBin, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, ok⟩, rfl⟩ := ok
  simp only [evexOps, EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  rcases evex_ll ok with rfl | rfl | rfl <;> rm_cases <;> simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR
  all_goals
    vec_sem [hv, EH.vl, nb, Vec.aes, Vec.unmasked, Vec.isBcast, Option.any_some, Option.any_none, ne_eq, not_true_eq_false, or_self] at h1
    subst h1
    open_access
    refine evex_spec H hs code p F ok ?_
    run_rm [aes_round_of_opcode]
    post_plain
    aes_close $l))
theorem vAesenc128 (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0xdc#8 && h.l == false && bs.length == (h.rm bs).fin && vexOk [.aesni] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.aesni] (vI .vaesenc (vexOps bs h)) := by vex_aes false
theorem vAesenc256 (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0xdc#8 && h.l == true && bs.length == (h.rm bs).fin && vexOk [.vaes] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.vaes] (vI .vaesenc (vexOps bs h)) := by vex_aes false
theorem vAesenclast128 (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0xdd#8 && h.l == false && bs.length == (h.rm bs).fin && vexOk [.aesni] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.aesni] (vI .vaesenclast (vexOps bs h)) := by vex_aes true
theorem vAesenclast256 (bs h) (H : vhd bs = some h) (ok : (h.map == 2 && h.pp == 1#2 && h.op == 0xdd#8 && h.l == true && bs.length == (h.rm bs).fin && vexOk [.vaes] h.map h.op h.pfx (bs.getD h.k 0#8)) = true) :
    Executes bs [.vaes] (vI .vaesenclast (vexOps bs h)) := by vex_aes true
theorem eAesenc (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512, .vaes] 2 false 0xdc#8 bs h && !h.bc) = true) :
    Executes bs [.avx512, .vaes] (vI .vaesenc (evexOps bs h)) := by evex_aes false
theorem eAesenclast (bs h) (H : ehd bs = some h) (ok : (evexOkBin [.avx512, .vaes] 2 false 0xdd#8 bs h && !h.bc) = true) :
    Executes bs [.avx512, .vaes] (vI .vaesenclast (evexOps bs h)) := by evex_aes true

end SailX86
