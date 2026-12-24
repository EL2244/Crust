import SailX86.ShufflesBase
import SailX86.ShufflesImm
/-! # Shuffles: the frames of the proofs -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

set_option hygiene false in
macro "shuf_vex " q:rcasesPat : tactic => `(tactic| (
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain $q := ok
  simp only [vexOps, VH.rm, VH.vl, regF] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)))
set_option hygiene false in
macro "shuf_vex_run" : tactic => `(tactic| (
  subst h1
  open_access
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  run_rm []
  post_plain
  plain_write))
set_option hygiene false in
macro "shuf_evex " q:rcasesPat : tactic => `(tactic| (
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain $q := ok
  simp only [evexOps, EH.rm, EH.reg, regF] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  evex_cases
  all_goals try cases b0))
set_option hygiene false in
macro "shuf_evex_run" : tactic => `(tactic| (
  subst h1
  open_access
  refine evex_spec H hs code p F ok ?_
  run_rm [evex_elem, evex_elem_bw]
  post_plain
  first | masked_write | (rw [← BitVec.setWidth_eq (kmask _ aaa)]; masked_write)))
set_option hygiene false in
/-- the element comes from one of two sources, as c says -/
macro "two_sources " c:term : tactic => `(tactic| (by_cases c : $c <;> simp only [c, if_true, if_false, seval, Nat.add_assoc] <;> elems [hr]))

end SailX86
