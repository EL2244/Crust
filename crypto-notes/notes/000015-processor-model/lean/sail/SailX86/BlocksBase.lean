import SailX86.Rows
import SailX86.MvBcast
import SailX86.MvElem
import SailX86.MvWide
import Isa.X86.Decode.Blocks
/-! # Frames of proofs that start from a row -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

attribute [ours] mv_ne
theorem tmod_lit (x : Nat) : Int.tmod x 16 = (x % 16 : Nat) ∧ Int.tmod x 32 = (x % 32 : Nat) ∧ Int.tmod x 64 = (x % 64 : Nat) := ⟨rfl, rfl, rfl⟩
theorem lane_is (o l) : Vec.lane o 64 l = Vec.el o 64 l := rfl
theorem reg_is (a l) : E.reg (Loc.v a l) = Vec.el (.v a 128) 64 l := rfl
theorem slice_shr (x : BitVec n) : (x >>> s).extractLsb' lo k = x.extractLsb' (s + lo) k := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, Nat.add_assoc]
theorem wide_shr (x : BitVec n) : (x >>> s).setWidth k = x.extractLsb' s k := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]
theorem kmask_all : (kmask σ 0 = BitVec.allOnes 64) = True ∧ (kmask σ 0 = 18446744073709551615#64) = True := ⟨eq_true rfl, eq_true rfl⟩
theorem wide_sext (x : BitVec 8) : (x.signExtend 64).setWidth 32 = x.signExtend 32 := by revert x; decide
theorem slice_update_in (q : BitVec n) (v : BitVec k) (a : lo ≤ j) (b : j + m ≤ lo + k) (c : lo + k ≤ n) : (BitVec.updateSubrange' q lo k v).extractLsb' j m = v.extractLsb' (j - lo) m := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', getLsbD_update, hi, decide_true, Bool.true_and]
  rw [if_pos (by omega), decide_eq_true (by omega), Bool.true_and]; congr 1; omega
macro "slices" : tactic => `(tactic| (
  try simp (disch := omega) only [slice_update_in, slice_update_other, mv_twice, slice_shr, wide_shr, wide_sext, sail_simp, seval]
  all_goals first | (unfold Z; with_reducible_and_instances rfl) | (congr 1 <;> first | omega | (unfold Z; rfl))))
theorem vrow_reg {r : VRow} (ok : r.is bs h = true) : r.reg.all ((h.rm bs).isReg == ·) = true := by simp only [VRow.is, Bool.and_eq_true] at ok; exact ok.1.1.1.2
theorem erow_reg {r : ERow} (ok : r.is bs h = true) : r.reg.all ((h.rm bs (r.unit h)).isReg == ·) = true := by simp only [ERow.is, Bool.and_eq_true] at ok; exact ok.1.1.1.1.1.1.1.1.2
set_option hygiene false in
/-- Opens the proof for a row of VEX. -/
macro "v_open" : tactic => `(tactic| (
  intro bs h H is hl
  have ok := vex_ok [] (by decide +kernel) is
  have hreg := vrow_reg is
  refine ⟨Executes.mono (fs := []) ?_ nofun, rfl⟩
  obtain ⟨hv, -, hk⟩ := vhd_lt H
  obtain ⟨r, x, b, w, vl, v, pp, map, op, k⟩ := h
  simp [VRow.is, -List.getD_eq_getElem?_getD] at is
  repeat' obtain ⟨is, _⟩ := is
  subst_vars
  simp only [VRow.len, VH.rm, VH.vl, regF, if_true, Nat.add_zero, Option.all_some, Option.all_none, beq_iff_eq] at *
  generalize hR : rmo x b bs k 1 = R at *
  open_exec
  have hd := reg4_lt r ((bs.getD k 0#8).extractLsb' 3 3)
  generalize hi : bs.getD R.fin 0#8 = i8 at h1
  rm_cases <;> (try (cases hreg; done)) <;> dsimp only at hi <;> (try cases vl)))
set_option hygiene false in
macro "e_open" : tactic => `(tactic| (
  intro bs h H is hl
  have ok := evex_ok [.avx512] (by decide +kernel) is
  have hreg := erow_reg is
  have hh := ehd_head H
  refine ⟨Executes.mono (fs := [.avx512]) ?_ (by needs_ok), rfl⟩
  obtain ⟨hv, -, ha8, -⟩ := ehd_lt H
  obtain ⟨r, x, b, rr, z, w, bc, v, ll, aaa, map, pp, op⟩ := h
  simp [ERow.is, -List.getD_eq_getElem?_getD] at is
  repeat' obtain ⟨is, _⟩ := is
  subst_vars
  simp only [ERow.len, EH.rm, EH.reg, regF, Nat.add_zero, Option.all_some, Option.all_none, beq_iff_eq] at *
  generalize hR : rmo x b bs 5 _ = R at *
  open_exec
  have hd := reg5_lt rr r ((bs.getD 5 0#8).extractLsb' 3 3)
  have hd' := reg5_lt x b ((bs.getD 5 0#8).extractLsb' 0 3)
  generalize hi : bs.getD R.fin 0#8 = i8 at h1
  first | (rcases evex_ll ok with rfl | rfl | rfl <;> try (exfalso; omega)) | skip
  all_goals rm_cases <;> (try (cases hreg; done)) <;> (try simp only [EH.full, seval, if_true, if_false, Bool.false_eq_true] at hR) <;> simp only [seval] at hi))
syntax "v_run" " [" Lean.Parser.Tactic.simpLemma,* "]" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules | `(tactic| v_run [$a,*] [$b,*]) => `(tactic| (
  vec_sem [nb, reg4_lt, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self, and_self, true_and, and_true, $a,*] at h1
  subst h1
  open_access
  aligned
  refine vex_spec H hs code p (.inl (by dsimp only; omega)) F ok ?_
  run_rm [hi, tmod_lit, kmask_all, $b,*]))
syntax "e_run" " [" Lean.Parser.Tactic.simpLemma,* "]" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules | `(tactic| e_run [$a,*] [$b,*]) => `(tactic| (
  vec_sem [hv, EH.vl, nb, reg4_lt, Vec.bitW, Vec.isBcast, Option.any_some, Option.any_none, ite_self, and_self, true_and, and_true, $a,*] at h1
  subst h1
  open_access
  aligned
  refine evex_spec H hs code p F ok ?_
  run_rm [hi, tmod_lit, kmask_all, $b,*]))
set_option hygiene false in
/-- the element j, case by case -/
macro "each_j" : tactic => `(tactic| (rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | ((try simp only [seval, if_true, if_false]); elems [hr]; all_goals slices)))
set_option hygiene false in
/-- elements of 32 bits are described as whole words where there is no mask -/
macro "by_mask" : tactic => `(tactic| (
  by_cases na : aaa = 0
  case' pos => subst na; have hw : (if 0 = 0 then 64 else 32) = 64 := rfl
  case' neg => have hw : (if aaa = 0 then 64 else 32) = 32 := if_neg na))
set_option hygiene false in
macro "unmasked " k:term:max : tactic => `(tactic| (
  simp only [set_Z, kmask_set]; rw [ar_unmasked $k rfl (by omega) (by omega) (by omega)]
  refine Regs.vec ?_ ?_ ?_ ?_ rfl rfl fun j hj => ?_; sail_inv; omega; simp [isVl]; simp [isEsize]))
set_option hygiene false in
/-- a store of whole words -/
macro "store_words" : tactic => `(tactic| (
  post_store
  · rw [List.map_map]; exact mv_words (fun i hi' => by simp only [Function.comp, Vec.pack, if_true]; elems [hr]; all_goals slices) (by omega)
  · sail_inv))
theorem mv_imm4 (x : Byte) : (x.setWidth 64).toNat % 4 = (x.extractLsb' 0 2).toNat := by simp
set_option hygiene false in
/-- the low bits of the immediate -/
macro "two_bits" : tactic => `(tactic| (
  have i1 : i8.extractLsb' 0 1 = (i8.extractLsb' 0 2).extractLsb' 0 1 := (slice_slice (m := 2) (i := 0) (j := 0) i8 (by omega)).symm
  rcases bv2 (i8.extractLsb' 0 2) with i0 | i0 | i0 | i0 <;> rw [i0] at i1 <;> simp only [seval] at i1))

end SailX86
