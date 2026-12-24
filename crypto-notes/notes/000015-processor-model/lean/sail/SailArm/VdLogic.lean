import SailArm.VShift
/-! # Bitwise operations on vectors; immediates -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 2000000

/-- A write of N bits, lane by lane -/
theorem Regs.vdLanes {N d : Nat} {x : BitVec N} {z : BitVec 2048} (R : Regs reg σ) (hd : d < 32) (hN : N = 64 ∨ N = 128) (hz : z.extractLsb' 0 128 = x.setWidth 128)
    (h : ∀ j, j * 64 + 64 ≤ N → (f j).eval sym nx r ld = x.extractLsb' (j * 64) 64) :
    Regs (setAll reg ((vset d N f).map fun p => (p.1, E.eval sym nx r ld p.2))) (SailArm.setZ σ d z) :=
  Regs.vec (k := 64) (f := f) R hd hN (.inr (.inr (.inr rfl))) hz fun j hj => by rw [BitVec.setWidth_eq]; exact h j (by omega)
set_option hygiene false in
macro "vd_lanes" : tactic => `(tactic| (
  take_sem
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  sail_run
  post_plain
  refine hr.vdLanes (BitVec.isLt _) hN ‹_› fun j hj => ?_
  ours_simp [hr.lane, Op.eval, ternBit]
  ext i hi
  have : j * 64 + i < N := by omega
  simp [← BitVec.getLsbD_eq_getElem, Nat.testBit, hi, this]
  try grind))

theorem xVAnd (d n m : BitVec 5) (inv orr : Bool) (N : Nat) (hN : N = 64 ∨ N = 128) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr d.toNat N inv m.toNat n.toNat (if orr then .LogicalOp_ORR else .LogicalOp_AND)) []
      (.v3 (if orr then (if inv then .orn else .orr) else (if inv then .bic else .and)) ⟨8, N / 8⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  have hb := arr_bits hN (.inl rfl)
  cases inv <;> cases orr <;> simp [A64.sem, vthree, isFloat, Arr.bits, hb, ours] at h1
  all_goals vd_lanes
theorem vAnd (Rd Rn Rm : BitVec 5) (size : BitVec 2) (Q : BitVec 1) (_ : true = true) :
    Body (decode_orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr Rd Rn Rm size Q) []
      (.v3 (if size.getLsbD 1 then (if size.getLsbD 0 then .orn else .orr) else (if size.getLsbD 0 then .bic else .and)) ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  refine .via (xVAnd _ _ _ _ _ _ (qBits_cases Q)) fun σ c _ K q => ?_
  rcases bv2 size with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl <;> sail_run until [execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr] <;> exact q

def vdBitOp : VBitOp → V3 | .VBitOp_VEOR => .eor | .VBitOp_VBSL => .bsl | .VBitOp_VBIT => .bit | .VBitOp_VBIF => .bif
def vdBitTy (x : BitVec 2) : VBitOp := if x = 0 then .VBitOp_VEOR else if x = 1 then .VBitOp_VBSL else if x = 2 then .VBitOp_VBIT else .VBitOp_VBIF
theorem xVEor (d n m : BitVec 5) (op : VBitOp) (N : Nat) (hN : N = 64 ∨ N = 128) :
    Body (execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor d.toNat N m.toNat n.toNat op) [] (.v3 (vdBitOp op) ⟨8, N / 8⟩ d.toNat n.toNat m.toNat) none := by
  open_body
  have hb := arr_bits hN (.inl rfl)
  cases op <;> simp [A64.sem, vthree, vdBitOp, isFloat, Arr.bits, hb, ours] at h1
  all_goals vd_lanes
theorem bitOf_eq : ∀ x, bitOf x = vdBitOp (vdBitTy x) := by decide
theorem vEor (Rd Rn Rm : BitVec 5) (opc2 : BitVec 2) (Q : BitVec 1) (_ : true = true) :
    Body (decode_eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor Rd Rn Rm opc2 Q) [] (.v3 (bitOf opc2) ⟨8, qBits Q / 8⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  simp only [bitOf_eq] at *
  refine .via (xVEor _ _ _ _ _ (qBits_cases Q)) fun σ c _ K q => ?_
  rcases bv2 opc2 with rfl | rfl | rfl | rfl <;> rcases bv1 Q with rfl | rfl <;> sail_run until [execute_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor] <;> exact q

def vdImm (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8) : W := unwrapValue (AdvSIMDExpandImm op cmode imm8)
theorem vd_bv4 (x : BitVec 4) : x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨ x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨
    x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by revert x; decide
theorem vdImm_spec (h : cmode ≠ 15#4) : AdvSIMDExpandImm op cmode imm8 σ = .ok (vdImm op cmode imm8) σ := by
  rcases vd_bv4 cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases bv1 op with rfl | rfl <;>
    first | exact absurd rfl h | with_unfolding_all rfl
def vdImmOf (op : ImmediateOp) (q : Bool) (d : Nat) (p : W) : Ins := match op with
  | .ImmediateOp_MOVI => .movi q d p | .ImmediateOp_MVNI => .movi q d (~~~p) | .ImmediateOp_ORR => .vimm true q d p | .ImmediateOp_BIC => .vimm false q d p
def vdImmOp (op : BitVec 1) (cmode : BitVec 4) : ImmediateOp :=
  if cmode.getLsbD 0 && cmode.toNat < 12 then (if op = 0 then .ImmediateOp_ORR else .ImmediateOp_BIC) else if op = 1 ∧ cmode.toNat < 14 then .ImmediateOp_MVNI else .ImmediateOp_MOVI
theorem xVImm (d : BitVec 5) (op : ImmediateOp) (q : Bool) (p : W) (N : Nat) (x : BitVec N) (hq : N = if q then 128 else 64) (hx : ∀ j i, i < 64 → j * 64 + i < N → x.getLsbD (j * 64 + i) = p.getLsbD i) :
    Body (execute_aarch64_instrs_vector_logical N x op d.toNat) [] (vdImmOf op q d.toNat p) none := by
  open_body
  have hN : N = 64 ∨ N = 128 := by cases q <;> simp [hq]
  cases op <;> simp only [A64.sem, vdImmOf, ← hq, ours, if_false, Option.some.injEq, Bool.false_eq_true, if_true] at h1
  all_goals vd_lanes
theorem vd_rep1 (p : W) : BitVec.replicate 1 p = p := by ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_replicate, hi, Nat.mod_eq_of_lt hi]
theorem vd_rep2 (p : W) : BitVec.replicate 2 p = p +++ p := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_replicate, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; split <;> congr 1 <;> omega
theorem expand_eq : ∀ (op : BitVec 1) (cmode : BitVec 4) (imm8 : BitVec 8), (cmode != 15#4) = true → expand op cmode imm8 = vdImm op cmode imm8 := by decide +kernel
theorem immOf_eq (op : BitVec 1) (cmode : BitVec 4) (q d p) : immOf op cmode q d p = vdImmOf (vdImmOp op cmode) q d p := by
  unfold immOf vdImmOp; rcases bv1 op with rfl | rfl <;> repeat' split
  all_goals first | rfl | simp_all
theorem vImm (Rd : BitVec 5) (h g f e d : BitVec 1) (cmode : BitVec 4) (c b a op Q : BitVec 1) (ok : (cmode != 15#4) = true) :
    Body (decode_movi_advsimd_aarch64_instrs_vector_logical Rd h g f e d cmode c b a op Q) []
      (immOf op cmode (Q == 1#1) Rd.toNat (expand op cmode (a +++ b +++ c +++ d +++ e +++ f +++ g +++ h))) none := by
  rw [immOf_eq, expand_eq _ _ _ ok]
  generalize hp : vdImm op cmode _ = p
  have sp (σ) : AdvSIMDExpandImm op cmode _ σ = .ok p σ := hp ▸ vdImm_spec (by simpa using ok)
  clear hp
  rcases bv1 Q with rfl | rfl
  · refine .via (xVImm _ _ _ _ 64 p rfl fun j i a b => by rw [show j = 0 by omega]; simp) fun σ c _ K q => ?_
    rcases vd_bv4 cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases bv1 op with rfl | rfl <;>
      first | (exact absurd ok (by decide)) | (sail_run [Sail.BitVec.replicateBits, vd_rep1] using [sp] until [execute_aarch64_instrs_vector_logical]; exact q)
  · refine .via (xVImm _ _ _ _ 128 (p +++ p) rfl fun j i a b => by rw [BitVec.getLsbD_append]; split <;> congr 1 <;> omega) fun σ c _ K q => ?_
    rcases vd_bv4 cmode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases bv1 op with rfl | rfl <;>
      first | (exact absurd ok (by decide)) | (sail_run [Sail.BitVec.replicateBits, vd_rep2] using [sp] until [execute_aarch64_instrs_vector_logical]; exact q)

end SailArm
