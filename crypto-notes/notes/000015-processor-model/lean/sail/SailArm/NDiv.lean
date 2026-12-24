import SailArm.Asl
import Isa.A64.Forms.Other
/-! # udiv -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem xDiv (d n m : BitVec 5) (sf : Bool) : Body (execute_aarch64_instrs_integer_arithmetic_div d.toNat (width sf) m.toNat n.toNat true) [] (.udiv sf d.toNat n.toNat m.toNat) none := by
  open_body
  have hw := width_cases sf
  simp only [A64.sem] at h1
  generalize width sf = w at *
  have l : w ≤ 64 := by omega
  simp [ours] at h1
  subst h1
  obtain ⟨rfl, rfl⟩ := step_plain h2
  open_does
  have t (x : BitVec w) : (x.setWidth 64).toNat = x.toNat := by have := x.isLt; rcases hw with rfl | rfl <;> simp <;> omega
  sail_run! <;> post_plain <;> ours_simp [hr.rd, Op.eval, tr_eq, t] <;> refine hr.setX d.isLt (congrArg _ ?_)
  · simp_all
  · rw [← Int.ofNat_tdiv, BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq; rcases hw with rfl | rfl <;> simp
theorem udiv (Rd Rn : BitVec 5) (o1 : BitVec 1) (Rm : BitVec 5) (sf : BitVec 1) (ok : (o1 == 0#1) = true) :
    Body (decode_udiv_aarch64_instrs_integer_arithmetic_div Rd Rn o1 Rm sf) [] (.udiv (sf == 1#1) Rd.toNat Rn.toNat Rm.toNat) none := by
  cases eq_of_beq ok
  refine .via (xDiv _ _ _ _) fun σ c _ Q q => ?_
  rcases bv1 sf with rfl | rfl <;> sail_run until [execute_aarch64_instrs_integer_arithmetic_div] <;> exact q

end SailArm
