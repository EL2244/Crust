import SailArm.LanesBase
/-! # add, sub on d registers -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

theorem addScalar (Rd Rn Rm : BitVec 5) (size : BitVec 2) (U : BitVec 1) (ok : (size == 3#2) = true) :
    Body (decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd Rd Rn Rm size U) []
      (.v3 (if U == 1#1 then .sub else .add) ⟨64, 1⟩ Rd.toNat Rn.toNat Rm.toNat) none := by
  obtain rfl := eq_of_beq ok
  open_body
  rcases bv1 U with rfl | rfl <;> simp [A64.sem, vthree, isFloat, Arr.ok, Arr.bits, v3el, vwrite, List.range, List.range.loop, ours] at h1
  all_goals
    take_sem
    obtain ⟨rfl, rfl⟩ := step_plain h2
    open_does
    sail_run
    lanes_each _ _ []

end SailArm
