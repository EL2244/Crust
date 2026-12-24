import ConstantNoise.Definitions.Failure
import ConstantNoise.Background.Strings

/-! # The values of the parameters -/

noncomputable section
namespace ConstantNoise

namespace Parameters

theorem n_eq : n = 1371904 := by unfold n; rfl
theorem k_eq : k = 4032 := by unfold k; rfl
theorem w_eq : w = 27 := by unfold w; rfl
theorem P_eq : P = 3456 := by unfold P; rfl
theorem L_eq : L = 20736 := by rw [L, P_eq]

instance : NeZero n := ⟨by rw [n_eq]; decide⟩
instance : NeZero k := ⟨by rw [k_eq]; decide⟩
instance : NeZero P := ⟨by rw [P_eq]; decide⟩

theorem w_le_n : w ≤ n := by rw [w_eq, n_eq]; decide

end Parameters

theorem positions_eq (d : ℕ) : positions d = 5440 * 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [positions, ih]; ring

open Parameters in
theorem bitLength_body : bitLength Body = positions 14 := by
  rw [bitLength_array, bitLength_array, bitLength_F2, positions_eq, L_eq, n_eq]; norm_num

end ConstantNoise
