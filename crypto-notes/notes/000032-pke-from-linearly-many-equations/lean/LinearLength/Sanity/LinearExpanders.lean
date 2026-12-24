import LinearLength.Cited.LinearExpanders
import LinearLength.Lists
import LinearLength.Sanity.NoNoise

/-! # The hypothesis of Remark 4.4 has content -/

namespace LinearLength
open Filter

/-- There are lists that expand on sets of linear size, with many more equations than unknowns. -/
theorem exists_linear_expanders :
    ∃ H D, ∃ δ > (0 : ℝ), AreExpanders H D (δ * ·) ∧ ∀ m, 9 * Fintype.card (H m).Unknown ≤ (H m).M := by
  obtain ⟨-, -, -, -, H, -, D, δ, δ_pos, -, -, -, long, few_unknowns, -, degree, sparse, -⟩ :=
    exists_linearly_sparse_blocks one_pos
  obtain ⟨-, ciphertext⟩ := areExpanders_of_isSparse (R := (δ / 27 * ·)) (radius := (δ * ·))
    (tendsto_atTop_mono long tendsto_id) degree (.of_forall sparse) <| .of_forall fun M N few =>
      calc δ / 27 * N ≤ δ / 27 * (27 * M) := mul_le_mul_of_nonneg_left (by exact_mod_cast few) (by positivity)
        _ = δ * M := by ring
  exact ⟨_, _, δ / 27, by positivity, ciphertext, fun m => by linarith [M_Hct (H m), few_unknowns m]⟩

/-- So the hypothesis fails without noise. -/
theorem not_hardOnExpanders_linear_at_rate_zero : ¬HardOnExpanders 0 fun δ N => δ * N := fun hard => by
  obtain ⟨H, D, δ, pos, expanders, few⟩ := exists_linear_expanders
  obtain ⟨n, hard⟩ := (hard D δ pos).exists
  exact not_hard_at_rate_zero _ expanders.grow (fun m => by linarith [few m]) (hard H expanders)

end LinearLength
