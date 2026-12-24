import OilAndVinegar.Scheme.Correctness
import OilAndVinegar.Scheme.Exponents
import OilAndVinegar.Scheme.Security
import OilAndVinegar.Scheme.Strings
import OilAndVinegar.Statements.Steps

/-!
# Step 3: the scheme (Section 6.4)

The scheme is a Diffie–Hellman exchange on a noisy mosaic. It is defined in `Definitions/Construction`. It decrypts
correctly because the operators commute and keep rank low (`Correctness`), and it is secure because they and the noisy
mosaic look random (`Security`).
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter

variable {F : Type} [Field F] [Fintype F] [Coded F] [Bits F] {ops : Operators F} {M : Mosaics F} {γ c₀ : ℝ}

theorem operators_keep_rank_low : OperatorsKeepRankLow := fun _ _ _ _ _ _ _ _ f =>
  ⟨f.rank_apply_le, rank_insideTiles_le f, rank_acrossTiles_le f⟩

theorem operators_commute : OperatorsCommute := fun _ _ _ _ _ _ _ _ _ _ => insideTiles_acrossTiles

/-- The three algorithms run in polynomial time. -/
theorem Scheme.uniform (hops : ops.Suitable γ c₀) (hM : M.Suitable γ c₀) : IsUniform F (scheme ops M) := by
  obtain ⟨grid, _, _⟩ := hM.computable
  have := hops.computable
  have alice := samplableOver_iff.1 hops.samplable
  have bob := alice.pull M.grid grid.ptime
  have noise := samplableOver_iff.1 hM.samplable
  exact
    { gen := samplableOver_iff.2 (by simp only [scheme]; polytime)
      enc := samplableOver_iff.2 (show PDraw (ext enc _) _ F by simp only [scheme]; polytime)
      dec := efficient_iff.2 (by simp only [scheme]; polytime) }

/-- **Step 3.** -/
theorem scheme_from_mosaics : SchemeFromMosaics := by
  intro F _ _ _ _ _ ops M γ c₀ γ_pos γ_le hops hM
  have large := hM.le_grid γ_pos γ_le
  exact ⟨Scheme.uniform hops hM, Scheme.correct hops hM large, Scheme.secure hops hM large⟩

/-- With its matrices written as strings, the scheme is what Theorem 1.1 asks for. -/
theorem ConstructionWorks.on_strings [Faithful F] (h : ConstructionWorks F γ) : PseudorandomEncryptionExists F := by
  obtain ⟨ops, M, c₀, -, -, hops, hM, works⟩ := h
  have output_side := hops.computable
  have grid_side := hM.computable.1
  exact .of_scheme works.uniform works.correct works.secure

end OilAndVinegar
