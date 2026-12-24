import RankBarrier.Amplification
import RankBarrier.Circuits.DepthFour
import RankBarrier.Circuits.Formulas
import RankBarrier.Circuits.Sharing

/-!
# Circuits, formulas and depth four (Section 6)

One product of two factors of half the degree has rank ratio `O(n)` (`Circuits.OneProduct`). Iterating this in three ways
gives a cone of small rank ratio in each of three models, and amplification turns each cone into a barrier.
-/

namespace RankBarrier

open MvPolynomial Statements

variable {F : Type} [Field F] [Infinite F] {n d a b : ℕ} {δ : ℝ}

theorem isEasyCone_circuits (h : Standing n d a δ) :
    IsEasyCone a δ (forms n d F) (HasHomogeneousCircuit ((3 * 10 ^ 11 : ℕ) * kappa F a δ * n ^ 3 * d ^ 5))
      (circuitCone n d F) 3 :=
  have hd := one_le_two.trans h.two_le_d
  { subspace := ⟨homogeneousSubmodule (Fin n) F d, inferInstance, rfl⟩
    isCone := isCone_circuitCone hd
    subset := circuitCone_subset hd
    one_le := by norm_num
    ratio := rankRatio_circuitCone hd
    easy := fun f hf => by
      have := four_le_kappa (F := F) h.a_pos h.δ_pos h.δ_lt_one
      obtain ⟨s, size, derives⟩ := derives_of_mem_sums_circuitCone h.n_pos hd (by linarith) hf
      exact derives.hasHomogeneousCircuit (size.trans_eq (by push_cast; ring)) }

theorem isEasyCone_formulas (h : Standing n d a δ) :
    IsEasyCone a δ (forms n d F) (HasFormula d (3 * kappa F a δ * n * (20 * n + 60) ^ Nat.clog 2 d)) (formulaCone n d F) 3 :=
  have hd := one_le_two.trans h.two_le_d
  { subspace := ⟨homogeneousSubmodule (Fin n) F d, inferInstance, rfl⟩
    isCone := isCone_halvingCone hd
    subset := formulaCone_subset hd
    one_le := by norm_num
    ratio := rankRatio_formulaCone hd
    easy := fun f hf => by
      have := four_le_kappa (F := F) h.a_pos h.δ_pos h.δ_lt_one
      exact (HasFormula.sums (by linarith) zero_mem_halvingCone (hasFormula_of_mem_formulaCone h.n_pos hd) hf).mono
        (le_of_eq (by ring)) }

theorem isEasyCone_depthFour (hb : 1 ≤ b) :
    IsEasyCone a δ (forms n d F) (HasDepthFour (factorCount d b) b (kappa F a δ * (2 * n + 6) ^ (factorCount d b - 1)))
      (productCone n d b F) ((2 * n + 6) ^ (factorCount d b - 1)) where
  subspace := ⟨homogeneousSubmodule (Fin n) F d, inferInstance, rfl⟩
  isCone := isCone_productCone
  subset := productCone_subset
  one_le := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
  ratio := rankRatio_productCone
  easy _ hf := sums_mono le_rfl (productCone_subset_pow hb) hf

/-- **Theorem 6.1(a).** -/
theorem circuits : Statements.Circuits :=
  ⟨_, fun _ _ _ _ _ _ _ h => (isEasyCone_circuits h).barrier h.a_pos h.δ_pos h.δ_lt_one⟩

/-- **Theorem 6.1(b).** -/
theorem formulas : Statements.Formulas :=
  fun _ _ _ _ _ _ _ h => (isEasyCone_formulas h).barrier h.a_pos h.δ_pos h.δ_lt_one

/-- **Theorem 6.1(c).** -/
theorem depth_four : Statements.DepthFour := fun d b hb hd =>
  ⟨factorCount d b, factorCount_mul_lt hb hd,
    fun _ _ _ _ _ _ h => (isEasyCone_depthFour hb).barrier h.a_pos h.δ_pos h.δ_lt_one⟩

end RankBarrier
