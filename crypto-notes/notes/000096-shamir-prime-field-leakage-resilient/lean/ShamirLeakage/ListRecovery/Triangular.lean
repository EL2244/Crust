import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.MvPolynomial.Functions

/-!
# Counting with polynomials of low degree

The objects to be counted are described by a few parameters each. If polynomials of low degree in the parameters tell
the objects apart, there are few objects, whatever the size of the field. This is the argument of Rónyai, Babai and
Ganapathy for zero patterns (Lemma 17.4), and determinants supply the polynomials.
-/

namespace ShamirLeakage.ListRecovery

open Finset MvPolynomial

variable {K Ω σ : Type} [Field K] {v : Ω → σ → K} {s : ℕ}

/-- **Lemma 17.4,** in the form of its proof: a triangular system of polynomials is linearly independent. -/
theorem card_le_of_triangular [Fintype Ω] [Fintype σ] (rank : Ω → ℕ)
    (separates : ∀ ω₀, ∃ E, HasDegreeLEIn v E s ∧ E ω₀ ≠ 0 ∧ ∀ ω ≠ ω₀, rank ω ≤ rank ω₀ → E ω = 0) :
    Fintype.card Ω ≤ (s + 1) ^ Fintype.card σ := by
  classical
  choose E low diagonal below using separates
  choose P degree value using low
  rw [← finrank_restrictDegree (F := K)]
  refine LinearIndependent.fintype_card_le_finrank (R := K) (M := restrictDegree σ K s)
    (b := fun ω => ⟨P ω, restrictTotalDegree_le_restrictDegree σ K s ((mem_restrictTotalDegree ..).2 (degree ω))⟩)
    (Fintype.linearIndependent_iff.2 fun c dependent => ?_)
  by_contra! nonzero
  obtain ⟨ω, hω, least⟩ := exists_min_image ({ω | c ω ≠ 0} : Finset Ω) rank (nonzero.imp fun ω h => by simpa using h)
  simp only [mem_filter, mem_univ, true_and] at hω least
  have sum : ∑ ω₀, c ω₀ * E ω₀ ω = 0 := by
    simpa [value, smul_eval] using congrArg (fun p : restrictDegree σ K s => eval (v ω) p.val) dependent
  rw [Fintype.sum_eq_single ω fun ω₀ ne => ?_] at sum
  · exact mul_ne_zero hω (diagonal ω) sum
  · exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun h => below ω₀ ω ne.symm (least ω₀ h))

/-- If a linear map of low degree in the parameters is injective at `ω₀`, then a determinant is a polynomial of low
degree that is nonzero at `ω₀`, and nonzero only where the map is injective. -/
theorem exists_injectivity_test {V W : Type} [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W]
    [Module K W] (A : Ω → V →ₗ[K] W) (low : ∀ (l : W →ₗ[K] K) u, HasDegreeLEIn v (fun ω => l (A ω u)) s) {ω₀ : Ω}
    (injective : ∀ u, A ω₀ u = 0 → u = 0) :
    ∃ E, HasDegreeLEIn v E (Module.finrank K V * s) ∧ E ω₀ ≠ 0 ∧ ∀ ω, E ω ≠ 0 → ∀ u, A ω u = 0 → u = 0 := by
  obtain ⟨L, inverse⟩ := (A ω₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 injective)
  let b := Module.finBasis K V
  refine ⟨fun ω => (L ∘ₗ A ω).det, ?_, by simp [inverse], fun ω det u hu => ?_⟩
  · simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
    exact .sum fun π _ => .const_mul _ <| (HasDegreeLEIn.prod fun i _ => low (b.coord (π i) ∘ₗ L) (b i)).mono (by simp)
  · exact LinearMap.ker_eq_bot'.1 (LinearMap.det_eq_zero_iff_ker_ne_bot.not_left.1 det) u (by simp [hu])

end ShamirLeakage.ListRecovery
