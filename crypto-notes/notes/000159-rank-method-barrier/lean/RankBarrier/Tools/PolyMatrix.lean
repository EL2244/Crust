import RankBarrier.Background.PolynomialMaps
import RankBarrier.Definitions
import Shared.Algebra.MvPolynomial.Dimension
import Shared.LinearAlgebra.Rank

/-! # Rank methods from polynomial maps and from linear maps -/

noncomputable section

namespace RankBarrier

open MvPolynomial

variable {F ι κ σ : Type} [Field F] {a p q : ℕ}

/-- A polynomial map to matrices, applied to some of the coordinates, is a rank method. -/
theorem IsPolyMap.exists_polyMatrix {M : (κ → F) → Matrix (Fin p) (Fin q) F} (h : IsPolyMap a M) (index : κ → ι) :
    ∃ N : PolyMatrix F ι a, ∀ c : ι → F, N.rank c = (M (c ∘ index)).rank := by
  choose A degree value using fun i j => h.hasDegreeLE (Matrix.entryLinearMap F F i j)
  exact ⟨⟨p, q, .of fun i j => rename index (A i j), fun i j => (totalDegree_rename_le _ _).trans (degree i j)⟩, fun c =>
    congrArg Matrix.rank (Matrix.ext fun i j => (eval_rename index c _).trans (value i j _).symm)⟩

/-- The polynomial with given coefficients on a finite set of monomials. -/
def ofCoefficients (S : Finset (σ →₀ ℕ)) : (S → F) →ₗ[F] MvPolynomial σ F := ∑ s : S, monomial s.1 ∘ₗ LinearMap.proj s

theorem coeff_ofCoefficients {S : Finset (σ →₀ ℕ)} (c : S → F) (s : S) : (ofCoefficients S c).coeff s.1 = c s := by
  classical simp [ofCoefficients, LinearMap.sum_apply, coeff_sum, coeff_monomial, Subtype.val_inj]

theorem ofCoefficients_coeff [Fintype σ] {d : ℕ} {f : MvPolynomial σ F} (hf : totalDegree f ≤ d) :
    ofCoefficients (monomialsUpToDegree σ d) (fun s => f.coeff s.1) = f := by
  have support : support f ⊆ monomialsUpToDegree σ d := fun s hs =>
    mem_restrictSupport.1 (restrictTotalDegree_eq (σ := σ) (R := F) ▸ (mem_restrictTotalDegree ..).2 hf) s hs
  calc _ = ∑ s : monomialsUpToDegree σ d, monomial s.1 (f.coeff s.1) := LinearMap.sum_apply _ _ _
    _ = f := by
      rw [Finset.sum_coe_sort _ fun s => monomial s (f.coeff s), ← Finset.sum_subset support (by simp +contextual)]
      exact (as_sum f).symm

/-- **Every linear map to matrices is a matrix of degree one,** on the polynomials of degree at most `d`. -/
theorem exists_polyMatrix_of_linear [Fintype σ] (Ψ : MvPolynomial σ F →ₗ[F] Matrix (Fin p) (Fin q) F) (d : ℕ) :
    ∃ N : PolyMatrix F (σ →₀ ℕ) 1, ∀ f, totalDegree f ≤ d → N.rank (AddMonoidAlgebra.coeff f) = (Ψ f).rank := by
  obtain ⟨N, rank⟩ := (IsPolyMap.linear (Ψ ∘ₗ ofCoefficients (monomialsUpToDegree σ d))).exists_polyMatrix Subtype.val
  exact ⟨N, fun f hf => (rank _).trans (congrArg (Ψ · |>.rank) (ofCoefficients_coeff hf))⟩

/-- A matrix of degree one that vanishes at zero is linear. -/
theorem PolyMatrix.exists_linear [Fintype κ] (N : PolyMatrix F κ 1) (zero : N.rank (0 : κ → F) = 0) :
    ∃ Ψ : (κ → F) →ₗ[F] Matrix (Fin N.rows) (Fin N.cols) F, ∀ c, (Ψ c).rank = N.rank c := by
  choose A b value using fun i j => hasDegreeLEIn_one_iff.1
    (⟨N.entries i j, N.degree_le i j, fun _ => rfl⟩ : HasDegreeLE (eval · (N.entries i j)) 1)
  have constant (i j) : b i j = 0 := by
    simpa using (value i j 0).symm.trans (congrFun₂ (Matrix.rank_eq_zero_iff.1 zero) i j)
  refine ⟨∑ l, (LinearMap.proj l).smulRight (.of fun i j => A i j l), fun c => congrArg Matrix.rank (Matrix.ext fun i j => ?_)⟩
  simpa [constant, Matrix.sum_apply, mul_comm] using (value i j c).symm

end RankBarrier
