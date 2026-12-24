import RankBarrier.Statements
import RankBarrier.Limits.MatrixRoot
import RankBarrier.Tools.LinearMaps
import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# Tiny gaps and high degrees get past the barrier (Proposition 8.1)

A set with few parameters satisfies an equation `Γ` of moderate degree `D`, by counting dimensions. A matrix root `Z` of `Γ`
is linear. It is invertible where `Γ ≠ 0`, and on the set it satisfies `Z^D = 0`, so it loses the fraction `1/D` of its rank.
-/

namespace RankBarrier

open Module MvPolynomial

variable {F : Type} [Field F]

theorem two_pow_le_choose_two_mul (D : ℕ) : 2 ^ D ≤ (2 * D).choose D := by
  induction D with
  | zero => rfl
  | succ D ih =>
    have := Nat.choose_le_choose D (Nat.le_add_right (2 * D) 1)
    rw [Nat.mul_succ, Nat.choose_succ_succ, Nat.choose_symm_half]
    omega

/-- **Proposition 8.1(a).** The image of a polynomial map with few parameters satisfies an equation of degree `D`. -/
theorem exists_equation_of_few_parameters {k h e D : ℕ} {Φ : (Fin k → F) → Fin h → F} (degree : ∀ i, HasDegreeLE (Φ · i) e)
    (hD : D < h) (few : (e * D + 1) ^ k < 2 ^ D) : ∃ Γ ∈ forms h D F, Γ ≠ 0 ∧ ∀ ξ, eval (Φ ξ) Γ = 0 := by
  choose P degree value using degree
  let compose := (bind₁ P).toLinearMap
  have small : (homogeneousSubmodule (Fin h) F D).map compose ≤ restrictDegree (Fin k) F (e * D) := by
    rintro _ ⟨Γ, form, rfl⟩
    exact mem_restrictDegree_iff_degreeOf.2 fun i => (degreeOf_le_totalDegree _ i).trans <| (totalDegree_bind₁_le degree Γ).trans <|
      (Nat.mul_le_mul_right e (IsHomogeneous.totalDegree_le form)).trans_eq (mul_comm D e)
  have large : 2 ^ D ≤ finrank F (homogeneousSubmodule (Fin h) F D) := by
    rw [finrank_homogeneousSubmodule, Fintype.card_fin]
    exact (two_pow_le_choose_two_mul D).trans (Nat.choose_le_choose D (by omega))
  have kernel : homogeneousSubmodule (Fin h) F D ⊓ LinearMap.ker compose ≠ ⊥ := fun zero => by
    have nullity := Submodule.finrank_map_add_finrank_inf_ker compose (homogeneousSubmodule (Fin h) F D)
    have small := Submodule.finrank_mono small
    rw [zero, finrank_bot] at nullity
    rw [finrank_restrictDegree, Fintype.card_fin] at small
    omega
  obtain ⟨Γ, ⟨form, vanishes⟩, nonzero⟩ := (Submodule.ne_bot_iff _).1 kernel
  refine ⟨Γ, form, nonzero, fun ξ => ?_⟩
  simpa only [eval_bind₁, ← value, map_zero] using congrArg (eval ξ) (show bind₁ P Γ = 0 from vanishes)

/-- The kernel of `A^k` has at most `k` times the dimension of the kernel of `A`. -/
private theorem finrank_ker_pow_le {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (A : End F V) (k : ℕ) :
    finrank F (LinearMap.ker (A ^ k)) ≤ k * finrank F (LinearMap.ker A) := by
  induction k with
  | zero => simp [End.one_eq_id]
  | succ k ih =>
    rw [pow_succ, End.mul_eq_comp, LinearMap.ker_comp, Submodule.finrank_comap, Nat.succ_mul]
    exact Nat.add_le_add_right ((Submodule.finrank_mono inf_le_right).trans ih) _

/-- **Proposition 8.1(b).** The degree of an equation can be traded for a gap. -/
theorem exists_linear_matrix_of_form {h D : ℕ} (hD : (D : F) ≠ 0) {Γ : MvPolynomial (Fin h) F} (form : Γ ∈ forms h D F) :
    ∃ (r : ℕ) (Z : (Fin h → F) →ₗ[F] Matrix (Fin r) (Fin r) F), 0 < r ∧ (∀ f, eval f Γ ≠ 0 → (Z f).rank = r) ∧
      ∀ f, eval f Γ = 0 → (Z f).rank ≤ (1 - 1 / D : ℝ) * r := by
  obtain ⟨V, _, _, _, _, Z, power⟩ := hasMatrixRoot hD form
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hD Nat.cast_zero)
  have nullity (f) : ((asMatrix.toLinearMap ∘ₗ Z) f).rank + finrank F (LinearMap.ker (Z f)) = finrank F V :=
    (congrArg (· + _) (rank_asMatrix (Z f))).trans (linearRank_add_finrank_ker (Z f))
  refine ⟨_, asMatrix.toLinearMap ∘ₗ Z, finrank_pos, fun f nonzero => ?_, fun f zero => ?_⟩
  · have injective : LinearMap.ker (Z f) = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu => by
      simpa [pow_succ, hu, nonzero] using (power f u).symm
    have := nullity f
    rwa [injective, finrank_bot] at this
  · have kernel := finrank_ker_pow_le (Z f) (D' + 1)
    rw [LinearMap.ker_eq_top.2 (LinearMap.ext fun u => by simp [power, zero]), finrank_top] at kernel
    have kernel : (finrank F V / (D' + 1 : ℕ) : ℝ) ≤ finrank F (LinearMap.ker (Z f)) :=
      (div_le_iff₀' (by positivity)).2 (mod_cast kernel)
    have nullity := congrArg (Nat.cast (R := ℝ)) (nullity f)
    rw [Nat.cast_add] at nullity
    linear_combination nullity + kernel

/-- **Proposition 8.1.** -/
theorem high_degree_or_tiny_gap : Statements.HighDegreeOrTinyGap := by
  intro F _ _ k h e D Φ degree lt hD few
  obtain ⟨Γ, form, nonzero, vanishes⟩ := exists_equation_of_few_parameters degree lt few
  obtain ⟨r, Z, pos, full, gap⟩ := exists_linear_matrix_of_form hD form
  obtain ⟨g, hg⟩ : ∃ g, eval g Γ ≠ 0 := not_forall.1 fun zero => nonzero (MvPolynomial.funext (by simpa using zero))
  exact ⟨⟨Γ, form, nonzero, vanishes⟩, r, Z, pos, ⟨g, full g hg⟩, fun ξ => gap _ (vanishes ξ)⟩

end RankBarrier
