import Shared.Probability.Basic

/-!
# Three inequalities for means

A form of the Cauchy–Schwarz inequality without square roots, the Schur test, and the Bessel inequality for a nearly
orthogonal family that follows from it.
-/

namespace SparseSearchToDecision.Statistic
open Finset

variable {X Z : Type} {c : ℝ}

/-- An inequality `r² ≤ f g` passes to the means. -/
theorem sq_ex_le_ex_mul_ex (μ : Law X) {r f g : X → ℝ} (f_nonneg : ∀ x, 0 ≤ f x) (g_nonneg : ∀ x, 0 ≤ g x)
    (pointwise : ∀ x, r x ^ 2 ≤ f x * g x) : μ.ex r ^ 2 ≤ μ.ex f * μ.ex g := by
  simp only [Law.ex_eq_sum_support]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => mul_nonneg (μ.mass_nonneg x) (f_nonneg x))
    (fun x _ => mul_nonneg (μ.mass_nonneg x) (g_nonneg x)) fun x _ => ?_
  linarith [mul_le_mul_of_nonneg_left (pointwise x) (sq_nonneg (μ.mass x))]

/-- **The Schur test.** The spectral norm of a symmetric kernel is at most the largest `L¹` norm of a row. -/
theorem schur_test (ν : Law Z) {K : Z → Z → ℝ} (symmetric : ∀ z z', K z z' = K z' z)
    (rows : ∀ z, (ν.ex fun z' => |K z z'|) ≤ c) (G : Z → ℝ) :
    (ν.ex fun z => ν.ex fun z' => G z * G z' * K z z') ≤ c * ν.ex fun z => G z ^ 2 := by
  have pointwise (z z' : Z) : G z * G z' * K z z' ≤ (|K z z'| * G z ^ 2 + |K z' z| * G z' ^ 2) / 2 := by
    rw [symmetric z' z, le_div_iff₀' two_pos]
    exact two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
      (by rw [mul_pow, ← sq_abs (K z z')]; exact le_of_eq (by ring))
  calc _ ≤ ν.ex fun z => ν.ex fun z' => (|K z z'| * G z ^ 2 + |K z' z| * G z' ^ 2) / 2 :=
        ν.ex_mono fun z => ν.ex_mono (pointwise z)
    _ = ν.ex fun z => ν.ex fun z' => |K z z'| * G z ^ 2 := by
        simp only [Law.ex_div_const, Law.ex_add]
        rw [ν.ex_comm ν fun z z' => |K z' z| * G z' ^ 2, add_self_div_two]
    _ ≤ ν.ex fun z => c * G z ^ 2 :=
        ν.ex_mono fun z => (ν.ex_mul_const _ _).trans_le (mul_le_mul_of_nonneg_right (rows z) (sq_nonneg _))
    _ = _ := ν.ex_const_mul _ _

/-- **Bessel's inequality.** If each of the functions `φ z` is nearly orthogonal to a random other one, then no function
`g` is much correlated with a random one. -/
theorem bessel (ρ : Law X) (ν : Law Z) {φ : Z → X → ℝ}
    (rows : ∀ z, (ν.ex fun z' => |ρ.ex fun x => φ z x * φ z' x|) ≤ c) (g : X → ℝ) :
    (ν.ex fun z => (ρ.ex fun x => φ z x * g x) ^ 2) ≤ c * ρ.ex fun x => g x ^ 2 := by
  have g_nonneg : 0 ≤ ρ.ex fun x => g x ^ 2 := ρ.ex_nonneg _ fun _ => sq_nonneg _
  have c_nonneg : 0 ≤ c := let ⟨z⟩ := ν.nonempty; (ν.ex_nonneg _ fun _ => abs_nonneg _).trans (rows z)
  -- In the paper's notation, `G = M g` and `F = M* G`.
  obtain ⟨G, hG⟩ : ∃ G : Z → ℝ, ∀ z, (ρ.ex fun x => φ z x * g x) = G z := ⟨_, fun _ => rfl⟩
  let F (x : X) : ℝ := ν.ex fun z => G z * φ z x
  have adjoint (f : X → ℝ) : (ρ.ex fun x => F x * f x) = ν.ex fun z => G z * ρ.ex fun x => φ z x * f x := by
    simp only [F, ← Law.ex_mul_const, ← Law.ex_const_mul, mul_assoc]
    exact Law.ex_comm _ _ _
  have norm_F : (ρ.ex fun x => F x ^ 2) ≤ c * ν.ex fun z => G z ^ 2 := by
    refine le_of_eq_of_le ?_ (schur_test ν (fun z z' => ρ.ex_congr fun x => mul_comm (φ z x) (φ z' x)) rows G)
    rw [ρ.ex_congr fun x => sq (F x), adjoint]
    refine ν.ex_congr fun z => ?_
    simp only [mul_comm (φ z _), adjoint, mul_assoc, Law.ex_const_mul]
  have cauchy_schwarz := ρ.ex_mul_sq_le F g
  simp only [adjoint, hG, ← sq] at cauchy_schwarz ⊢
  obtain zero | pos := (ν.ex_nonneg (fun z => G z ^ 2) fun _ => sq_nonneg _).eq_or_lt
  · exact zero ▸ mul_nonneg c_nonneg g_nonneg
  · refine le_of_mul_le_mul_left ?_ pos
    linarith [mul_le_mul_of_nonneg_right norm_F g_nonneg]

end SparseSearchToDecision.Statistic
