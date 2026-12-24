import Shared.LinearAlgebra.Markov
import Shared.LinearAlgebra.MeanValue
import Shared.Probability.Basic
import Shared.Probability.Duality.Separation

/-!
# Different means, the same even moments (Lemma 7.3)

Two distributions on `[0, 1/2]`, with means at least `a` and at most `b`, can have the same even moments up to an order of about
`b / a²`. Otherwise a hyperplane would separate the two kinds of moments. That hyperplane is a polynomial of low degree, and it
would have to rise from 0 faster than Bernstein's inequality allows.
-/

noncomputable section
namespace StatisticalDifference.LowerBound
open Polynomial

/-! ## Mixtures -/

section
variable {X : Type} {p : ℝ} {μ ν : Law X}

/-- Draw from `μ` with probability `p`, and otherwise from `ν`. -/
def mixture (p : ℝ) (μ ν : Law X) : Law X := (coin p).bind fun b => if b then μ else ν

theorem ex_mixture (h0 : 0 ≤ p) (h1 : p ≤ 1) (μ ν : Law X) (f : X → ℝ) :
    (mixture p μ ν).ex f = p * μ.ex f + (1 - p) * ν.ex f := by
  simp [mixture, ex_coin h0 h1]

theorem forall_mem_mixture {P : X → Prop} (hμ : ∀ x ∈ μ.support, P x) (hν : ∀ x ∈ ν.support, P x) :
    ∀ x ∈ (mixture p μ ν).support, P x := fun x hx => by
  obtain ⟨_ | _, -, mem⟩ := Law.mem_support_bind.1 hx
  exacts [hν x mem, hμ x mem]

end

/-! ## Polynomials rise slowly -/

variable {g : ℝ[X]} {d : ℕ} {a b : ℝ}

/-- Bernstein's inequality, in the middle of the interval. -/
theorem abs_eval_sub_le {G y : ℝ} (degree : g.natDegree ≤ d) (bound : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g.eval y| ≤ G) (y0 : 0 ≤ y)
    (half : y ≤ 1 / 2) : |g.eval y - g.eval 0| ≤ 3 / 2 * (d * G) * y := by
  have slope (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) : |(derivative g).eval x| ≤ 3 / 2 * (d * G) := by
    have root : 2 / 3 ≤ √(1 - x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
    linarith [bernstein_inequality (x := x) degree bound ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      mul_le_mul_of_nonneg_right root (abs_nonneg ((derivative g).eval x))]
  simpa only [sub_zero, abs_of_nonneg y0] using abs_sub_le_mul_of_hasDerivAt (s := Set.Icc (0 : ℝ) (1 / 2)) (x := 0) (y := y)
    (fun x _ => g.hasDerivAt x) slope ⟨le_rfl, by norm_num⟩ ⟨y0, half⟩

/-- A nonzero odd polynomial is largest in absolute value at some point of `[0, 1]`. -/
theorem exists_peak (ne : g ≠ 0) (odd : ∀ y, g.eval (-y) = -g.eval y) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < |g.eval t| ∧ ∀ y ∈ Set.Icc (-1 : ℝ) 1, |g.eval y| ≤ |g.eval t| := by
  obtain ⟨t, ht, max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one) g.continuous.abs.continuousOn
  replace max (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : |g.eval y| ≤ |g.eval t| := max hy
  refine ⟨t, ht, lt_of_not_ge fun zero => ne ?_, fun y hy => ?_⟩
  · exact eq_zero_of_infinite_isRoot g ((Set.Icc_infinite zero_lt_one).mono fun y hy => abs_nonpos_iff.1 ((max y hy).trans zero))
  · rcases le_total 0 y with h | h
    · exact max y ⟨h, hy.2⟩
    · simpa only [odd, abs_neg] using max (-y) ⟨by linarith, by linarith [hy.1]⟩

/-- An odd polynomial of low degree cannot be within a factor `b / a` of its peak as early as `2 a`. -/
theorem eq_zero_of_early_rise (b0 : 0 < b) (lt : b < a) (d0 : 1 ≤ d) (small : 4 * d * a ^ 2 ≤ b) (degree : g.natDegree ≤ d)
    (odd : ∀ y, g.eval (-y) = -g.eval y)
    (rise : ∀ t ∈ Set.Icc (2 * a) 1, 0 ≤ g.eval t ∧ b * g.eval t ≤ a * g.eval (2 * a)) : g = 0 := by
  by_contra ne
  obtain ⟨t, ht, G0, peak⟩ := exists_peak ne odd
  have a0 := b0.trans lt
  have quarter : a < 1 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast (α := ℝ) |>.2 d0) (sq_nonneg a)]
  have low {y : ℝ} (y0 : 0 ≤ y) (early : y ≤ 2 * a) : a * |g.eval y| < b * |g.eval t| := by
    have slow := abs_eval_sub_le degree peak y0 (by linarith)
    rw [show g.eval 0 = 0 by have := odd 0; rw [neg_zero] at this; linarith, sub_zero] at slow
    have := mul_le_mul_of_nonneg_left (slow.trans (mul_le_mul_of_nonneg_left early (by positivity))) a0.le
    linarith [mul_le_mul_of_nonneg_right small G0.le, mul_pos b0 G0]
  rcases le_total t (2 * a) with early | late
  · linarith [low ht.1 early, mul_lt_mul_of_pos_right lt G0]
  · obtain ⟨nonneg, le⟩ := rise t ⟨late, ht.2⟩
    have := low (y := 2 * a) (by linarith) le_rfl
    rw [abs_of_nonneg nonneg] at this
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (g.eval (2 * a))) a0.le]

/-! ## The separating hyperplane -/

/-- The distribution lies on `[0, 1/2]`. -/
def OnLowerHalf (μ : Law ℝ) : Prop := ∀ x ∈ μ.support, 0 ≤ x ∧ x ≤ 1 / 2

/-- The first `K` even moments of the distributions on `[0, 1/2]` whose mean lies in `S`. -/
def momentSet (K : ℕ) (S : Set ℝ) : Set (Fin K → ℝ) :=
  {v | ∃ μ, OnLowerHalf μ ∧ (μ.ex fun x => x) ∈ S ∧ ∀ k : Fin K, v k = μ.ex (· ^ (2 * (k.val + 1)))}

theorem convex_momentSet (K : ℕ) {S : Set ℝ} (h : Convex ℝ S) : Convex ℝ (momentSet K S) := by
  rintro v ⟨μ, hμ, mean, eq⟩ v' ⟨ν, hν, mean', eq'⟩ p q p0 q0 total
  obtain rfl : q = 1 - p := by linarith
  refine ⟨mixture p μ ν, forall_mem_mixture hμ hν, ?_, fun k => ?_⟩ <;> rw [ex_mixture p0 (by linarith)]
  · exact h mean mean' p0 q0 total
  · rw [← eq, ← eq']
    rfl

/-- The distribution on the two points 0 and `t` whose mean is `c`. -/
theorem twoPoints_mem_momentSet (K : ℕ) {S : Set ℝ} {c t : ℝ} (mem : c ∈ S) (c0 : 0 ≤ c) (le : c ≤ t) (t0 : 0 < t)
    (half : t ≤ 1 / 2) : (fun k : Fin K => c * t ^ (2 * k.val + 1)) ∈ momentSet K S := by
  have mean := ex_mixture (div_nonneg c0 t0.le) ((div_le_one t0).2 le) (.pure t) (.pure 0)
  refine ⟨mixture (c / t) (.pure t) (.pure 0), forall_mem_mixture (by simpa using And.intro t0.le half) (by simp), ?_,
    fun k => ?_⟩
  · simpa [mean, t0.ne'] using mem
  · rw [mean, Law.ex_pure, Law.ex_pure, mul_add, mul_one, pow_succ' t (2 * k.val + 1), ← mul_assoc, div_mul_cancel₀ _ t0.ne']
    simp

/-- **Lemma 7.3**, before a random sign is attached. The moments agree up to the order `2 K`. -/
theorem exists_equal_even_moments {K : ℕ} (b0 : 0 < b) (lt : b < a) (half : a ≤ 1 / 2) (small : 8 * K * a ^ 2 ≤ b) :
    ∃ μ ν, OnLowerHalf μ ∧ OnLowerHalf ν ∧ a ≤ (μ.ex fun x => x) ∧ (ν.ex fun x => x) ≤ b ∧
      ∀ k ≤ K, μ.ex (· ^ (2 * k)) = ν.ex (· ^ (2 * k)) := by
  have a0 := b0.trans lt
  suffices meet : ¬Disjoint (momentSet K (Set.Iic b)) (momentSet K (Set.Ici a)) by
    obtain ⟨v, ⟨ν, hν, near, eq⟩, μ, hμ, far, eq'⟩ := Set.not_disjoint_iff.1 meet
    refine ⟨μ, ν, hμ, hν, far, near, ?_⟩
    rintro (_ | k) le
    exacts [by simp, (eq' ⟨k, le⟩).symm.trans (eq ⟨k, le⟩)]
  intro disjoint
  have near {c t : ℝ} (c0 : 0 ≤ c) (le : c ≤ b) (late : a ≤ t) (half : t ≤ 1 / 2) :=
    twoPoints_mem_momentSet K (S := Set.Iic b) le c0 (by linarith) (a0.trans_le late) half
  have far {t : ℝ} (late : a ≤ t) (half : t ≤ 1 / 2) :=
    twoPoints_mem_momentSet K (S := Set.Ici a) (le_refl a) a0.le late (a0.trans_le late) half
  obtain ⟨w, level, ne, below, above⟩ := (convex_momentSet K (convex_Iic b)).separate (convex_momentSet K (convex_Ici a))
    ⟨_, near le_rfl b0.le le_rfl half⟩ ⟨_, far le_rfl half⟩ disjoint
  obtain ⟨k₀, nonzero⟩ := Function.ne_iff.1 ne
  -- The hyperplane is the even polynomial `x g(2 x)`.
  let g : ℝ[X] := ∑ k : Fin K, C (w k / 2 ^ (2 * k.val + 1)) * X ^ (2 * k.val + 1)
  have eval (y : ℝ) : g.eval y = ∑ k : Fin K, w k * (y / 2) ^ (2 * k.val + 1) := by
    simp only [g, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, div_pow, div_mul_eq_mul_div, mul_div_assoc]
  have dot (c y : ℝ) : (w ⬝ᵥ fun k : Fin K => c * (y / 2) ^ (2 * k.val + 1)) = c * g.eval y := by
    simp only [eval, dotProduct, Finset.mul_sum, mul_left_comm c]
  have order {c s t : ℝ} (c0 : 0 ≤ c) (le : c ≤ b) (hs : s ∈ Set.Icc (2 * a) 1) (ht : t ∈ Set.Icc (2 * a) 1) :
      c * g.eval s ≤ a * g.eval t := by
    rw [← dot, ← dot]
    exact (below _ (near c0 le (by linarith [hs.1]) (by linarith [hs.2]))).trans
      (above _ (far (by linarith [ht.1]) (by linarith [ht.2])))
  have zero : g = 0 := eq_zero_of_early_rise (d := 2 * K) b0 lt (by have := k₀.2; omega) (by push_cast; linarith)
    (natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_X_pow_le _ _).trans (by have := k.2; omega))
    (fun y => by simp only [eval, neg_div, (odd_two_mul_add_one _).neg_pow, mul_neg, Finset.sum_neg_distrib])
    fun t ht => ⟨le_of_mul_le_mul_left (by simpa using order le_rfl b0.le ht ht) a0, order b0.le le_rfl ht ⟨le_rfl, by linarith⟩⟩
  have coefficient : g.coeff (2 * k₀.val + 1) = w k₀ / 2 ^ (2 * k₀.val + 1) := by
    have same (k : Fin K) : 2 * k₀.val + 1 = 2 * k.val + 1 ↔ k₀ = k := by rw [Fin.ext_iff]; omega
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, same, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [zero, coeff_zero] at coefficient
  exact div_ne_zero nonzero (by positivity) coefficient.symm

end StatisticalDifference.LowerBound
