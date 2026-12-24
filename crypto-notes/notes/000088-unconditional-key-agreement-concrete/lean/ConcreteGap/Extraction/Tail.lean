import ConcreteGap.Extraction.Tail.Poisson

/-!
# Tail bounds for limited independence

A sum of `θ`-wise independent terms in `[0, 1]` obeys the best bounds that the first `θ` moments of a Poisson law allow.
-/

namespace ConcreteGap
open Finset
open scoped Nat

/-- The Christoffel function of the Poisson law, if `x` lies beyond the roots of the Charlier polynomials on the side given
by the sign `s`, and otherwise 1. -/
def tailBound (s : ℚ) (θ : ℕ) (ν x : ℚ) : ℚ :=
  if 0 < ν ∧ ∀ h ∈ List.range (θ / 2 + 1), 0 < s ^ h * charlier ν x h then
    (∑ h ∈ range (θ / 2 + 1), charlier ν x h / (h ! * ν ^ h) * charlier ν x h)⁻¹
  else 1

/-- A bound on the probability that a sum with a mean of at least `ν` is at most `x`. -/
def lowerTail : (θ : ℕ) → (ν x : ℚ) → ℚ := tailBound 1

/-- A bound on the probability that a sum with a mean of at most `ν` is at least `x`. -/
def upperTail : (θ : ℕ) → (ν x : ℚ) → ℚ := tailBound (-1)

theorem tailBound_nonneg (s : ℚ) (θ : ℕ) (ν x : ℚ) : 0 ≤ tailBound s θ ν x := by
  unfold tailBound
  split_ifs with h
  · have := h.1
    exact inv_nonneg.2 (sum_nonneg fun h _ => by rw [div_mul_eq_mul_div, ← sq]; positivity)
  · exact zero_le_one

variable {ι M : Type} [Finite M] [Nonempty M] {μ : Law (ι → M)} {θ : ℕ} {f : ι → M → ℝ} {ν : ℚ}

theorem pr_le_tailBound (indep : μ.KWiseUniform θ) (S : Finset ι) (range : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1) {c : ℝ} (c0 : 0 ≤ c)
    (mean : ∑ i ∈ S, (unif M).ex (f i) + c = ν) {s : ℚ} (sign : s * s = 1) (x : ℚ) :
    μ.pr (fun y => 0 ≤ (s : ℝ) * (x - (∑ i ∈ S, f i (y i) + c))) ≤ tailBound s θ ν x := by
  classical
  unfold tailBound
  split_ifs with beyond
  swap
  · simpa using μ.pr_le_one _
  have cast (h : ℕ) : ((charlier ν x h : ℚ) : ℝ) = charlier (ν : ℝ) x h := map_charlier ν x (Rat.castHom ℝ) h
  obtain ⟨F, small, nonneg, ⟨b, b0, tangent⟩, value⟩ := exists_tail_polynomial (ν := ν) (s := s) (x := x) (n := θ / 2)
    (by exact_mod_cast beyond.1) (by exact_mod_cast sign) fun h le => by
      rw [← cast]
      exact_mod_cast beyond.2 h (List.mem_range.2 (by omega))
  obtain ⟨L, poisson, le⟩ := ex_le_poisson indep S range c0 (F := F) (by omega)
    (ψ := fun y => if 0 ≤ (s : ℝ) * (x - (∑ i ∈ S, f i (y i) + c)) then 1 else 0) fun y => by
      split_ifs with tail
      · exact ⟨1 + b * s * x, -b * s, fun u => by linarith [tangent u], by linarith [mul_nonneg b0 tail]⟩
      · exact ⟨0, 0, by simpa using nonneg, by simp⟩
  rw [Law.pr_eq]
  refine le.trans_eq ?_
  rw [value (θ + 1) (by omega) L (mean ▸ poisson), charlierKernel]
  push_cast [cast]
  rfl

/-- **The lower tail.** Scale the terms down until the mean is `ν`. -/
theorem pr_sum_le (indep : μ.KWiseUniform θ) (S : Finset ι) (range : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1)
    (mean : ν ≤ ∑ i ∈ S, (unif M).ex (f i)) (x : ℚ) : μ.pr (fun y => ∑ i ∈ S, f i (y i) ≤ x) ≤ lowerTail θ ν x := by
  by_cases pos : 0 < ν
  swap
  · simpa [lowerTail, tailBound, pos] using μ.pr_le_one _
  have pos' : (0 : ℝ) < ν := by exact_mod_cast pos
  obtain ⟨k, k0, k1, scaled⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ k * ∑ i ∈ S, (unif M).ex (f i) = ν :=
    ⟨_, div_nonneg pos'.le (by linarith), (div_le_one (by linarith)).2 mean, div_mul_cancel₀ _ (by linarith)⟩
  refine (μ.pr_mono fun y low => ?_).trans (pr_le_tailBound (f := fun i a => k * f i a) indep S
    (fun i a => ⟨mul_nonneg k0 (range i a).1, mul_le_one₀ k1 (range i a).1 (range i a).2⟩) le_rfl
    (by simpa [Law.ex_const_mul, ← Finset.mul_sum] using scaled) (one_mul 1) x)
  have := mul_le_of_le_one_left (sum_nonneg (s := S) fun i _ => (range i (y i)).1) k1
  rw [← Finset.mul_sum]
  push_cast
  linarith

/-- **The upper tail.** Add a constant so that the mean is `ν`. -/
theorem pr_le_sum (indep : μ.KWiseUniform θ) (S : Finset ι) (range : ∀ i a, 0 ≤ f i a ∧ f i a ≤ 1)
    (mean : ∑ i ∈ S, (unif M).ex (f i) ≤ ν) (x : ℚ) : μ.pr (fun y => x ≤ ∑ i ∈ S, f i (y i)) ≤ upperTail θ ν x := by
  refine (μ.pr_mono fun y high => ?_).trans
    (pr_le_tailBound indep S range (sub_nonneg.2 mean) (add_sub_cancel _ _) (s := -1) (by norm_num) x)
  push_cast
  linarith

end ConcreteGap
