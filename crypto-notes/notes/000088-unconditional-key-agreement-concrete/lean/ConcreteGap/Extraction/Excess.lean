import ConcreteGap.Extraction.Defs
import Shared.Probability.Basic

/-!
# Excess mass, and maps that preserve it

`excess μ s` is the mass of `μ` above the level `s`. A random map that is nearly injective on every small set adds little to
it. To see this, draw a set that contains each outcome with a probability proportional to its mass.
-/

noncomputable section
namespace ConcreteGap
open Finset

variable {α β Ω : Type} [Fintype α] [Fintype β] (μ : Law α) {s : ℝ}

theorem excess_nonneg (s : ℝ) : 0 ≤ excess μ s := sum_nonneg fun _ _ => le_max_right _ _

theorem excess_anti {s s' : ℝ} (h : s ≤ s') : excess μ s' ≤ excess μ s :=
  sum_le_sum fun _ _ => max_le_max (by linarith) le_rfl

theorem excess_eq (s : ℝ) : excess μ s = 1 - ∑ a, min (μ.mass a) s := by
  rw [← μ.sum_mass, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases le_total (μ.mass a) s with h | h <;> simp [h]

theorem excess_le_one (h : 0 ≤ s) : excess μ s ≤ 1 := by
  rw [excess_eq]
  exact sub_le_self _ (sum_nonneg fun a _ => le_min (μ.mass_nonneg a) h)

/-- Only a bad event can contribute to the excess, if no value is too likely without it. -/
theorem excess_le_pr (μ : Law Ω) (Y : Ω → α) (bad : Ω → Prop) (rare : ∀ a, μ.pr (fun ω => Y ω = a ∧ ¬bad ω) ≤ s) :
    excess (μ.map Y) s ≤ μ.pr bad := by
  rw [μ.pr_eq_sum_fiber bad Y]
  refine sum_le_sum fun a _ => max_le ?_ (μ.pr_nonneg _)
  rw [Law.mass_map, ← μ.pr_and_add_pr_and_not _ bad]
  linarith [rare a]

/-- A random set with given probabilities, whose size varies no more than a Poisson variable. -/
theorem exists_random_set {p : α → ℝ} (p0 : ∀ a, 0 ≤ p a) (p1 : ∀ a, p a ≤ 1) :
    ∃ R : Law (Finset α), (∀ a, R.pr (a ∈ ·) = p a) ∧ R.ex (fun A => #A) = ∑ a, p a ∧
      R.ex (fun A => (#A : ℝ) * #A) ≤ (∑ a, p a) ^ 2 + ∑ a, p a := by
  classical
  obtain ⟨R, contains⟩ : ∃ R : Law (Finset α), ∀ T : Finset α, R.pr (fun A => ∀ a ∈ T, a ∈ A) = ∏ a ∈ T, p a := by
    refine ⟨(Law.pi fun a => coin (p a)).map fun x => univ.filter fun a : α => x a = true, fun T => ?_⟩
    simp only [Law.pr_map, mem_filter, mem_univ, true_and]
    rw [Law.pr_pi_forall_mem _ T fun _ b => b = true]
    exact prod_congr rfl fun a _ => by simp [Law.pr_eq, ex_coin (p0 a) (p1 a)]
  have single (a : α) : R.pr (a ∈ ·) = p a := by simpa using contains {a}
  have size (A : Finset α) : (#A : ℝ) = ∑ a, if a ∈ A then 1 else 0 := by simp
  refine ⟨R, single, ?_, ?_⟩
  · simp only [size, Law.ex_sum, ← Law.pr_eq, single]
  · have pair (a b : α) : R.ex (fun A => (if a ∈ A then 1 else 0) * if b ∈ A then 1 else 0) ≤
        p a * p b + if a = b then p a else 0 := by
      simp only [ite_zero_mul_ite_zero, mul_one, ← Law.pr_eq]
      by_cases same : a = b
      · simp [same, single, mul_self_nonneg]
      · simpa [same] using (contains {a, b}).le
    simp only [size, sq, sum_mul_sum, Law.ex_sum]
    refine (sum_le_sum fun a _ => sum_le_sum fun b _ => pair a b).trans_eq ?_
    simp [sum_add_distrib]

/-- **A lossless expander is a lossless condenser.** -/
theorem ex_excess_le_of_expands [DecidableEq β] (ν : Law Ω) (g : Ω → α → β) {ε δ : ℝ} (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ)
    (expands : ∀ A : Finset α, (1 - ε - (#A - 1) * δ) * #A ≤ ν.ex fun ξ => #(A.image (g ξ))) (s0 : 0 < s) :
    ν.ex (fun ξ => excess (μ.map (g ξ)) s) ≤ excess μ s + ε + δ / s := by
  classical
  obtain ⟨R, single, size, square⟩ := exists_random_set (p := fun a => min (μ.mass a) s / s)
    (fun a => div_nonneg (le_min (μ.mass_nonneg a) s0.le) s0.le) fun a => (div_le_one s0).2 (min_le_right _ _)
  have kept : ∑ a, min (μ.mass a) s / s = (1 - excess μ s) / s := by rw [excess_eq, ← sum_div, sub_sub_cancel]
  rw [kept] at size square
  -- The image of the random set accounts for no more than the mass below `s`.
  have image (ξ : Ω) : excess (μ.map (g ξ)) s ≤ 1 - s * R.ex fun A => #(A.image (g ξ)) := by
    have count (A : Finset α) : A.image (g ξ) = ({b | ∃ a ∈ ({a | g ξ a = b} : Finset α), a ∈ A} : Finset β) := by
      ext b
      simp [and_comm]
    simp only [count]
    rw [excess_eq, Law.ex_card_filter, mul_sum, sub_le_sub_iff_left]
    refine sum_le_sum fun b _ => le_min ?_ (mul_le_of_le_one_right s0.le (R.pr_le_one _))
    rw [← le_div_iff₀' s0, Law.mass_map, μ.pr_eq_sum, sum_div]
    exact (R.pr_exists_mem_le _ _).trans
      (sum_le_sum fun a _ => (single a).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) s0.le))
  have large : (1 - ε + δ) * R.ex (fun A => #A) - δ * R.ex (fun A => (#A : ℝ) * #A) ≤
      ν.ex fun ξ => R.ex fun A => #(A.image (g ξ)) := by
    rw [ν.ex_comm, ← R.ex_const_mul, ← R.ex_const_mul, ← R.ex_sub]
    exact R.ex_mono fun A => le_of_eq_of_le (by ring) (expands A)
  have lower := excess_nonneg μ s
  have upper := excess_le_one μ s0.le
  calc ν.ex (fun ξ => excess (μ.map (g ξ)) s) ≤ 1 - s * ν.ex fun ξ => R.ex fun A => #(A.image (g ξ)) := by
        simpa only [Law.ex_sub, Law.ex_const, Law.ex_const_mul] using ν.ex_mono image
    _ ≤ 1 - s * ((1 - ε) * ((1 - excess μ s) / s) - δ * ((1 - excess μ s) / s) ^ 2) := by
        rw [size] at large
        gcongr 1 - s * ?_
        linarith [mul_le_mul_of_nonneg_left square δ0]
    _ = excess μ s + ε * (1 - excess μ s) + δ / s * (1 - excess μ s) ^ 2 := by field_simp; ring
    _ ≤ excess μ s + ε * 1 + δ / s * 1 := by gcongr <;> nlinarith
    _ = excess μ s + ε + δ / s := by ring

end ConcreteGap
