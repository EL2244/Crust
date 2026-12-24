import Shared.Probability.Basic

/-!
# Markov's inequality, for counting and for random samples

A random sample keeps each element independently. Given that it keeps one set, it keeps the sets that are disjoint from that
one no more often than before. So it rarely keeps many more of them than expected.
-/

namespace OneKey.Counting
open Finset

variable {β γ : Type}

theorem card_filter_mul_le_sum [Fintype β] (s : Finset β) (g : β → ℕ) (P : β → Prop) [DecidablePred P] {b : ℝ}
    (h : ∀ x, P x → b ≤ g x) : #{x ∈ s | P x} * b ≤ (∑ x, g x : ℕ) :=
  calc #{x ∈ s | P x} * b = ∑ _x ∈ s with P _x, b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ s with P x, (g x : ℝ) := sum_le_sum fun x hx => h x (mem_filter.1 hx).2
    _ ≤ (∑ x, g x : ℕ) := by exact_mod_cast sum_le_sum_of_subset (subset_univ _)

/-- Few values are taken often. -/
theorem card_mul_le_of_fibres [DecidableEq γ] {H : Finset β} {g : β → γ} {V : Finset γ} {d : ℝ}
    (h : ∀ e ∈ V, d ≤ #{f ∈ H | g f = e}) : #V * d ≤ #H :=
  calc #V * d = ∑ _e ∈ V, d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ V, (#{f ∈ H | g f = e} : ℝ) := sum_le_sum h
    _ ≤ #H := by exact_mod_cast (sum_card_fiberwise_eq_card_filter H V g).trans_le (card_filter_le _ _)

/-- The largest fibre is at least as large as the average. -/
theorem exists_large_fibre [DecidableEq γ] {H : Finset β} (ne : H.Nonempty) (g : β → γ) {T : Finset γ}
    (into : ∀ f ∈ H, g f ∈ T) : ∃ f₀ ∈ H, #H ≤ #{f ∈ H | g f = g f₀} * #T := by
  obtain ⟨f₀, h₀, best⟩ := H.exists_max_image (fun f₀ => #{f ∈ H | g f = g f₀}) ne
  exact ⟨f₀, h₀, (card_le_mul_card_image H _ (forall_mem_image.2 best)).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.2 into)))⟩

/-- A random set that keeps each `x ∈ T` independently with probability `p x`. -/
def IsSample (μ : Law (Finset β)) (T : Finset β) (p : β → ℝ) : Prop := ∀ R ⊆ T, μ.pr (R ⊆ ·) = ∏ x ∈ R, p x

theorem exists_isSample (T : Finset β) {p : β → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) : ∃ μ, IsSample μ T p := by
  classical
  refine ⟨(Law.pi fun x : T => coin (p x)).map fun b => {x ∈ T | ∀ h : x ∈ T, b ⟨x, h⟩}, fun R sub => ?_⟩
  have one (x : β) : ((coin (p x)).pr fun b => x ∈ R → b) = if x ∈ R then p x else 1 := by
    by_cases h : x ∈ R
    · simpa [h] using pr_coin (hp x).1 (hp x).2
    · simp [h]
  have kept (b : T → Bool) : R ⊆ {x ∈ T | ∀ h : x ∈ T, b ⟨x, h⟩} ↔ ∀ x : T, x.1 ∈ R → b x := by
    simp only [subset_iff, mem_filter]
    exact ⟨fun h x hx => (h hx).2 x.2, fun h x hx => ⟨sub hx, fun hT => h ⟨x, hT⟩ hx⟩⟩
  rw [Law.pr_map, Law.pr_congr _ kept, Law.pr_pi_forall _ fun (x : T) (b : Bool) => x.1 ∈ R → b]
  simp only [one]
  rw [prod_coe_sort T fun x => if x ∈ R then p x else 1, prod_ite_mem, inter_eq_right.2 sub]

variable [DecidableEq β] {μ : Law (Finset β)} {T R₀ : Finset β} {p : β → ℝ}

theorem IsSample.pr_both_le (hμ : IsSample μ T p) (h₀ : R₀ ⊆ T) {R : Finset β} (hR : R ⊆ T) :
    (μ.pr fun ω => R₀ ⊆ ω ∧ R ⊆ ω) ≤ μ.pr (R₀ ⊆ ·) * ((if ¬Disjoint R₀ R then 1 else 0) + ∏ x ∈ R, p x) := by
  split_ifs with apart
  · rw [zero_add, hμ R₀ h₀, ← prod_union apart, ← hμ _ (union_subset h₀ hR)]
    exact μ.pr_mono fun _ => union_subset_iff.2
  · exact (μ.pr_mono fun _ => And.left).trans
      (le_mul_of_one_le_right (μ.pr_nonneg _) (le_add_of_nonneg_right (hμ R hR ▸ μ.pr_nonneg _)))

/-- Let `Z` count some of the sets `R g` that the sample keeps. If at most `a` of these sets meet `R₀`, and at most `b` are
kept on average, then `Z` rarely exceeds `8 (a + b)`, even given that `R₀` is kept. -/
theorem IsSample.pr_many_le (hμ : IsSample μ T p) (h₀ : R₀ ⊆ T) (G : Finset γ) (R : γ → Finset β) {Z : Finset β → ℕ}
    {a b : ℝ} (pos : 0 < a + b) (hR : ∀ g ∈ G, R g ⊆ T) (hZ : ∀ ω, Z ω ≤ #{g ∈ G | R g ⊆ ω})
    (meet : #{g ∈ G | ¬Disjoint R₀ (R g)} ≤ a) (mean : ∑ g ∈ G, ∏ x ∈ R g, p x ≤ b) :
    (μ.pr fun ω => R₀ ⊆ ω ∧ 8 * (a + b) < Z ω) ≤ μ.pr (R₀ ⊆ ·) / 8 := by
  have expected : (μ.ex fun ω => #{g ∈ G | R₀ ⊆ ω ∧ R g ⊆ ω}) ≤ μ.pr (R₀ ⊆ ·) * (a + b) := by
    rw [μ.ex_card_filter G fun g ω => R₀ ⊆ ω ∧ R g ⊆ ω]
    refine (sum_le_sum fun g hg => hμ.pr_both_le h₀ (hR g hg)).trans ?_
    rw [← mul_sum, sum_add_distrib, sum_boole]
    exact mul_le_mul_of_nonneg_left (add_le_add meet mean) (μ.pr_nonneg _)
  calc _ ≤ μ.pr fun ω => 8 * (a + b) ≤ #{g ∈ G | R₀ ⊆ ω ∧ R g ⊆ ω} :=
        μ.pr_mono fun ω h => h.2.le.trans (by simpa only [h.1, true_and, Nat.cast_le] using hZ ω)
    _ ≤ _ := μ.pr_ge_le (fun _ => Nat.cast_nonneg _) (by positivity)
    _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

end OneKey.Counting
