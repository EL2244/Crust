import BrokenDesigns.Counts

/-!
# The probabilities of Section 5

They are over sets of four proposals. They are stated as rates, and we first confirm that a rate is a probability.
-/

open Finset ProbabilityTheory

namespace BrokenDesigns

variable {α : Type}

/-- The rate of a property in `S` is its probability under the uniform distribution on `S`. -/
theorem rate_eq_uniformOn [MeasurableSpace α] [MeasurableSingletonClass α] (P : α → Bool) (S : Finset α) :
    rate P S = (uniformOn (S : Set α)).real {x | P x} := by
  classical
  have event : (S : Set α) ∩ {x | P x} = ({x ∈ S | P x} : Finset α) := (coe_filter _ _).symm
  rw [MeasureTheory.measureReal_def, ← uniformOn_inter_self S.finite_toSet, event, uniformOn_apply_finset,
    inter_eq_right.2 (filter_subset _ _)]
  simp [rate]

/-! ## One in ten

The three foreshadowed breaks are special, which leaves 226 special proposals among 400. There are about a billion ways to
choose four, too many to go through. The fraction in which all four are special is `C(226, 4) / C(400, 4) = 0.1007…`.
For the recent proposals it is `C(49, 4) / C(82, 4) = 0.1211…`. -/

/-- The probability that `k` members drawn without replacement all have a property. -/
theorem rate_powersetCard {P : α → Bool} {S : Finset α} {m n : ℕ} (h : count P S = (m, n)) (k : ℕ) :
    rate (fun T : Finset α => ∀ x ∈ T, P x) (S.powersetCard k) = m.choose k / n.choose k := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have all : {T ∈ S.powersetCard k | decide (∀ x ∈ T, P x)} = {x ∈ S | P x}.powersetCard k := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_iff, decide_eq_true_eq]
    grind
  rw [rate, all, card_powersetCard, card_powersetCard]

/-- Setting aside members that have the property lowers both numbers of a count. -/
theorem count_sdiff [DecidableEq α] {P : α → Bool} {S F : Finset α} {m n : ℕ} (h : count P S = (m, n))
    (sub : ∀ x ∈ F, x ∈ S ∧ P x) : count P (S \ F) = (m - #F, n - #F) := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  have rest : {x ∈ S \ F | P x} = {x ∈ S | P x} \ F := by grind
  rw [count, rest, card_sdiff_of_subset fun x hx => mem_filter.2 (sub x hx), card_sdiff_of_subset fun x hx => (sub x hx).1]

theorem one_in_ten : OneInTen := by
  have standing : count Design.special {d ∈ proposals | ¬ d.broken ∨ d.brokenIn 2026} = (229, 403) := by decide +kernel
  have recent : count Design.special {d ∈ {d ∈ proposals | ¬ d.broken ∨ d.brokenIn 2026} | 2024 ≤ d.year} = (49, 82) := by
    decide +kernel
  refine ⟨standing, fun foreshadowed sub three => ?_, recent, ?_⟩
  · have remaining := count_sdiff (F := foreshadowed) standing fun d hd =>
      have ⟨proposal, fell⟩ := mem_filter.1 (sub hd)
      ⟨mem_filter.2 ⟨proposal, .inr fell⟩, breaks_of_2026.2.2.1 d proposal fell⟩
    rw [percent, rate_powersetCard remaining, three, Nat.choose_eq_descFactorial_div_factorial,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · rw [percent, rate_powersetCard recent, Nat.choose_eq_descFactorial_div_factorial,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

end BrokenDesigns
