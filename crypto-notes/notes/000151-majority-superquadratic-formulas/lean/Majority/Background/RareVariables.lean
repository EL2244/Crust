import Majority.Background.FormulaSize
import Shared.Probability.Concentration.WithoutReplacement

/-!
# Keeping a few rare variables

If we fix all but r of the n variables of a formula, and choose these well, at most a fraction r / n of its leaves
remain.
-/

namespace Majority
open Complexity Finset

variable {ι κ : Type}

private theorem isMonotone_subst {G : ι → DeMorganFormula κ} (hG : ∀ i, (G i).IsMonotone) {F : DeMorganFormula ι}
    (h : F.IsMonotone) : (F.subst G).IsMonotone := by
  induction F with
  | const => trivial
  | lit i c => cases h; exact hG i
  | and F F' hF hF' | or F F' hF hF' => exact ⟨hF h.1, hF' h.2⟩

variable [Fintype ι]

/-- Some `r` of the numbers are no more than their share of the total, since that is what `r` random ones come to. -/
private theorem exists_light_subset (c : ι → ℕ) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ S : Finset ι, #S = r ∧ Fintype.card ι * ∑ i ∈ S, c i ≤ r * ∑ i, c i := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨∅, by simpa [eq_comm] using hr, by simp⟩
  have ne : (powersetCard r (univ : Finset ι)).Nonempty := powersetCard_nonempty.2 hr
  obtain ⟨S, hS, light⟩ := (unifOn _ ne).exists_mem_le_ex fun S => ∑ i ∈ S, (c i : ℝ)
  rw [support_unifOn, mem_powersetCard_univ] at hS
  rw [ex_subset_sum, ex_unif, ← mul_div_assoc, le_div_iff₀' (by positivity)] at light
  exact ⟨S, hS, by exact_mod_cast light⟩

variable [DecidableEq ι]

/-- The number of leaves that carry the variable `i`. -/
private def occurrences (i : ι) : DeMorganFormula ι → ℕ
  | .const _ => 0
  | .lit j _ => if j = i then 1 else 0
  | .and F G | .or F G => occurrences i F + occurrences i G

private theorem sum_occurrences (F : DeMorganFormula ι) : ∑ i, occurrences i F = F.size := by
  induction F <;> simp [occurrences, DeMorganFormula.size, sum_add_distrib, *]

private theorem size_subst (G : ι → DeMorganFormula κ) (F : DeMorganFormula ι) :
    (F.subst G).size = ∑ i, occurrences i F * (G i).size := by
  induction F with
  | lit i c => cases c <;> simp [DeMorganFormula.subst, occurrences]
  | _ => simp [DeMorganFormula.subst, occurrences, DeMorganFormula.size, add_mul, sum_add_distrib, *]

/-- Keep `r` variables that have at most their share of the leaves of `F`, and set the others to `b`. The map `pad` puts
the fixed bits back into an input. -/
theorem exists_rare_variables (F : DeMorganFormula ι) (b : Bool) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    ∃ (G : DeMorganFormula (Fin r)) (pad : (Fin r → Bool) → ι → Bool),
      (∀ y, ones (pad y) = ones y + if b then Fintype.card ι - r else 0) ∧ (∀ y, G.eval y = F.eval (pad y)) ∧
      (F.IsMonotone → G.IsMonotone) ∧ Fintype.card ι * G.size ≤ r * F.size := by
  obtain ⟨S, card, light⟩ := exists_light_subset (occurrences · F) hr
  let e : S ≃ Fin r := S.equivFinOfCardEq card
  let σ (i : ι) : DeMorganFormula (Fin r) := if h : i ∈ S then .lit (e ⟨i, h⟩) true else .const b
  refine ⟨F.subst σ, fun y i => (σ i).eval y, fun y => ?_, F.eval_subst σ, isMonotone_subst fun i => ?_, ?_⟩
  · simp only [ones_eq_card, card_filter]
    rw [← sum_add_sum_compl S, ← sum_coe_sort S, ← e.sum_comp]
    refine congrArg₂ _ (sum_congr rfl fun i _ => by simp [σ, DeMorganFormula.eval]) ?_
    rw [sum_congr rfl (g := fun _ => if b then 1 else 0) fun i hi => by simp [σ, DeMorganFormula.eval, mem_compl.1 hi]]
    cases b <;> simp [card_compl, card]
  · by_cases h : i ∈ S <;> simp [σ, h, DeMorganFormula.IsMonotone]
  · have size (i : ι) : (σ i).size = if i ∈ S then 1 else 0 := by by_cases h : i ∈ S <;> simp [σ, h, DeMorganFormula.size]
    simpa [size_subst, size, sum_occurrences] using light

end Majority
