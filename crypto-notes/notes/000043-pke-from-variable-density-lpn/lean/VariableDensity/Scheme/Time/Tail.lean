import VariableDensity.Scheme.Time.Stream

/-!
# Expected time from a tail bound

Suppose that every `τ` steps halve the distance between what a machine has output and the law `μ`. Then it draws exactly
from `μ`, in expected time `2 τ`.
-/

noncomputable section
namespace VariableDensity
open Complexity.WordRAM Finset MeasureTheory
open scoped ENNReal

variable {M : Machine} {x : List ℕ} {μ : Law (List ℕ)} {τ T T' : ℕ}

theorem Draws.mono (h : Draws M x μ T) (le : T ≤ T') : Draws M x μ T' := ⟨h.output, h.time.trans (Nat.cast_le.2 le)⟩

/-- Divide the time into periods of `τ` steps. A run costs at most `τ` for each period that it enters. -/
theorem runningTime_le_periods (pos : 0 < τ) (r : ℕ → ℕ) :
    runningTime M x r ≤ ∑' k, (running M x (k * τ)).indicator (fun _ => (τ : ℝ≥0∞)) r := by
  classical
  by_cases halts : ∃ k y, Halts M x r y (k * τ)
  · calc (runningTime M x r : ℝ≥0∞) ≤ (Nat.find halts * τ : ℕ) := ENat.toENNReal_mono (runningTime_le (Nat.find_spec halts))
      _ = ∑ _ ∈ range (Nat.find halts), (τ : ℝ≥0∞) := by simp
      _ = ∑ k ∈ range (Nat.find halts), (running M x (k * τ)).indicator (fun _ => (τ : ℝ≥0∞)) r :=
          sum_congr rfl fun k early => (ite_eq_left (Nat.find_min halts (mem_range.1 early))).symm
      _ ≤ _ := ENNReal.sum_le_tsum _
  · have forever (k : ℕ) : r ∈ running M x (k * τ) := not_exists.1 halts k
    simp [forever, pos.ne']

theorem draws_of_tail (pos : 0 < τ)
    (tail : ∀ k E, μ.pr E ≤ (randomWords (M.wordLength x)).real {r | ∃ y, E y ∧ Halts M x r y (k * τ)} + (1 / 2) ^ k) :
    Draws M x μ (2 * τ) where
  output y := by
    -- In the limit every event has at least the right probability. This holds for its complement too.
    have limit (E : List ℕ → Prop) (A : Set (ℕ → ℕ)) (covers : ∀ r y t, E y → Halts M x r y t → r ∈ A) :
        μ.pr E ≤ (randomWords (M.wordLength x)).real A := le_of_forall_pos_lt_add fun ε ε_pos =>
      let ⟨k, small⟩ := exists_pow_lt_of_lt_one ε_pos one_half_lt_one
      (tail k E).trans_lt (add_lt_add_of_le_of_lt (measureReal_mono fun r ⟨y, mem, halts⟩ => covers r y _ mem halts) small)
    have others := limit (¬· = y) {r | ∃ t, Halts M x r y t}ᶜ fun _ _ _ ne halts ⟨_, halts'⟩ => ne (halts.unique halts')
    rw [Law.pr_not, probReal_compl_eq_one_sub (by measurability), sub_le_sub_iff_left] at others
    exact others.antisymm (limit (· = y) _ fun _ _ t eq halts => ⟨t, eq ▸ halts⟩)
  time := by
    have rare (k : ℕ) : randomWords (M.wordLength x) (running M x (k * τ)) ≤ 2⁻¹ ^ k := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ← Measure.real, running,
        probReal_compl_eq_one_sub (measurableSet_running _).of_compl]
      simpa [add_comm] using tail k fun _ => True
    calc _ ≤ _ := lintegral_mono (runningTime_le_periods pos)
      _ = ∑' k, τ * randomWords (M.wordLength x) (running M x (k * τ)) := by
          rw [lintegral_tsum fun k => aemeasurable_const.indicator (measurableSet_running _)]
          simp only [lintegral_indicator_const (measurableSet_running _)]
      _ ≤ ∑' k, τ * (2⁻¹ : ℝ≥0∞) ^ k := by gcongr with k; exact rare k
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm, Nat.cast_mul, Nat.cast_two]

end VariableDensity
