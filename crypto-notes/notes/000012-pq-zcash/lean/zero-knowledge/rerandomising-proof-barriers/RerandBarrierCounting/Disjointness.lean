import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
/-! Fresh indices: at most |Z| indices are fresh, and a uniform independent index is fresh with probability at most q / N. -/
namespace RerandBarriers.FreshIndex
open Finset Classical
variable {α : Type*} {N : ℕ}

/-- P_j ∩ Z is not within P_0 ∪ .. ∪ P_{j-1} -/
def Fresh (Z : Finset α) (P : Fin N → Set α) (j : Fin N) : Prop :=
  ¬ (P j ∩ (Z : Set α) ⊆ {x | ∃ i, i < j ∧ x ∈ P i})

theorem fresh_card_le (Z : Finset α) (P : Fin N → Set α) :
    (univ.filter (Fresh Z P)).card ≤ Z.card := by
  have hex : ∀ j, Fresh Z P j → ∃ x, x ∈ P j ∧ x ∈ Z ∧ ∀ i, i < j → x ∉ P i := by
    intro j hj
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hj
    exact ⟨x, hx.1, hx.2, fun i hi hxi => hn ⟨i, hi, hxi⟩⟩
  by_cases he : (univ.filter (Fresh Z P)) = ∅
  · simp [he]
  obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨x0, -⟩ := hex j0 (mem_filter.mp hj0).2
  have : Nonempty α := ⟨x0⟩
  choose! f hf using hex
  refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun i hi j hj e => ?_)
  · exact (hf j (mem_filter.mp (mem_coe.mp hj)).2).2.1
  · have hi' := hf i (mem_filter.mp (mem_coe.mp hi)).2
    have hj' := hf j (mem_filter.mp (mem_coe.mp hj)).2
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (e ▸ hi'.1) (hj'.2.2 i h)
    · exact h
    · exact absurd (e ▸ hj'.1) (hi'.2.2 j h)

/-- (Z, P) any joint law μ on a finite space, |Z| ≤ q, J uniform and independent -/
theorem indexGuess {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (h0 : ∀ ω, 0 ≤ μ ω) (h1 : ∑ ω, μ ω = 1)
    (Z : Ω → Finset α) (P : Ω → Fin N → Set α) (q : ℕ) (hq : ∀ ω, (Z ω).card ≤ q) :
    ∑ ω, ∑ j : Fin N, (if Fresh (Z ω) (P ω) j then μ ω * (1 / (N : ℝ)) else 0) ≤ (q : ℝ) / N := by
  calc ∑ ω, ∑ j : Fin N, (if Fresh (Z ω) (P ω) j then μ ω * (1 / (N : ℝ)) else 0)
      ≤ ∑ ω, μ ω * ((q : ℝ) / N) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have h : ((univ.filter (Fresh (Z ω) (P ω))).card : ℝ) ≤ q := by
          exact_mod_cast (fresh_card_le _ _).trans (hq ω)
        have := h0 ω
        calc _ ≤ (q : ℝ) * (μ ω * (1 / (N : ℝ))) := by gcongr
          _ = _ := by ring
    _ = (q : ℝ) / N := by rw [← Finset.sum_mul, h1, one_mul]

/-- The count is attained: if each P_j is a new point of Z, every index is fresh. -/
theorem all_fresh (j : Fin N) : Fresh (univ : Finset (Fin N)) (fun i => {i}) j := fun h => by
  obtain ⟨i, hi, e⟩ := h (show j ∈ ({j} : Set (Fin N)) ∩ (univ : Finset (Fin N)) by simp)
  exact hi.ne' e

#print axioms all_fresh
#print axioms fresh_card_le
#print axioms indexGuess
end RerandBarriers.FreshIndex
