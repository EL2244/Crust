import PermutablePRP.Tables.Table
import Shared.Cryptography.Basic
import Shared.LinearAlgebra.Binomial

/-! # The hypergeometric distribution, and what it means to sample it -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Nat

/-- Formula (7.1): the probability of `T` when the occupied rows and columns are paired at random. -/
def Table.probability (T : Table) : ℝ :=
  (T.margins.r₀ ! * T.margins.r₁ ! * (T.margins.s₀ ! * T.margins.s₁ !) : ℝ) /
    (T.margins.total ! * (T.t₀₀ ! * T.t₀₁ ! * (T.t₁₀ ! * T.t₁₁ !)))

namespace Sampling

/-- The same probability, as that of choosing which of the dots go on the left. -/
theorem probability_eq_choose (T : Table) : T.probability =
    (T.margins.r₀.choose T.t₀₀ * T.margins.r₁.choose T.t₁₀ : ℕ) / (T.margins.total.choose T.margins.s₀ : ℝ) := by
  rw [Table.probability, show T.margins.total = T.margins.s₀ + T.margins.s₁ from T.balanced]
  simp only [Table.margins, cast_mul, cast_add_choose]
  field_simp

/-- Some table with the margins `m` has the top left entry `z`. -/
abbrev Fits (m : Margins) (z : ℕ) : Prop := z ≤ m.r₀ ∧ z ≤ m.s₀ ∧ m.r₀ ≤ m.s₁ + z

/-- The distribution of the top left entry. The probabilities add up to one by Vandermonde's identity. -/
def corner (m : Margins) : Law ℕ :=
  if h : m.s₀ ≤ m.total then
    .ofFinset (.range (m.s₀ + 1)) (fun z => (m.r₀.choose z * m.r₁.choose (m.s₀ - z) : ℕ) / (m.total.choose m.s₀ : ℝ))
      (fun _ _ => by positivity) <| by
        rw [← Finset.sum_div, ← cast_sum, ← add_choose_eq_sum_range]
        exact div_self (cast_pos.2 (choose_pos h)).ne'
  else .pure 0

theorem mass_corner {m : Margins} (h : m.Balanced) (z : ℕ) :
    (corner m).mass z = if Fits m z then (m.table z).probability else 0 := by
  have same : m.r₀ + m.r₁ = m.s₀ + m.s₁ := h
  rw [corner, dite_eq_left (by unfold Margins.total; omega), Law.mass_ofFinset, probability_eq_choose, h.margins_table]
  simp only [Finset.mem_range]
  split_ifs with le fits fits
  · rw [show (m.table z).t₀₀ = z by simp only [Margins.table]; omega,
      show (m.table z).t₁₀ = m.s₀ - z by simp only [Margins.table]; omega]
  · rcases (by omega : m.r₀ < z ∨ m.r₁ < m.s₀ - z) with lt | lt <;> simp [choose_eq_zero_of_lt lt]
  · omega
  · rfl

end Sampling

/-- The hypergeometric distribution on the tables with the margins `m`. -/
def hypergeometric (m : Margins) : Law Table := (Sampling.corner m).map m.table

theorem mass_hypergeometric {m : Margins} (h : m.Balanced) (T : Table) :
    (hypergeometric m).mass T = if T.margins = m then T.probability else 0 := by
  rw [hypergeometric, Law.mass_map]
  split_ifs with same
  · subst same
    have fits : Sampling.Fits T.margins T.t₀₀ := by simp only [Sampling.Fits, Table.margins]; omega
    refine Eq.trans ?_ (((Sampling.mass_corner h T.t₀₀).trans (ite_eq_left fits)).trans (congrArg _ T.table_margins))
    refine Law.pr_congr_support _ fun z hz => ⟨fun eq => ?_, fun eq => eq ▸ T.table_margins⟩
    have : Sampling.Fits T.margins z := by
      by_contra no
      exact Law.mem_support.1 hz ((Sampling.mass_corner h z).trans (ite_eq_right no))
    have entry := congrArg Table.t₀₀ eq
    simp only [Margins.table] at entry
    omega
  · exact Law.pr_eq_zero _ fun z eq => same (eq ▸ h.margins_table z)

/-- What Lemma 7.1 provides. Given `n`, `κ`, margins in binary and fair coins, one algorithm draws the top left entry of a
table in polynomial time, and the table is within statistical distance `2 ^ -κ` of the hypergeometric distribution. -/
structure Sampler where
  /-- The number of coins, given `n` and `κ`. -/
  coins : ℕ → ℕ → ℕ
  draw : ∀ n κ, Margins → Str (coins n κ) → ℕ
  efficient_coins : PolyTime fun p : ℕ × ℕ => coins p.1 p.2
  efficient_draw : Efficient fun (p : ℕ × ℕ) (x : Margins × Str (coins p.1 p.2)) => Binary.mk (draw p.1 p.2 x.1 x.2)
  close : ∀ n κ (m : Margins), m.Balanced → m.total ≤ 2 ^ n →
    Close (1 / 2 ^ κ) (law fun ρ => m.table (draw n κ m ρ)) (hypergeometric m)

end PermutablePRP
