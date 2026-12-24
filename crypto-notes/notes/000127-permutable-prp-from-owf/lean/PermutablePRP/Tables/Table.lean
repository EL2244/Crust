import Shared.Complexity.PolyTime.Binary.Nat
import Shared.Probability.Definitions

/-!
# Tables and their margins

A 2 × 2 table counts the dots in the four quarters of a rectangle. Once its margins are known, one number is left to choose.
-/

noncomputable section
namespace PermutablePRP
open Complexity

/-- A 2 × 2 contingency table. -/
@[ext] structure Table where
  (t₀₀ t₀₁ t₁₀ t₁₁ : ℕ)
deriving DecidableEq

/-- Two row sums and two column sums. -/
@[ext] structure Margins where
  (r₀ r₁ s₀ s₁ : ℕ)
deriving DecidableEq

/-- Tables and margins are written in binary. -/
instance : Coded Table := .comap (fun T => (Binary.mk T.t₀₀, Binary.mk T.t₀₁, Binary.mk T.t₁₀, Binary.mk T.t₁₁))
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

instance : Coded Margins := .comap (fun m => (Binary.mk m.r₀, Binary.mk m.r₁, Binary.mk m.s₀, Binary.mk m.s₁))
  fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- The margins of a table. -/
def Table.margins (T : Table) : Margins := ⟨T.t₀₀ + T.t₀₁, T.t₁₀ + T.t₁₁, T.t₀₀ + T.t₁₀, T.t₀₁ + T.t₁₁⟩

namespace Margins
variable (m : Margins)

/-- The number of dots. -/
def total : ℕ := m.r₀ + m.r₁

/-- The rows and the columns agree on the total. -/
def Balanced : Prop := m.r₀ + m.r₁ = m.s₀ + m.s₁

/-- The table with the margins `m` whose top left entry is `z`, or as near to `z` as the margins allow. -/
def table (z : ℕ) : Table :=
  let z := max (m.r₀ - m.s₁) (min z (min m.r₀ m.s₀))
  ⟨z, m.r₀ - z, m.s₀ - z, m.s₁ + z - m.r₀⟩

end Margins

/-- Any balanced margins fit a table, whatever number is chosen. -/
theorem Margins.Balanced.margins_table {m : Margins} (h : m.Balanced) (z : ℕ) : (m.table z).margins = m := by
  unfold Balanced at h
  ext <;> simp only [table, Table.margins] <;> omega

theorem Table.balanced (T : Table) : T.margins.Balanced := by simp only [Margins.Balanced, margins]; omega

/-- A table is determined by its margins and its top left entry. -/
@[simp] theorem Table.table_margins (T : Table) : T.margins.table T.t₀₀ = T := by
  ext <;> simp only [Margins.table, margins] <;> omega

end PermutablePRP
