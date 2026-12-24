import Shared.Algebra.Representations.Young.Tableaux
/-!
# Standard tableaux as lattice words

Letter number `j` of the word of a tableau is the row that holds the entry `j`. The top row is row 0. A word of length
`n` is a function `ℕ → ℕ`, of which only the first `n` values matter.
-/
namespace FregeModP.RobinsonSchensted
open Finset
variable {n j j' a b : ℕ} {w w' : ℕ → ℕ}

/-- How often `a` occurs among the first `j` letters of `w`. -/
def occurrences (w : ℕ → ℕ) (j a : ℕ) : ℕ := j.count (w · = a)

@[simp] theorem occurrences_zero : occurrences w 0 a = 0 := Nat.count_zero _

theorem occurrences_succ : occurrences w (j + 1) a = occurrences w j a + if w j = a then 1 else 0 := Nat.count_succ ..

theorem occurrences_mono (h : j ≤ j') : occurrences w j a ≤ occurrences w j' a := Nat.count_monotone _ h

theorem occurrences_eq_zero : occurrences w j a = 0 ↔ ∀ k < j, w k ≠ a := Nat.count_iff_forall_not

theorem occurrences_eq_card {S : Finset (Fin n)} (hS : ∀ k, k ∈ S ↔ w k = a) (hj : j ≤ n) :
    occurrences w j a = #{k ∈ S | k.val < j} := by
  rw [occurrences, Nat.count_eq_card_filter_range]
  refine (card_bij (fun k _ => k.val) (fun k hk => ?_) (fun _ _ _ _ => Fin.ext) fun k hk => ?_).symm
  · simpa [hS, and_comm] using hk
  · rw [mem_filter, mem_range] at hk
    exact ⟨⟨k, by omega⟩, by simp [hS, hk], rfl⟩

/-- If `a` occurs more than `b` times, then one occurrence has exactly `b` others before it. -/
theorem lt_occurrences_iff : b < occurrences w j a ↔ ∃ k < j, w k = a ∧ occurrences w k a = b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.exists_lt_succ_right, ← ih, occurrences_succ]
    split <;> omega

/-- In every prefix, each letter occurs at least as often as the next larger one. -/
def IsLatticeWord (n : ℕ) (w : ℕ → ℕ) : Prop := ∀ j ≤ n, ∀ a, occurrences w j (a + 1) ≤ occurrences w j a

/-- `w` is the word of the tableau `T`. -/
def IsWordOf (w : ℕ → ℕ) (T : StandardTableau n) : Prop := ∀ j : Fin n, (T.cell j).1 = w j

namespace IsWordOf
variable {T T' : StandardTableau n}

/-- The word determines the column of each entry too, because each row is filled from the left. -/
theorem cell_eq (h : IsWordOf w T) (j : Fin n) : T.cell j = (w j, occurrences w j (w j)) := by
  induction j using WellFoundedLT.induction with | _ j ih
  refine Prod.ext (h j) (le_antisymm (not_lt.1 fun far => ?_) (not_lt.1 fun near => ?_))
  · obtain ⟨k, hk, cell⟩ := T.exists_le j (w j, occurrences w j (w j)) ⟨(h j).ge, far.le⟩
    have earlier : k < j := hk.lt_of_ne fun eq => far.ne' (congrArg Prod.snd (eq ▸ cell))
    obtain ⟨row, column⟩ := Prod.mk.inj ((ih k earlier).symm.trans cell)
    exact lt_irrefl _ (lt_occurrences_iff.2 ⟨k, earlier, row, row ▸ column⟩)
  · obtain ⟨k, earlier, row, column⟩ := lt_occurrences_iff.1 near
    have same : T.cell ⟨k, earlier.trans j.2⟩ = T.cell j := by
      rw [ih _ earlier, row, column, ← h j]
    exact earlier.ne (congrArg Fin.val (T.injective same))

theorem unique (h : IsWordOf w T) (h' : IsWordOf w T') : T = T' :=
  StandardTableau.ext (funext fun j => (h.cell_eq j).trans (h'.cell_eq j).symm)

/-- The entries below `j` fill `occurrences w j a` cells of row `a`. -/
theorem lt_occurrences (h : IsWordOf w T) (hj : j ≤ n) :
    b < occurrences w j a ↔ ∃ k : Fin n, k.val < j ∧ T.cell k = (a, b) := by
  simp only [lt_occurrences_iff, h.cell_eq, Prod.mk.injEq, Fin.exists_iff]
  grind

theorem rowLen_eq (h : IsWordOf w T) (a : ℕ) : T.shape.rowLen a = occurrences w n a :=
  YoungDiagram.rowLen_eq fun b => by simp [StandardTableau.mem_shape, h.lt_occurrences le_rfl]

theorem isLatticeWord (h : IsWordOf w T) : IsLatticeWord n w := by
  refine fun j hj a => le_of_forall_lt fun b hb => ?_
  obtain ⟨k, hk, cell⟩ := (h.lt_occurrences hj).1 hb
  obtain ⟨k', hk', above⟩ := T.exists_le k (a, b) (cell ▸ ⟨a.le_succ, le_rfl⟩)
  exact (h.lt_occurrences hj).2 ⟨k', lt_of_le_of_lt hk' hk, above⟩

end IsWordOf

theorem exists_isWordOf (T : StandardTableau n) : ∃ w, IsWordOf w T :=
  ⟨fun j => if h : j < n then (T.cell ⟨j, h⟩).1 else 0, fun j => by simp⟩

/-- Every lattice word is the word of a standard tableau. -/
theorem IsLatticeWord.exists_tableau (h : IsLatticeWord n w) : ∃ T : StandardTableau n, IsWordOf w T := by
  refine ⟨⟨fun j => (w j, occurrences w j (w j)), fun j k same => ?_, ?_⟩, fun _ => rfl⟩
  · obtain ⟨row, column⟩ := Prod.mk.inj same
    rw [row] at column
    exact Fin.ext (Nat.count_injective (p := (w · = w k)) row rfl column)
  · rintro j ⟨a, b⟩ ⟨ha : a ≤ w j, hb : b ≤ occurrences w j (w j)⟩
    have many : b < occurrences w (j + 1) a :=
      calc b < occurrences w (j + 1) (w j) := by rwa [occurrences_succ, ite_eq_left rfl, Nat.lt_succ_iff]
        _ ≤ occurrences w (j + 1) a := antitone_nat_of_succ_le (h (j + 1) j.2) ha
    obtain ⟨k, hk, rfl, rfl⟩ := lt_occurrences_iff.1 many
    exact ⟨⟨k, by omega⟩, Nat.le_of_lt_succ hk, rfl⟩

end FregeModP.RobinsonSchensted
