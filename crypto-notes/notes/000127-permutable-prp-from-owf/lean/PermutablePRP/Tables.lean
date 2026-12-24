import PermutablePRP.Tables.Locality
import PermutablePRP.Tables.Search
import PermutablePRP.Tables.Uniform

/-!
# A permutation made of counts (Section 7)

Draw a permutation as dots in a grid, and count the dots in the rectangles of every shape. There is no cryptography here, only
four facts about the 2 × 2 tables of these counts.

1. Any choice of tables, from large rectangles to small, gives a permutation (`Rule.perm_eq_iff`, in `Tables/Bijection`).
2. Hypergeometric choices give a uniform one (`randomPerm_eq_unif`, in `Tables/Uniform`).
3. One value is found by drawing `n²` tables (`Rule.search_eq` and `Rule.length_search`, in `Tables/Search`).
4. Moving few dots changes few tables (`table_unchanged`, in `Tables/Locality`).

Here is the last fact for the case that gives the paper its title.
-/

noncomputable section
namespace PermutablePRP
open Equiv Finset

/-- A swap of two outputs, however far apart, changes at most `4 n²` tables. -/
theorem swap_changes_few {N : ℕ} (π : Perm (Fin N)) (y y' : Fin N) :
    #{r ∈ rects N | tableAt (count (swap y y' * π)) r ≠ tableAt (count π) r} ≤ 4 * width N ^ 2 := by
  let A : Finset (Fin N) := {π.symm y, π.symm y'}
  have two : #A ≤ 2 := card_le_two
  have agree (x : Fin N) (h : x ∉ A) : (swap y y' * π) x = π x := by
    simp only [A, mem_insert, mem_singleton, not_or, π.eq_symm_apply] at h
    exact swap_apply_of_ne_of_ne h.1 h.2
  calc _ ≤ #(touched A (A.image π)) := card_le_card fun r h => by
        rw [mem_filter] at h
        exact not_not.1 (mt (table_unchanged agree) h.2)
    _ ≤ #A * #(A.image π) * width N ^ 2 := card_touched_le
    _ ≤ 2 * 2 * width N ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul two (card_image_le.trans two))

end PermutablePRP
