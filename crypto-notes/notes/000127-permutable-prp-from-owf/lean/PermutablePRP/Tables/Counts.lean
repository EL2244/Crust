import PermutablePRP.Tables.Table
import PermutablePRP.Tables.Words

/-!
# The counts of a permutation (Definition 7.2)

Draw a permutation as a grid with a dot in row `x` and column `π x`. Two strings `u` and `v` mark out the rectangle in which
the rows that begin with `u` cross the columns that begin with `v`.
-/

noncomputable section
namespace PermutablePRP
open Equiv Finset

variable {N n : ℕ} {u v : Word}

/-- A rectangle, given by the prefix of its rows and that of its columns. -/
abbrev Rect : Type := Word × Word

/-- The strings of length `n`. -/
def words (n : ℕ) : Finset Word := (List.finite_length_eq Bool n).toFinset

@[simp] theorem mem_words : u ∈ words n ↔ u.length = n := Set.Finite.mem_toFinset _

/-- The paper's `V²`: the rectangles that can be halved both ways, and so have a table. -/
def rects (N : ℕ) : Finset Rect := (range (width N)).biUnion words ×ˢ (range (width N)).biUnion words

theorem mem_rects {r : Rect} : r ∈ rects N ↔ r.1.length < width N ∧ r.2.length < width N := by simp [rects]

/-- A number of dots for each rectangle. -/
abbrev Counts : Type := Word → Word → ℕ

/-- The counts of the four quarters of a rectangle. -/
def tableAt (C : Counts) (r : Rect) : Table :=
  ⟨C (false :: r.1) (false :: r.2), C (false :: r.1) (true :: r.2), C (true :: r.1) (false :: r.2), C (true :: r.1) (true :: r.2)⟩

/-- The counts of its upper, lower, left and right halves. -/
def marginsAt (C : Counts) (r : Rect) : Margins :=
  ⟨C (false :: r.1) r.2, C (true :: r.1) r.2, C r.1 (false :: r.2), C r.1 (true :: r.2)⟩

/-- The entry in row `a` and column `b`. -/
def Table.entry (T : Table) (a b : Bool) : ℕ := bif a then (bif b then T.t₁₁ else T.t₁₀) else (bif b then T.t₀₁ else T.t₀₀)

@[simp] theorem entry_tableAt (C : Counts) (r : Rect) (a b : Bool) : (tableAt C r).entry a b = C (a :: r.1) (b :: r.2) := by
  cases a <;> cases b <;> rfl

/-- The counts add up when a rectangle is halved, as in formula (7.2), and every row and every column has one dot. -/
structure Consistent (N : ℕ) (C : Counts) : Prop where
  rows : ∀ v : Word, v.length ≤ width N → Splits (width N) (C · v)
  columns : ∀ u : Word, u.length ≤ width N → Splits (width N) (C u)
  fullWidth : ∀ u, C u [] = size N u
  fullHeight : ∀ v, C [] v = size N v

namespace Consistent
variable {C : Counts} (h : Consistent N C) {r : Rect}
include h

theorem le (hu : u.length ≤ width N) (hv : v.length ≤ width N) : C u v ≤ N :=
  ((h.rows v hv).le hu).trans (((h.columns [] (Nat.zero_le _)).le hv).trans (by rw [h.fullWidth, size_nil]))

theorem margins_tableAt (hr : r ∈ rects N) : (tableAt C r).margins = marginsAt C r :=
  have ⟨hu, hv⟩ := mem_rects.1 hr
  Margins.ext (h.columns (_ :: r.1) hu _ hv) (h.columns (_ :: r.1) hu _ hv) (h.rows (_ :: r.2) hv _ hu) (h.rows (_ :: r.2) hv _ hu)

theorem balanced (hr : r ∈ rects N) : (marginsAt C r).Balanced := h.margins_tableAt hr ▸ Table.balanced _

theorem total_marginsAt (hr : r ∈ rects N) : (marginsAt C r).total = C r.1 r.2 :=
  h.rows _ (mem_rects.1 hr).2.le _ (mem_rects.1 hr).1

theorem total_le (hr : r ∈ rects N) : (marginsAt C r).total ≤ N :=
  (h.total_marginsAt hr).trans_le (h.le (mem_rects.1 hr).1.le (mem_rects.1 hr).2.le)

end Consistent

/-- The paper's `C_π(u, v)`. -/
def count (π : Perm (Fin N)) : Counts := fun u v => #{x | u <:+ word x ∧ v <:+ word (π x)}

theorem count_symm (π : Perm (Fin N)) (u v : Word) : count π.symm u v = count π v u :=
  card_equiv π.symm fun x => by simp [and_comm]

theorem consistent_count (π : Perm (Fin N)) : Consistent N (count π) := by
  have columns (π : Perm (Fin N)) (u : Word) : Splits (width N) fun v => count π u v := by
    simpa only [filter_filter, count] using splits_card ({x | u <:+ word x} : Finset (Fin N)) π
  have fullWidth (π : Perm (Fin N)) (u : Word) : count π u [] = size N u := by simp [count, size]
  exact ⟨fun v _ => by simpa only [count_symm] using columns π.symm v, fun u _ => columns π u, fullWidth π,
    fun v => by rw [← count_symm, fullWidth]⟩

/-- A piece of row `x` has a dot exactly if it contains column `π x`. -/
theorem count_word (π : Perm (Fin N)) (x : Fin N) (v : Word) : count π (word x) v = if v <:+ word (π x) then 1 else 0 := by
  simp only [count, card_filter, suffix_word_of_length (length_word x), word_inj, ite_and]
  simp

/-- Consistent counts are those of a permutation. -/
theorem Consistent.exists_perm {C : Counts} (h : Consistent N C) :
    ∃ π : Perm (Fin N), ∀ u v : Word, u.length ≤ width N → v.length ≤ width N → count π u v = C u v := by
  -- Each row has one dot, and its column is below `N` because the other columns are empty.
  have row (x : Fin N) : ∃ y : Fin N, ∀ v : Word, v.length = width N → C (word x) v = if v = word y then 1 else 0 := by
    obtain ⟨w, hw, eq⟩ := (h.columns (word x) (by simp)).exists_point (by simp [h.fullWidth])
    obtain ⟨y, rfl⟩ := exists_of_size_pos hw <| calc
      0 < C (word x) w := by simp [eq w hw]
      _ ≤ size N w := h.fullHeight w ▸ (h.rows w hw.le).le (by simp)
    exact ⟨y, eq⟩
  choose f hf using row
  -- No column has two dots.
  have injective : Function.Injective f := fun x x' same => by
    obtain ⟨w, -, eq⟩ := (h.rows (word (f x)) (by simp)).exists_point (by simp [h.fullHeight])
    have only (z : Fin N) (hz : f z = f x) : word z = w := by simpa [hf, hz] using eq (word z)
    exact word_inj.1 ((only x rfl).trans (only x' same.symm).symm)
  let π : Perm (Fin N) := .ofBijective f (Finite.injective_iff_bijective.1 injective)
  have hπ := consistent_count π
  -- The counts agree on single cells, and all others are sums of these.
  refine ⟨π, fun u v hu hv => (hπ.rows v hv).ext (h.rows v hv) (fun u hu => ?_) hu⟩
  refine (hπ.columns u hu.le).ext (h.columns u hu.le) (fun v hv => ?_) hv
  rcases (size N u).eq_zero_or_pos with empty | occupied
  · have := (hπ.columns u hu.le).le hv.le
    have := (h.columns u hu.le).le hv.le
    have := hπ.fullWidth u
    have := h.fullWidth u
    omega
  · obtain ⟨x, rfl⟩ := exists_of_size_pos hu occupied
    simp only [count_word, hf x v hv, suffix_word_of_length hv]
    rfl

end PermutablePRP
