import Mathlib

/-! # Elementary facts about words -/

namespace WordEquations

variable {α : Type} {u v x y : List α}

/-- Levi's lemma: two factorizations of a word overlap in a middle piece. -/
theorem levi (h : u ++ v = x ++ y) (le : u.length ≤ x.length) : ∃ w, x = u ++ w ∧ v = w ++ y := by
  obtain ⟨w, rfl⟩ := List.prefix_of_prefix_length_le ⟨v, h⟩ ⟨y, rfl⟩ le
  exact ⟨w, rfl, by simpa using h⟩

/-- Two prefixes of a word agree wherever both have a letter. -/
theorem prefixes_agree (h : u ++ v = x ++ y) {t : ℕ} (hu : t < u.length) (hx : t < x.length) : u[t]? = x[t]? := by
  rw [← List.getElem?_append_left hu (l₂ := v), h, List.getElem?_append_left hx]

/-- The letter that follows a prefix can be read off any longer prefix. -/
theorem letter_after_prefix {a : α} (h : u ++ a :: v = x ++ y) (lt : u.length < x.length) : x[u.length]? = some a := by
  rw [← List.getElem?_append_left lt (l₂ := y), ← h]
  simp

/-- The word `u z = z v` has period `|u|`, so the first letter of `v` is the letter of `u` in position `|z| mod |u|`. -/
theorem letter_of_period {z : List α} (h : u ++ z = z ++ v) (pos : 0 < u.length) :
    u[z.length % u.length]? = v[0]? := by
  have period : (u ++ z).HasPeriod u.length := by simpa [List.HasPeriod] using ⟨v, h.symm⟩
  rw [← List.getElem?_append_left (Nat.mod_lt _ pos) (l₂ := z), period.getElem?_mod _ _ _ (by simpa using pos), h]
  simp [List.getElem?_append_right]

/-- A word commutes with its powers. -/
theorem exists_commuting_power (u : List α) (q : ℕ) : ∃ z, u ++ z = z ++ u ∧ z.length = u.length * q := by
  induction q with
  | zero => exact ⟨[], by simp⟩
  | succ q ih =>
    obtain ⟨z, comm, length⟩ := ih
    exact ⟨z ++ u, by rw [← List.append_assoc, comm], by rw [List.length_append, length, Nat.mul_succ]⟩

end WordEquations
