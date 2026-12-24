import QuantumIdealCipher.Chains.Arcs

/-! # Why thirteen rounds

Suppose that the coordinates off an arc `α` of a cycle are free, and that no entry is useless. An entry off `α` would be
useless if the `d` rounds after it, or before it, were missing. So from a gap of `d` missing rounds, or from a missing
cipher entry, the cycle unravels all the way back to `α`.

If the entries lie on a second arc, and both arcs have at most `d + 3` rounds, then `4d + 5` rounds leave room for such
a gap: 13 = 5 + 5 + 3, and 9 = 4 + 4 + 1.

This is the argument of Section 4, and it takes the place of Lemma 11.5 (a). The file has the counting alone, with no
linear algebra. -/

namespace QuantumIdealCipher.Arc
variable {net : Network} {α β : Arc net} {round : ℕ → Prop} {cipher : Prop} {m j : ℕ}

/-- The `d` rounds from `m` on lie beside the arc. -/
abbrev Avoids (α : Arc net) (m : ℕ) : Prop :=
  (α.last.val ≤ m ∧ m + net.d ≤ α.first.val) ∨ (¬ α.Wraps ∧ (α.last.val ≤ m ∨ m + net.d ≤ α.first.val))

/-- Two short arcs, of which one has the cipher entry, leave a gap of `d` rounds after one or the other. This is what
fixes the number of rounds. -/
theorem exists_gap (hα : α.Short (net.d + 3)) (hβ : β.Short (net.d + 3)) (wraps : α.Wraps) :
    ∃ m, m + net.d ≤ net.r ∧ α.Avoids m ∧ β.Avoids m := by
  have enough := net.bounds
  by_cases room : β.Avoids α.last
  · exact ⟨α.last, by omega, by omega, room⟩
  · exact ⟨β.last, by omega, by omega, by omega⟩

/-- `round` and `cipher` say which entries of a cycle are present. None of them is useless: each coordinate off `α` that
the answer of one of them determines occurs in another. -/
structure Pinned (α : Arc net) (round : ℕ → Prop) (cipher : Prop) : Prop where
  lt : ∀ j, round j → j < net.r
  /-- The last coordinate of a round. -/
  right : ∀ j, round j → ¬ α.Has (j + net.d) → (∃ j', round j' ∧ j < j' ∧ j' ≤ j + net.d) ∨ net.r ≤ j + net.d ∧ cipher
  /-- The first coordinate of a round. -/
  left : ∀ j, round j → ¬ α.Has j → (∃ j', round j' ∧ j' < j ∧ j ≤ j' + net.d) ∨ j < net.d ∧ cipher
  /-- The ciphertext. -/
  output : cipher → ¬ α.Wraps → α.last + net.d ≤ net.r → ∃ j, round j ∧ net.r ≤ j + net.d
  /-- The plaintext. -/
  input : cipher → ¬ α.Wraps → net.d ≤ α.first → ∃ j, round j ∧ j < net.d

/-- The `d` rounds from `m` on lie beside the arc, and their entries are missing. -/
structure Gap (α : Arc net) (round : ℕ → Prop) (m : ℕ) : Prop where
  fits : m + net.d ≤ net.r
  beside : α.Avoids m
  missing : ∀ j, round j → j < m ∨ m + net.d ≤ j

namespace Pinned

/-- From a gap that begins at `m`, unravel down to round `low`. -/
theorem before_gap (h : α.Pinned round cipher) {low : ℕ} (off : ∀ c, low + net.d ≤ c → c < m + net.d → ¬ α.Has c)
    (gap : ∀ j, round j → j < m ∨ m + net.d ≤ j) (inside : cipher → m + net.d ≤ net.r) (present : round j) :
    j < low ∨ m + net.d ≤ j := by
  induction distance : m - j using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have notInGap := gap j present
    by_contra between
    obtain ⟨j', next, _, _⟩ | ⟨_, hasCipher⟩ := h.right j present (off _ (by omega) (by omega))
    · have nextGone := ih (m - j') (by omega) next rfl
      omega
    · have := inside hasCipher
      omega

/-- From a gap that ends before `m`, unravel up to round `high`. -/
theorem after_gap (h : α.Pinned round cipher) {high : ℕ} (off : ∀ c, m ≤ c → c < high → ¬ α.Has c)
    (gap : ∀ j, round j → j + net.d < m ∨ m ≤ j) (inside : cipher → net.d ≤ m) (present : round j) :
    j + net.d < m ∨ high ≤ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have notInGap := gap j present
    by_contra between
    obtain ⟨j', previous, lt, _⟩ | ⟨_, hasCipher⟩ := h.left j present (off _ (by omega) (by omega))
    · have previousGone := ih j' lt previous
      omega
    · have := inside hasCipher
      omega

/-- A missing cipher entry is a gap. -/
theorem of_no_cipher (h : α.Pinned round cipher) (straight : ¬ α.Wraps) (missing : ¬ cipher) (present : round j) :
    α.HasRound j := by
  have := h.lt j present
  have right : j < α.last ∨ net.r + net.d ≤ j :=
    h.before_gap (by omega) (fun j hj => .inl (h.lt j hj)) (fun hc => (missing hc).elim) present
  have left : j + net.d < 0 ∨ α.first ≤ j :=
    h.after_gap (by omega) (fun j _ => .inr j.zero_le) (fun hc => (missing hc).elim) present
  omega

/-- An entry after a gap lies beyond the coordinates that are off the arc. -/
theorem beyond_gap (h : α.Pinned round cipher) (gap : α.Gap round m) {high : ℕ}
    (off : ∀ c, m + net.d ≤ c → c < high → ¬ α.Has c) (present : round j) : j < m ∨ high ≤ j :=
  (h.after_gap off (fun j hj => (gap.missing j hj).imp_left (by omega)) (by omega) present).imp_left (by omega)

/-- If the arc has the cipher entry, the cycle unravels from the gap to both its ends. -/
theorem of_wraps (h : α.Pinned round cipher) (gap : α.Gap round m) (wraps : α.Wraps) (present : round j) :
    α.HasRound j := by
  have := gap.beside
  have right : j < α.last ∨ m + net.d ≤ j := h.before_gap (by omega) gap.missing (fun _ => gap.fits) present
  have left : j < m ∨ α.first ≤ j := h.beyond_gap gap (by omega) present
  omega

/-- Otherwise it unravels from the gap to one end of the cipher entry, which must then be missing too. -/
theorem no_cipher (h : α.Pinned round cipher) (gap : α.Gap round m) (straight : ¬ α.Wraps) : ¬ cipher := by
  intro hasCipher
  have := net.bounds
  have := gap.beside
  have := gap.fits
  by_cases right : α.last.val ≤ m
  · obtain ⟨j, present, nearOutput⟩ := h.output hasCipher straight (by omega)
    have := h.lt j present
    have gone : j < m ∨ net.r ≤ j := h.beyond_gap gap (by omega) present
    omega
  · obtain ⟨j, present, nearInput⟩ := h.input hasCipher straight (by omega)
    have gone : j < 0 ∨ m + net.d ≤ j := h.before_gap (by omega) gap.missing (fun _ => gap.fits) present
    omega

/-- **In place of Lemma 11.5 (a).** If no entry is useless, entries that lie on one short arc `β` lie on every other
short arc `α` off which the coordinates are free. -/
theorem unravel (h : α.Pinned round cipher) (hα : α.Short (net.d + 3)) (hβ : β.Short (net.d + 3))
    (rounds : ∀ j, round j → β.HasRound j) (through : cipher → β.Wraps) :
    (∀ j, round j → α.HasRound j) ∧ (cipher → α.Wraps) := by
  have missing {m} (beside : β.Avoids m) (j) (present : round j) : j < m ∨ m + net.d ≤ j := by
    have := rounds j present
    clear hα hβ through
    omega
  by_cases wraps : α.Wraps
  · obtain ⟨m, fits, beside, besideβ⟩ := exists_gap hα hβ wraps
    exact ⟨fun _ => h.of_wraps ⟨fits, beside, missing besideβ⟩ wraps, fun _ => wraps⟩
  · have noCipher (hasCipher : cipher) : False := by
      obtain ⟨m, fits, besideβ, beside⟩ := exists_gap hβ hα (through hasCipher)
      exact h.no_cipher ⟨fits, beside, missing besideβ⟩ wraps hasCipher
    exact ⟨fun _ => h.of_no_cipher wraps noCipher, fun hasCipher => (noCipher hasCipher).elim⟩

end Pinned
end QuantumIdealCipher.Arc
