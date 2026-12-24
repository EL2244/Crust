import MappingClasses.Compute.Promise

/-!
# Two searches

We search a short list of candidates, and the positive numbers up to a small bound.
-/

noncomputable section

namespace MappingClasses.Cutting

open Complexity

/-- A short list of candidates can be searched. -/
theorem canFind_of_search {α β : Type} [Coded α] [Coded β] [Nonempty β] {P : α → Prop} {Q : α → β → Prop}
    (candidates : α → List β) (complete : ∀ a, P a → ∃ b ∈ candidates a, Q a b)
    (list : PolyTime candidates := by polytime)
    (test : PDec (ext (enc : α → Tree) fun _ => β) fun p => Q p.1 p.2 := by polytime) : CanFind P Q := by
  classical
  refine ⟨fun a => ((candidates a).find? (Q a ·)).getD Classical.ofNonempty, ?_, fun a ha => ?_⟩
  · have := PTime.find? (p := fun a b => Q a b) list.ptime test
    polytime
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (Q a ·)) |>.2 (by simpa using complete a ha))
    simpa [hb] using List.find?_some hb

/-- The least positive number that passes the test, if there is one up to `N`. We use it to find periods. -/
def firstTime (N : ℕ) (test : ℕ → Bool) : ℕ := (List.range N).findIdx (fun k => test (k + 1)) + 1

theorem firstTime_le (N : ℕ) (test : ℕ → Bool) : firstTime N test ≤ N + 1 :=
  Nat.succ_le_succ (List.findIdx_le_length.trans_eq List.length_range)

theorem isLeast_firstTime {N : ℕ} {test : ℕ → Bool} {P : ℕ → Prop} (decides : ∀ n, test n ↔ P n)
    (h : ∃ n, 0 < n ∧ n ≤ N ∧ P n) : IsLeast {n | 0 < n ∧ P n} (firstTime N test) := by
  obtain ⟨_ | n, pos, le, holds⟩ := h
  · contradiction
  have lt := List.findIdx_lt_length_of_exists (p := fun k => test (k + 1)) ⟨n, List.mem_range.2 le, (decides _).2 holds⟩
  refine ⟨⟨Nat.succ_pos _, (decides _).1 (by simpa [firstTime] using List.findIdx_getElem (w := lt))⟩, ?_⟩
  rintro (_ | k) ⟨pos, holds⟩
  · contradiction
  exact Nat.succ_le_succ (not_lt.1 fun early => by simpa [(decides _).2 holds] using List.not_of_lt_findIdx early)

end MappingClasses.Cutting
