import Mathlib

/-! A finite set injects into the natural numbers. -/

theorem Set.Finite.exists_injOn_nat {α : Type*} {s : Set α} (hs : s.Finite) : ∃ f : α → ℕ, s.InjOn f :=
  Set.countable_iff_exists_injOn.1 hs.countable
