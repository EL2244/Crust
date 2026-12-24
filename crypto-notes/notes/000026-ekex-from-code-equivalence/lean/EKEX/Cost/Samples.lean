import EKEX.Basic

/-! # Random choices made by a Boolean circuit -/

noncomputable section
namespace EKEX
open Complexity

/-- A Boolean circuit with at most `s` gates and `s` fair coins draws from `K x` on input `x`. It cannot do so exactly, so it
may err by 2⁻²⁰⁰⁰ for each gate. Errors then add up just as gates do, and need no bookkeeping of their own. -/
def Samples {α β : Type} [Bits α] [Bits β] (K : α → Law β) (s : ℕ) : Prop :=
  ∃ r ≤ s, ∃ f : α × (Fin r → Bool) → β, HasCirc f s ∧ ∀ x, Close (s / 2 ^ 2000) (law fun c => f (x, c)) (K x)

end EKEX
