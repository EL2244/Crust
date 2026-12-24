import Shared.Probability.Definitions

/-!
# Procedures that call a black box

A test is a randomized procedure that runs an attack on inputs of its choice. Only these calls are counted. A `Procedure` is
like the shared library's `QueryAlg`, but draws its coins as it goes.
-/

noncomputable section
namespace EarlyWarning

/-- A randomized procedure that returns an element of `α`, and may call a black box from `Q` to `R`. -/
inductive Procedure (Q R α : Type) : Type 1
  | ret (a : α)
  | sample {β : Type} (μ : Law β) (next : β → Procedure Q R α)
  | call (query : Q) (next : R → Procedure Q R α)

namespace Procedure

variable {Q R α β : Type}

/-- Run one procedure, and then another that depends on its result. -/
protected def bind : Procedure Q R α → (α → Procedure Q R β) → Procedure Q R β
  | ret a, f => f a
  | sample μ next, f => sample μ fun b => (next b).bind f
  | call query next, f => call query fun r => (next r).bind f

instance : Monad (Procedure Q R) where
  pure := ret
  bind := Procedure.bind

/-- The distribution of the result, when the black box is `box`. -/
def run (box : Q → R) : Procedure Q R α → Law α
  | ret a => .pure a
  | sample μ next => μ.bind fun b => (next b).run box
  | call query next => (next (box query)).run box

/-- The procedure makes at most `n` calls, whatever it samples and whatever the black box answers. -/
def CallsAtMost : Procedure Q R α → ℕ → Prop
  | ret _, _ => True
  | sample μ next, n => ∀ b ∈ μ.support, (next b).CallsAtMost n
  | call _ _, 0 => False
  | call _ next, n + 1 => ∀ r, (next r).CallsAtMost n

/-- Follow the procedure, but stop and return `stopped` if it needs more than `n` calls. -/
def stopAfter (stopped : α) : Procedure Q R α → ℕ → Procedure Q R α
  | ret a, _ => ret a
  | sample μ next, n => sample μ fun b => (next b).stopAfter stopped n
  | call _ _, 0 => ret stopped
  | call query next, n + 1 => call query fun r => (next r).stopAfter stopped n

/-- Make `N` independent trials, and count those that return `true`. -/
def count (trial : Procedure Q R Bool) : ℕ → Procedure Q R ℕ
  | 0 => return 0
  | N + 1 => do return (← trial).toNat + (← trial.count N)

/-- Return whether at least `N₀` out of `N` independent trials return `true`. -/
def atLeast (trial : Procedure Q R Bool) (N₀ N : ℕ) : Procedure Q R Bool := do return N₀ ≤ (← trial.count N)

end Procedure
end EarlyWarning
