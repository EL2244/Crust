import Shared.Probability.Definitions

/-!
# Programs and their running time

The paper counts the time of a simulator in *elementary operations* (Section 6). Here is a small programming language
with such operations. A program does not mention a group: the same program runs over every finite group `G`, written
additively, and every set `K` of keys. It reaches the function `F` only by queries.

Group elements and keys are opaque, which is why this is not a word RAM. Where the paper allows arithmetic on rationals
of `O(n)` bits, no operation here adds or multiplies two numbers, so after `t` steps no number exceeds `O(|G|) + t`.
Every loop is bounded by a counter, which in the simulator is the credit that makes it give up. A table has a default
entry, may hold other tables, and is shared rather than copied, like a persistent search tree. As in the paper, an
access to a table is one step. For strings and keys of `O(n)` bits, each of the first `2 ^ O(n)` steps takes expected
time `poly(n)`.
-/

noncomputable section
namespace SumOfPermutations

/-- A word is a natural number, a group element or a key. -/
inductive Word | number | element | key

/-- The types of the language. -/
inductive Shape : Type 1
  | word (w : Word)
  /-- One of finitely many alternatives, which are fixed with the program. -/
  | choice (α : Type) [Finite α]
  | pair (s t : Shape)
  /-- A table whose addresses are words. -/
  | table (w : Word) (t : Shape)

@[inherit_doc Shape] scoped infixr:35 " ⊗ " => Shape.pair
abbrev number : Shape := .word .number
abbrev element : Shape := .word .element
abbrev key : Shape := .word .key
abbrev bit : Shape := .choice Bool

/-- The elementary operations, with the shapes of their argument and result. `Operation.run` says what they do. -/
inductive Operation : Shape → Shape → Type 1
  | copy {s} : Operation s s
  | first {s t} : Operation (s ⊗ t) s
  | second {s t} : Operation (s ⊗ t) t
  | constant {s} {α : Type} [Finite α] (a : α) : Operation s (.choice α)
  /-- The number `a |G| + b ⌊log₂ |G|⌋ + c`. -/
  | numeral {s} (a b c : ℕ) : Operation s number
  | increment : Operation number number
  /-- The difference, or zero if that is negative. -/
  | subtract : Operation (number ⊗ number) number
  /-- The quotient, rounded down, or zero if the divisor is zero. -/
  | divide : Operation (number ⊗ number) number
  | less : Operation (number ⊗ number) bit
  | zero {s} : Operation s element
  | add : Operation (element ⊗ element) element
  | negate : Operation element element
  /-- An empty table with the given default entry. -/
  | newTable {w t} : Operation t (.table w t)
  | read {w t} : Operation (.table w t ⊗ .word w) t
  | write {w t} : Operation (.table w t ⊗ .word w ⊗ t) (.table w t)
  /-- A uniform number from zero up to and including the argument. -/
  | randomNumber : Operation number number
  | randomElement {s} : Operation s element

/-- Programs with an oracle from `X` to `Y`. `Program.run` says what they do. -/
inductive Program (X Y : Shape) : Shape → Shape → Type 1
  | operation {s t} (o : Operation s t) : Program X Y s t
  | query : Program X Y X Y
  | andThen {s t u} (p : Program X Y s t) (p' : Program X Y t u) : Program X Y s u
  | both {s t u} (p : Program X Y s t) (p' : Program X Y s u) : Program X Y s (t ⊗ u)
  | switch {s t} {α : Type} [Finite α] (test : Program X Y s (.choice α)) (branch : α → Program X Y s t) : Program X Y s t
  | loop {s} (test : Program X Y s bit) (body : Program X Y s s) : Program X Y (number ⊗ s) (number ⊗ s)

/-- What a computation has spent. -/
structure Cost where
  steps : ℕ
  queries : ℕ

/-- A random computation that keeps count of its cost. -/
abbrev Metered : Type → Type := StateT Cost Law

def spend (steps queries : ℕ) : Metered Unit := modify fun c => ⟨c.steps + steps, c.queries + queries⟩

/-- While the counter is positive and the test holds, lower the counter and run the body. -/
def countDown {M : Type → Type*} [Monad M] {α : Type} (test : α → M Bool) (body : α → M α) : ℕ → α → M (ℕ × α)
  | 0, a => pure (0, a)
  | counter + 1, a => do if ← test a then body a >>= countDown test body counter else pure (counter + 1, a)

variable (G K : Type)

@[reducible] def Word.Value : Word → Type
  | .number => ℕ
  | .element => G
  | .key => K

@[reducible] def Shape.Value : Shape → Type
  | .word w => w.Value G K
  | @Shape.choice α _ => α
  | .pair s t => s.Value × t.Value
  | .table w t => w.Value G K → t.Value

variable [AddGroup G] [Fintype G]

open Classical in
def Operation.run : {s t : Shape} → Operation s t → s.Value G K → Law (t.Value G K)
  | _, _, .copy, a => pure a
  | _, _, .first, a => pure a.1
  | _, _, .second, a => pure a.2
  | _, _, @Operation.constant _ _ _ c, _ => pure c
  | _, _, .numeral a b c, _ => pure (a * Fintype.card G + b * Nat.log 2 (Fintype.card G) + c)
  | _, _, .increment, a => pure (a + 1)
  | _, _, .subtract, a => pure (a.1 - a.2)
  | _, _, .divide, a => pure (a.1 / a.2)
  | _, _, .less, a => pure (decide (a.1 < a.2))
  | _, _, .zero, _ => pure 0
  | _, _, .add, a => pure (a.1 + a.2)
  | _, _, .negate, a => pure (-a)
  | _, _, .newTable, blank => pure fun _ => blank
  | _, _, .read, a => pure (a.1 a.2)
  | _, _, .write, a => pure (Function.update a.1 a.2.1 a.2.2)
  | _, _, .randomNumber, a => law fun i : Fin (a + 1) => i.val
  | _, _, .randomElement, _ => unif G

/-- Run a program with the oracle `F`. Every operation, every query and the start of every loop is one step. -/
def Program.run {X Y : Shape} (F : X.Value G K → Y.Value G K) :
    {s t : Shape} → Program X Y s t → s.Value G K → Metered (t.Value G K)
  | _, _, .operation o, a => do spend 1 0; o.run G K a
  | _, _, .query, x => do spend 1 1; pure (F x)
  | _, _, .andThen p p', a => p.run F a >>= p'.run F
  | _, _, .both p p', a => do pure (← p.run F a, ← p'.run F a)
  | _, _, @Program.switch _ _ _ _ _ _ test branch, a => do (branch (← test.run F a)).run F a
  | _, _, .loop test body, a => do spend 1 0; countDown (test.run F) (body.run F) a.1 a.2

end SumOfPermutations
