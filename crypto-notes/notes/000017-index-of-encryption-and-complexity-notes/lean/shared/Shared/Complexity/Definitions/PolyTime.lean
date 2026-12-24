import Shared.Complexity.Definitions.TuringMachine
import Shared.Complexity.Definitions.Encoding

/-!
# Polynomial time, computability and reductions

A machine computes `f` if it turns the code of `a` into the code of `f a`. Nothing is asked of it on a string that is
not a code. The type of the result may depend on the argument, so that a family `f n : X n → Y n` is covered as a
function on `Σ n, X n`; then `n` is part of the input, in unary. The machine can read off the length of a table in
its argument, and has to write out every table in its result.
-/

noncomputable section

namespace Complexity

variable {α γ : Type} [Coded α] [Coded γ] {β : α → Type} [∀ a, Coded (β a)]

/-- The machine `M` computes `f`, and takes at most `T a` steps on the argument `a`. -/
def TuringMachine.ComputesIn (M : TuringMachine) (f : ∀ a, β a) (T : α → ℕ) : Prop :=
  ∀ a, M.Outputs (encode a) (encode (f a)) (T a)

/-- A Turing machine computes `f` in time polynomial in the length of its input. -/
def PolyTime (f : ∀ a, β a) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn f fun a => (codeLength a + 1) ^ c

/-- A Turing machine computes `f a` in time polynomial in the length of its input and in `T a`. This expresses
bounds such as `n ^ O(log n)` and `2 ^ O(k) · poly(n)`, in which the constant in the exponent does not matter. -/
def PolyTimeIn (T : α → ℕ) (f : ∀ a, β a) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn f fun a => (codeLength a + T a + 1) ^ c

/-- A Turing machine computes `f a` in time `T a` times a polynomial in the length of its input. -/
def TimesPoly (T : α → ℕ) (f : ∀ a, β a) : Prop :=
  ∃ (M : TuringMachine) (c : ℕ), M.ComputesIn f fun a => (T a + 1) * (codeLength a + 1) ^ c

/-- A Turing machine computes `f` with a work space that is logarithmic in the length of its input. -/
def LogSpace (f : ∀ a, β a) : Prop := ∃ (M : TuringMachine) (T : α → ℕ) (c : ℕ),
  M.ComputesIn f T ∧ ∀ a : α, M.UsesSpace (encode a) (c * (codeLength a).log2 + c)

/-- A Turing machine computes `f`, in any amount of time. -/
def TuringComputable (f : ∀ a, β a) : Prop := ∃ (M : TuringMachine) (T : α → ℕ), M.ComputesIn f T

open Classical in
/-- Membership in `A` can be decided in polynomial time. -/
def PolyDecidable (A : Set α) : Prop := PolyTime fun a => decide (a ∈ A)

open Classical in
/-- Membership in `A` can be decided by an algorithm. -/
def IsDecidable (A : Set α) : Prop := TuringComputable fun a => decide (a ∈ A)

/-- `A` is computably enumerable: some machine halts on its members and on no other elements. -/
def IsEnumerable (A : Set α) : Prop := ∃ M : TuringMachine, ∀ a, a ∈ A ↔ ∃ y t, M.Outputs (encode a) y t

/-- A many-one reduction in polynomial time. -/
def KarpReduces (A : Set α) (B : Set γ) : Prop := ∃ f : α → γ, PolyTime f ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- A computable many-one reduction. -/
def ManyOneReduces (A : Set α) (B : Set γ) : Prop := ∃ f : α → γ, TuringComputable f ∧ ∀ a, a ∈ A ↔ f a ∈ B

@[inherit_doc] scoped infix:50 " ≤ₚ " => KarpReduces
@[inherit_doc] scoped infix:50 " ≤ₘ " => ManyOneReduces

end Complexity
