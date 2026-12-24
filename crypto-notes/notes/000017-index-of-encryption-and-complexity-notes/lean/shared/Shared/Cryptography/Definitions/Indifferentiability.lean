import Shared.Cryptography.Definitions.Queries

/-!
# Indifferentiability

The notion is that of Maurer, Renner and Holenstein, in the form of Coron, Dodis, Malinaud and Puniya, where one simulator
serves all distinguishers. Its queries are counted, and its time is not.

A given construction `C` builds a function `X → Y` from a public primitive `Q → R`.
The distinguisher has two oracles. In the real world they are the construction and the primitive. In the ideal
world they are an ideal function and a simulator, which may query that function but does not see the distinguisher's
queries to it.
-/

noncomputable section
namespace Cryptography

/-- A simulator answers queries in `Q` with the help of an oracle from `X` to `Y`. It keeps a state, whose initial value
includes its coins. -/
structure Simulator (Q R X Y : Type) : Type 1 where
  State : Type
  init : Law State
  step : State → Q → QueryAlg X Y (R × State)

variable {Q R X Y α : Type}

namespace Simulator
variable (S : Simulator Q R X Y)

/-- The distinguisher's output in the ideal world, when the ideal function is `f` and the simulator's state is `s`. -/
def run (f : X → Y) : QueryAlg (X ⊕ Q) (Y ⊕ R) α → S.State → α
  | .ret a, _ => a
  | .ask (.inl x) k, s => run f (k (.inl (f x))) s
  | .ask (.inr q) k, s => run f (k (.inr ((S.step s q).run f).1)) ((S.step s q).run f).2

/-- The number of queries that the simulator asks in that run. -/
def queries (f : X → Y) : QueryAlg (X ⊕ Q) (Y ⊕ R) α → S.State → ℕ
  | .ret _, _ => 0
  | .ask (.inl x) k, s => queries f (k (.inl (f x))) s
  | .ask (.inr q) k, s =>
    ((S.step s q).asked f).length + queries f (k (.inr ((S.step s q).run f).1)) ((S.step s q).run f).2

/-- The advantage of `D` in telling the real world from the ideal one. -/
def advantage (C : (Q → R) → X → Y) (primitive : Law (Q → R)) (ideal : Law (X → Y))
    (D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool) : ℝ :=
  |(primitive.pr fun p => D.run (Sum.map (C p) p) = true) - ideal.ex fun f => S.init.pr fun s => S.run f D s = true|

end Simulator

/-- One simulator keeps the advantage of every distinguisher with `q` queries at most `ε`, and asks at most `qS` queries in all
against each of them. It may depend on `q`, `qS` and `ε`. A query to the construction counts once. If `qS` reaches the number
of inputs of the ideal function, then it suffices that the construction has nearly the right law. -/
def Indifferentiable (C : (Q → R) → X → Y) (primitive : Law (Q → R)) (ideal : Law (X → Y)) (q qS : ℕ) (ε : ℝ) : Prop :=
  ∃ S : Simulator Q R X Y, ∀ D : QueryAlg (X ⊕ Q) (Y ⊕ R) Bool, D.AtMost q →
    (∀ f ∈ ideal.support, ∀ s ∈ S.init.support, S.queries f D s ≤ qS) ∧ S.advantage C primitive ideal D ≤ ε

end Cryptography
