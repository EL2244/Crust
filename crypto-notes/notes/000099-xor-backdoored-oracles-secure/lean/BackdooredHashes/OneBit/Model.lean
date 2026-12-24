import BackdooredHashes.Definitions

/-!
# The model with one-bit answers

The tables are long strings of bits `x`, `y` and `z`, indexed by the positions `I`, and every query has a one-bit answer
(end of Section 4.1). The main theorem is proved in this model, and `OneBit.Reduction` carries it to the full one.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography

/-- A backdoor query with a one-bit answer, about the table `x` or about the table `y`. -/
inductive Question (I : Type)
  | aboutX (f : (I → Bit) → Bit)
  | aboutY (f : (I → Bit) → Bit)

/-- A deterministic distinguisher, which reads bits of `z` (on the left) and asks questions (on the right). -/
abbrev BitTest (I : Type) := QueryAlg (I ⊕ Question I) Bit Bool

variable {I : Type}

/-- The answers in the real world, where `z = x ⊕ y`. -/
def trueAnswers (x y : I → Bit) : I ⊕ Question I → Bit
  | .inl j => x j + y j
  | .inr (.aboutX f) => f x
  | .inr (.aboutY f) => f y

/-- A simulator that answers one question at a time. It tosses fresh coins, and pays for each bit of `z` that it reads
out of a budget. -/
structure BitSimulator (I State : Type) where
  step : State → Question I → Law (QueryAlg I Bit (Bit × State))
  budget : State → ℕ
  pays : ∀ s f, ∀ A ∈ (step s f).support, ∀ z, (A.asked z).length + budget (A.run z).2 ≤ budget s

variable {State : Type} (S : BitSimulator I State)

/-- The probability that a distinguisher accepts in the ideal world, when the table of the random oracle is `z`. -/
def BitSimulator.accepts (z : I → Bit) : BitTest I → State → ℝ
  | .ret b, _ => if b then 1 else 0
  | .ask (.inl j) k, s => accepts z (k (z j)) s
  | .ask (.inr f) k, s => (S.step s f).ex fun A => accepts z (k (A.run z).1) (A.run z).2

/-- Started in the state `s`, the simulator makes no distinguisher with `q` queries accept more than `ε` more often than
in the real world. Negating the distinguisher's output gives the bound in the other direction. -/
def BitSimulator.Fools [Finite I] (s : State) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ d : BitTest I, d.AtMost q → ((unif (I → Bit)).ex fun z => S.accepts z d s) ≤
    ((unif (I → Bit)).ex fun x => (unif (I → Bit)).pr fun y => d.run (trueAnswers x y) = true) + ε

end BackdooredHashes
