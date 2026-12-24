import NumberPartitioning.Definitions.Coefficients

/-! # Relations modulo `q`, and classical reductions

Among the statements, only the first claim of Theorem 6.1 uses these notions. -/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography

variable {ι : Type} [Fintype ι] {q K : ℕ}

/-- A relation among the residues `a` is a nonzero vector `x` with `⟨x, a⟩ = 0`. -/
def IsRelation (a : ι → ZMod q) (x : ι → Coeff K) : Prop := (∃ i, (x i).val ≠ 0) ∧ combination x a = 0

/-- A solver is given residues indexed by `ι`. It returns coefficients up to `K`, and may be randomized. -/
abbrev Solver (q : ℕ) (ι : Type) (K : ℕ) : Type := (ι → ZMod q) → Law (ι → Coeff K)

/-- The probability that a solver finds a relation among uniform residues. -/
def successRate [NeZero q] (S : Solver q ι K) : ℝ := (unif (ι → ZMod q)).ex fun a => (S a).pr (IsRelation a)

/-- A reduction from the input `X` to the output `Y`. It tosses fair coins, asks a subroutine a list of questions in `Q`, and
computes its output from the answers in `A`. -/
structure Reduction (X Y Q A : Type) : Type where
  coins : ℕ
  calls : ℕ
  ask : X × Str coins → Fin calls → Q
  finish : (X × Str coins) × (Fin calls → A) → Y

namespace Reduction
variable {X Y Q A : Type} (T : Reduction X Y Q A)

/-- The output when each question is answered by an independent run of `S`. -/
def run (S : Q → Law A) (x : X) : Law Y := do
  let ρ ← unif (Str T.coins)
  let answers ← Law.pi fun j => S (T.ask (x, ρ) j)
  return T.finish ((x, ρ), answers)

/-- Both parts of the reduction are Boolean circuits, and there are at most `s` coins and gates in all. -/
def HasSize [Bits X] [Bits Y] [Bits Q] [Bits A] (s : ℕ) : Prop :=
  ∃ s₁ s₂, T.coins + s₁ + s₂ ≤ s ∧ HasCirc T.ask s₁ ∧ HasCirc T.finish s₂

end Reduction
end NumberPartitioning
