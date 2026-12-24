import FregeModP.Definitions.Principles
import Shared.ProofSystems.Derivation
/-!
# The sequent calculus with gates of unbounded fan-in

The other common definition of AC⁰[p]-Frege, with the rules of Maciel and Pitassi. Section 6.1 remarks that the
choice does not matter, and only `SequentLowerBound` depends on this file.
-/
namespace FregeModP.SequentCalculus
open ProofSystems
variable {p : ℕ} {V : Type}

inductive Gate (p : ℕ) | or | and | mod (r : ZMod p)

/-- Formulas with ∨, ∧ and MOD_p gates of unbounded fan-in. -/
inductive WideFormula (p : ℕ) (V : Type)
  | var (v : V)
  | not (A : WideFormula p V)
  | gate (g : Gate p) (args : List (WideFormula p V))

def WideFormula.size : WideFormula p V → ℕ
  | var _ => 1
  | not A => A.size + 1
  | gate _ args => (args.map size).sum + 1

/-- Every gate counts, even an ∨ directly under an ∨. Negations are free. -/
def WideFormula.depth : WideFormula p V → ℕ
  | var _ => 0
  | not A => A.depth
  | gate _ args => (args.map depth).foldr max 0 + 1

open WideFormula (var gate)

/-- If all formulas on the left are true, then some formula on the right is true. -/
abbrev Sequent (p : ℕ) (V : Type) := List (WideFormula p V) × List (WideFormula p V)

/-- The rules, with the premises first. The rule `structural` is weakening, contraction and exchange in one step, and by
`reorder` the order of the arguments of a gate does not matter. -/
inductive Step : List (Sequent p V) → Sequent p V → Prop
  | id (A) : Step [] ([A], [A])
  | reorder (g l l') : l.Perm l' → Step [] ([gate g l], [gate g l'])
  | andNil : Step [] ([], [gate .and []])
  | orNil : Step [] ([gate .or []], [])
  | modZero : Step [] ([], [gate (.mod 0) []])
  | modNonzero (r) : r ≠ 0 → Step [] ([gate (.mod r) []], [])
  | structural (Γ Δ Γ' Δ') : Γ ⊆ Γ' → Δ ⊆ Δ' → Step [(Γ, Δ)] (Γ', Δ')
  | cut (A Γ Δ) : Step [(A :: Γ, Δ), (Γ, A :: Δ)] (Γ, Δ)
  | notL (A Γ Δ) : Step [(Γ, A :: Δ)] (A.not :: Γ, Δ)
  | notR (A Γ Δ) : Step [(A :: Γ, Δ)] (Γ, A.not :: Δ)
  | andL (A l Γ Δ) : Step [(A :: gate .and l :: Γ, Δ)] (gate .and (A :: l) :: Γ, Δ)
  | andR (A l Γ Δ) : Step [(Γ, A :: Δ), (Γ, gate .and l :: Δ)] (Γ, gate .and (A :: l) :: Δ)
  | orL (A l Γ Δ) : Step [(A :: Γ, Δ), (gate .or l :: Γ, Δ)] (gate .or (A :: l) :: Γ, Δ)
  | orR (A l Γ Δ) : Step [(Γ, A :: gate .or l :: Δ)] (Γ, gate .or (A :: l) :: Δ)
  | modL (r A l Γ Δ) :
      Step [(A :: gate (.mod (r - 1)) l :: Γ, Δ), (gate (.mod r) l :: Γ, A :: Δ)] (gate (.mod r) (A :: l) :: Γ, Δ)
  | modR (r A l Γ Δ) :
      Step [(A :: Γ, gate (.mod (r - 1)) l :: Δ), (Γ, A :: gate (.mod r) l :: Δ)] (Γ, gate (.mod r) (A :: l) :: Δ)

/-- A dag-like proof of the formula `A`, whose formulas are in the variables `V` and have depth at most `d`. -/
structure Proof (A : WideFormula p V) (d : ℕ) (π : List (Sequent p V)) : Prop where
  derivation : Derivation Step π
  goal_mem : ([], [A]) ∈ π
  depth_le : ∀ s ∈ π, ∀ B ∈ s.1 ++ s.2, B.depth ≤ d

/-- The sizes of all formulas, plus one for each sequent. -/
def sequentsSize (π : List (Sequent p V)) : ℕ := (π.map fun s => ((s.1 ++ s.2).map WideFormula.size).sum + 1).sum

/-- If each of `n + 1` pigeons sits in one of `n` holes, then two pigeons share a hole. -/
def pigeonholeTautology (p n : ℕ) : WideFormula p (Cell (n + 1) n) :=
  let pigeons := List.finRange (n + 1)
  let holes := List.finRange n
  gate .or [
    .not (gate .and (pigeons.map fun i => gate .or (holes.map fun j => var (i, j)))),
    gate .or (holes.flatMap fun j => pigeons.flatMap fun i =>
      (pigeons.filter (· < i)).map fun k => gate .and [var (k, j), var (i, j)])]

end FregeModP.SequentCalculus
