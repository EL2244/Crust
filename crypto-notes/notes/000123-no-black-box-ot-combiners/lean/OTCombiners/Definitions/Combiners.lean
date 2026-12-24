import OTCombiners.Definitions.Protocols
import Shared.Complexity.Definitions.Oracle
import Shared.LinearAlgebra.Definitions.Growth
/-!
# Fully black-box combiners

This is Definition 4.1. The combiner is a uniform polynomial-time oracle protocol. A reduction is a polynomial-time
oracle algorithm with advice of polynomial length, which is another way of giving the paper's family of polynomial-size
oracle circuits (see `Sanity/Circuits.lean`). Polynomial time is that of Turing machines, and natural numbers, such as
`κ`, are written in unary.
-/
noncomputable section
namespace OTCombiners
open Complexity Shared

/-- A view is written as the tuple of its fields. -/
instance : Coded View :=
  .comap (fun v => (v.κ, v.input, v.tape, v.messages)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl

/-- The three numbers can be written in unary in polynomial time. In particular they are polynomially bounded. -/
structure Shape.IsPolyTime (s : Shape) : Prop where
  tape : PolyTime s.tape
  messages : PolyTime s.messages
  length : PolyTime s.length

/-! ## Protocols and adversaries with an oracle -/

variable {Q : Type} {m : ℕ} {s : Shape}

/-- An OT protocol whose parties have an oracle, with questions in `Q`. -/
structure Construction (Q : Type) where
  shape : Shape
  next : OracleAlgorithm View Q Bitstring Bitstring
  output : OracleAlgorithm View Q Bitstring Bool

structure Construction.IsPolyTime [Coded Q] (C : Construction Q) : Prop where
  shape : C.shape.IsPolyTime
  next : C.next.IsPolyTime
  output : C.output.IsPolyTime

/-- The protocol that results when the oracle is `O`. Messages are cut or padded to the agreed length. -/
def Construction.run (C : Construction Q) (O : Q → Bitstring) : OT C.shape where
  next v i := (C.next.run O v).getD i false
  output := C.output.run O

/-- A non-uniform polynomial-time adversary with an oracle. -/
structure Reduction (Q : Type) [Coded Q] where
  algorithm : OracleAlgorithm (Bitstring × View) Q Bitstring Bool
  advice : ℕ → Bitstring
  fast : algorithm.IsPolyTime
  short : PolyBounded fun κ => (advice κ).length

def Reduction.run [Coded Q] (R : Reduction Q) (O : Q → Bitstring) (v : View) : Bool :=
  R.algorithm.run O (R.advice v.κ, v)

/-! ## Combiners -/

/-- A call names a candidate, and asks for the next message (left) or the output (right) on any view whatever. -/
abbrev Call (m : ℕ) := Fin m × (View ⊕ View)

/-- The candidates as an oracle. -/
def call (candidates : Fin m → OT s) : Call m → Bitstring
  | (j, .inl v) => List.ofFn ((candidates j).next v)
  | (j, .inr v) => [(candidates j).output v]

open Classical in
/-- The paper's `J`: the candidates that some reduction breaks, in either role, with oracle access to the candidates
and to `Z`. The reduction and its advice may depend on both. -/
def broken (candidates : Fin m → OT s) (Z : View → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ (p : Party) (R : Reduction (Call m ⊕ View)),
    (candidates j).BrokenBy p (R.run (Sum.elim (call candidates) fun v => [Z v]))

/-- An adversary structure is a nonempty family of sets of candidates that is closed under taking subsets. -/
structure IsAdversaryStructure (𝒜 : Set (Finset (Fin m))) : Prop where
  nonempty : 𝒜.Nonempty
  closed : IsLowerSet 𝒜

/-- `C` is a fully black-box `(𝒜, ℬ)`-combiner for candidates of shape `s`. Neither the candidates nor `Z` have to be
computable. -/
structure IsCombiner (𝒜 ℬ : Set (Finset (Fin m))) (s : Shape) (C : Construction (Call m)) : Prop where
  fast : C.IsPolyTime
  secure : ∀ candidates : Fin m → OT s, (∀ j, (candidates j).IsCorrect) → ∀ Z : View → Bool,
    ((C.run (call candidates)).BrokenBy .alice Z → broken candidates Z ∉ 𝒜) ∧
    ((C.run (call candidates)).BrokenBy .bob Z → broken candidates Z ∉ ℬ)

/-- There is a fully black-box `(𝒜, ℬ)`-combiner. It may depend on the shape of the candidates, which are padded to a
common one. -/
def CombinerExists (𝒜 ℬ : Set (Finset (Fin m))) : Prop := ∀ s : Shape, s.IsPolyTime → ∃ C, IsCombiner 𝒜 ℬ s C

/-- The sets of at most `m - k` candidates, which a `k`-out-of-`m` combiner has to tolerate. -/
def allBut (k m : ℕ) : Set (Finset (Fin m)) := {J | J.card ≤ m - k}

/-! ## Reductions that are fixed in advance

Definition 4.1 asks little of a combiner, which suits an impossibility. The combiners that exist meet a stricter one. -/

/-- A probabilistic polynomial-time adversary with an oracle. It has coins and no advice. -/
structure UniformReduction (Q : Type) [Coded Q] where
  algorithm : OracleAlgorithm (Bitstring × View) Q Bitstring Bool
  coins : ℕ → ℕ
  fast : algorithm.IsPolyTime
  few : PolyTime coins

/-- An adversary with coins: for each security parameter, a distribution on functions. -/
abbrev RandomAdversary := ℕ → Law (View → Bool)

/-- `Z` breaks the protocol on average over its coins. -/
def OT.BrokenOnAverage (P : OT s) (p : Party) (Z : RandomAdversary) : Prop :=
  NonNegligible fun κ => (Z κ).ex fun z => P.advantage p z κ + P.error κ

/-- The reduction with oracle access to the candidates and to `Z`. The coins of both are tossed first. -/
def UniformReduction.run (R : UniformReduction (Call m ⊕ View)) (candidates : Fin m → OT s) (Z : RandomAdversary) :
    RandomAdversary := fun κ => (Z κ).bind fun z => law fun (coins : Tape (R.coins κ)) v =>
  R.algorithm.run (Sum.elim (call candidates) fun v => [z v]) (List.ofFn coins, v)

open Classical in
/-- The candidates that one of the reductions in `ℛ` breaks, in either role. -/
def brokenBy (ℛ : Set (UniformReduction (Call m ⊕ View))) (candidates : Fin m → OT s) (Z : RandomAdversary) :
    Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ p, ∃ R ∈ ℛ, (candidates j).BrokenOnAverage p (R.run candidates Z)

/-- `C` is a combiner with finitely many uniform reductions, which serve for all candidates and all `Z`. -/
structure IsUniformCombiner (𝒜 ℬ : Set (Finset (Fin m))) (s : Shape) (C : Construction (Call m))
    (ℛ : Set (UniformReduction (Call m ⊕ View))) : Prop where
  fast : C.IsPolyTime
  finite : ℛ.Finite
  secure : ∀ candidates : Fin m → OT s, (∀ j, (candidates j).IsCorrect) → ∀ Z : RandomAdversary,
    ((C.run (call candidates)).BrokenOnAverage .alice Z → brokenBy ℛ candidates Z ∉ 𝒜) ∧
    ((C.run (call candidates)).BrokenOnAverage .bob Z → brokenBy ℛ candidates Z ∉ ℬ)

end OTCombiners
