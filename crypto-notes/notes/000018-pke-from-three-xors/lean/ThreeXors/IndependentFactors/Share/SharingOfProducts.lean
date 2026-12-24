import Mathlib
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds
import Foundations.Notions.Encryption
import Foundations.Notions.Kdm
import Foundations.Program.Closure

/-! # The tool Share

Definitions 20.1 and 20.2. A sharing (`Share`) writes each product of a family (`Pairs`) as a sum of products, the
shares, plus a remainder and multiples of a few aggregates. Each share lies on one of two sides. The aggregates,
together with the factors of the shares on one side of each product, hide the original factors (`Share.Holds`).

This folder follows Section 20. The sharing is built in `StagesAlongLevels` and proved secure in `FromPadsAndRows`, and
`IntersectionsInAllRounds` shows that its windows are large. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys

/-- **Definition 20.1,** a family of products. There is one product for each origin in `O`. Its left factor is a sum of
components from `A`, which have the windows `α`, and its right factor is a sum of components from `B`, which have the
windows `β`. -/
structure Pairs (X : Type) : Type 1 where
  (O A B : Type)
  [finO : Fintype O] [decO : DecidableEq O] [finA : Fintype A] [finB : Fintype B]
  /-- The origin of a left component. -/
  orgA : A → O
  /-- The origin of a right component. -/
  orgB : B → O
  α : A → Finset X
  β : B → Finset X

attribute [instance] Pairs.finO Pairs.decO Pairs.finA Pairs.finB

namespace Pairs
variable {X : Type} (P : Pairs X)

/-- A table for each left component and for each right component. -/
abbrev Data : Type := (P.A → Table X) × (P.B → Table X)

/-- Each component is blind to its window. -/
def Valid (d : P.Data) : Prop := (∀ i, d.1 i ∈ Bl (P.α i)) ∧ ∀ j, d.2 j ∈ Bl (P.β j)

/-- The left factor of an origin is the sum of its left components. -/
def left (d : P.Data) (o : P.O) : Table X := ∑ i with P.orgA i = o, d.1 i

/-- The right factor of an origin is the sum of its right components. -/
def right (d : P.Data) (o : P.O) : Table X := ∑ j with P.orgB j = o, d.2 j

/-- The space in which the left factor of an origin lies. -/
def leftSpace (o : P.O) : Keys.Sub X := ⨆ (i) (_ : P.orgA i = o), Bl (P.α i)

/-- The space in which the right factor of an origin lies. -/
def rightSpace (o : P.O) : Keys.Sub X := ⨆ (j) (_ : P.orgB j = o), Bl (P.β j)

/-- The same family with left and right exchanged. -/
def flip : Pairs X :=
  { O := P.O, A := P.B, B := P.A, orgA := P.orgB, orgB := P.orgA, α := P.β, β := P.α }

end Pairs

/-- **Definition 20.2,** a sharing. This is only its shape: the aggregates and shares, with their spaces and windows.
The tables come with a realization (`Share.Maps`). -/
structure Share {X : Type} (P : Pairs X) : Type 1 where
  /-- `L` indexes the aggregates and `J` the shares. -/
  (L J : Type)
  [finL : Fintype L] [finJ : Fintype J]
  /-- The space in which an aggregate looks uniform. -/
  space : L → Keys.Sub X
  /-- The product to which a share belongs. -/
  org : J → P.O
  /-- The side on which a share lies. -/
  side : J → F2
  /-- The windows of the two factors of a share. -/
  win : J → Fin 2 → Finset X
  /-- The space of the remainder of a product. -/
  rest : P.O → Keys.Sub X
  /-- The space of the cofactor with which an aggregate enters a product. -/
  cof : P.O → L → Keys.Sub X

attribute [instance] Share.finL Share.finJ

namespace Share
variable {X : Type} [Fintype X] {P : Pairs X} (σ : Share P)

/-- The shares that an observer sees who has chosen the side `b o` of each origin `o`. The others are set to zero. -/
def live (b : P.O → F2) (U : σ.J → Fin 2 → Table X) : σ.J → Fin 2 → Table X :=
  fun j => if σ.side j = b (σ.org j) then U j else 0

/-- A realization of the sharing computes the aggregates, shares, remainders and cofactors from coins and the data.
`Rel` says what the shares may read, since data related by `Rel` have the same shares. For instance, `fun _ _ => True`
says that they do not depend on the data. The bounds on degrees are in addition to Definition 20.2. -/
structure Maps (Rel : P.Data → P.Data → Prop) (s : ℕ) (ε : ℝ) : Type 1 where
  /-- The coins. -/
  Ω : Type
  [finite : Finite Ω] [nonempty : Nonempty Ω]
  /-- The values of the aggregates. -/
  pub : Ω → P.Data → σ.L → Table X
  /-- The two factors of each share. -/
  prod : Ω → P.Data → σ.J → Fin 2 → Table X
  /-- The remainders. -/
  rest : Ω → P.Data → P.O → Table X
  /-- The cofactors. -/
  cof : Ω → P.Data → P.O → σ.L → Table X
  pub_deg : ∀ ω, DegLE (pub ω) 1
  rest_deg : ∀ ω, DegLE (rest ω) 2
  cof_deg : ∀ ω, DegLE (cof ω) 1
  prod_congr : ∀ ω d d', Rel d d' → prod ω d = prod ω d'
  prod_mem : ∀ ω d, P.Valid d → ∀ j a, prod ω d j a ∈ Bl (σ.win j a)
  rest_mem : ∀ ω d, P.Valid d → ∀ o, rest ω d o ∈ σ.rest o
  cof_mem : ∀ ω d, P.Valid d → ∀ o l, cof ω d o l ∈ σ.cof o l
  /-- (Sh-correct) Each product is the sum of its shares, its remainder and multiples of the aggregates. -/
  identity : ∀ ω d, P.Valid d → ∀ o, P.left d o * P.right d o =
    ∑ j with σ.org j = o, prod ω d j 0 * prod ω d j 1 + rest ω d o + ∑ l, pub ω d l * cof ω d o l
  /-- (Sh-private) For every choice of sides, the aggregates look uniform, and the shares on those sides look like an
  independent sample `U` that does not depend on the data. -/
  hides : ∀ b : P.O → F2, ∃ (Ξ : Type) (_ : Finite Ξ) (_ : Nonempty Ξ) (U : Ξ → σ.J → Fin 2 → Table X),
    (∀ ξ j a, U ξ j a ∈ Bl (σ.win j a)) ∧ ∀ d, P.Valid d →
      (law fun ω => (pub ω d, σ.live b (prod ω d))) ≈[s, ε]
        law fun p : (∀ l, σ.space l) × Ξ => (fun l => (p.1 l : Table X), σ.live b (U p.2))

attribute [instance] Maps.finite Maps.nonempty

/-- The sharing has a realization that hides the data from circuits of size `s`, up to advantage `ε`. -/
def Holds (Rel : P.Data → P.Data → Prop) (s : ℕ) (ε : ℝ) : Prop := Nonempty (σ.Maps Rel s ε)

end Share

end Pke.IndependentFactors
