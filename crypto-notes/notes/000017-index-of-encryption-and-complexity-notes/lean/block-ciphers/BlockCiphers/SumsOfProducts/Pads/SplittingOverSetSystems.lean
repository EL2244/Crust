import ThreeXors.Pads.Splitting.ProductsOfComputedFactors
import ThreeXors.Pads.Tree.SplittingCondition

/-! An array of keyed tables splits over a set system (`System.Splits`) if it has a splitting at every non-leaf
node, for every window and all cuts. `System.SplitsAll` requires this of every array of at most `2 ^ a` tables whose
entries have number-on-the-forehead forms with `2 ^ La` terms. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

variable {Nd : Type} {C : Codes} {X A B Key : Type}

namespace System

variable [Fintype X] [DecidableEq X] [Bits Key] (σ : System Nd C X)

/-- At each non-leaf node and for every choice of the sets, the array `f` splits. -/
def Splits (J : Type) [Fintype J] (f : A → B → Key → Table X) (s : ℕ) : Prop :=
  ∀ ν, σ.depth ν < σ.last → ∀ (D : Finset X) (S : J → Finset X), ∃ P Q, σ.IsSplit f s ν D S P Q

/-- An array of at most `2 ^ a` tables splits whenever its entries are in number-on-the-forehead form with
players `Pl` and `2 ^ La` terms. -/
def SplitsAll (σ : System Nd C X) (J Pl : Type) [Fintype J] [Fintype Pl] (La a : ℕ) (size : ℕ → ℕ) : Prop :=
  ∀ {A B Key : Type} [Fintype A] [Fintype B] [Bits Key] (f : A → B → Key → Table X) (s : ℕ),
    Fintype.card A * Fintype.card B ≤ 2 ^ a →
    (∀ al be (Z : Pl → Finset X), Pairwise (Function.onFun Disjoint Z) →
      Forehead.HasForm (f al be) Z (Fin La → F2) s) → σ.Splits J f (size s)

end System

end Pke.Keys
