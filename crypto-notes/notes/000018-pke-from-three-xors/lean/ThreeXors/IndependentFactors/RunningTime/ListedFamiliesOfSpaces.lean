import ThreeXors.Compression.Encoding.NoiseSystemRequirements
import ThreeXors.ThinTables.RunningTime.SpanningThinSpaces
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds
import Foundations.PolyTime.Bits.SpannedCases

/-! # Families of spaces that can be computed

The scheme needs generators of the spaces of all aggregates, although these spaces are defined in the middle of a
reduction. This folder shows that they can be computed in polynomial time, following Table 4 in the proof of Proposition
29.9. The goal is expressed by `USpaces`, defined here, and is reached in `SpacesOfPublicSeed`.

Every object in the folder is a family over parameters `a : α`, and time is measured in the size of the input `e a`.
*Computable*, *decidable* and *listed* always mean in polynomial time:
* `PTime e f` says that `f a` is computable, and `PDec e p` that `p a` is decidable.
* `Listed e ι` says that the type `ι a` can be listed, and `UFew e P` that the elements satisfying `P a` can.
* `ext e ι` adds a variable of type `ι a` to the input.

A structure whose name begins with `U` collects such facts about one object, and its lemma `pull` carries them over to
any input from which `e` is computable. The lemmas marked `@[ptime]` are the rules of the tactic `ptime`, each named
after what it computes. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {X ι κ : α → Type} [∀ a, Coded (X a)]
  [∀ a, Fintype (X a)] [∀ a, Finite (ι a)] [∀ a, Finite (κ a)]

/-- The counterpart of an explicit family of spaces (Definition 29.7). For some encoding of the indices, they can be
listed, and generators of each space computed, in polynomial time. -/
def USpaces (e : α → Unif.Tree) (V : ∀ a, ι a → Keys.Sub (X a)) : Prop :=
  ∃ _ : ∀ a, Coded (ι a), Unif.Listed e ι ∧ USpan (ext e ι) fun q => V q.1 q.2

namespace USpaces
variable {V V' : ∀ a, ι a → Keys.Sub (X a)} {U : ∀ a, κ a → Keys.Sub (X a)}

theorem congr (h : USpaces e V) (eq : ∀ a i, V' a i = V a i) : USpaces e V' := (funext₂ eq : V' = V) ▸ h

/-- The disjoint union of two computable families is computable. -/
theorem sum (h : USpaces e V) (h' : USpaces e U) : USpaces e fun a => Sum.elim (V a) (U a) :=
  let ⟨_, hι, hV⟩ := h
  let ⟨_, hκ, hU⟩ := h'
  ⟨inferInstance, hι.sum hκ, .sumCases (U := fun q : Σ a, ι a ⊕ κ a => Sum.elim (V q.1) (U q.1)) .var
    hV⟪fun q => ⟨q.1.1, q.2⟩⟫ hU⟪fun q => ⟨q.1.1, q.2⟩⟫⟩

/-- So is a disjoint union of computable families over a listed set. -/
theorem sigma [∀ a, Coded (κ a)] {δ : ∀ a, κ a → Type} [∀ a k, Finite (δ a k)] {V : ∀ a k, δ a k → Keys.Sub (X a)}
    (hκ : Unif.Listed e κ) (h : USpaces (ext e κ) fun q => V q.1 q.2) :
    USpaces e fun a (l : Σ k, δ a k) => V a l.1 l.2 :=
  let ⟨c, hδ, hV⟩ := h
  let _ (a k) : Coded (δ a k) := c ⟨a, k⟩
  ⟨inferInstance, hκ.sigma hδ, hV.pull (fun q : Σ a, Σ k, δ a k => ⟨⟨q.1, q.2.1⟩, q.2.2⟩) ptree_ext_sigma⟩

/-- The form that the spaces of aggregates take: listed windows `W` are sorted into classes, and each class gets the
sums of tables blind to its windows. The hypothesis `points` says that tables have polynomial length. -/
theorem classes [∀ a, DecidableEq (X a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]
    {cls : ∀ a, κ a → ι a} {W : ∀ a, κ a → Finset (X a)}
    (hX : Unif.Listed e X) (points : PBound e fun a => 2 ^ Fintype.card (X a)) (hι : Unif.Listed e ι)
    (hκ : Unif.Listed e κ) (hcls : PTime (ext e κ) fun q => cls q.1 q.2)
    (hW : PTime (ext e κ) fun q => W q.1 q.2) :
    USpaces e fun a l => ⨆ (k) (_ : cls a k = l), Bl (W a k) :=
  ⟨_, hι, (USpan.iSup (U := fun (q : Σ a, ι a) (k : {k // cls q.1 k = q.2}) => Bl (W q.1 k)) (by ptime)
    (uSpan_Bl (by ptime) (by ptime) (by ptime))).congr fun _ => iSup_subtype'⟩

end USpaces

end Pke.IndependentFactors.Time
