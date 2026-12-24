import ThreeXors.IndependentFactors.Shifts.Windows.SeparatingLiterals
import ThreeXors.ThinTables.RunningTime.ComputingSetSystems

/-! # The orders of the regions and the chunks

Definition 24.1 fixes an order of the regions, and uses the first region r₀ and the first region in which two names
differ. `UMarks` says that these two and the fixed order of the chunks are computable in polynomial time. -/

open scoped Classical

noncomputable section

/-- A set of numbers below `n` is listed in its fixed order in polynomial time, because this order is the usual one. -/
theorem Pke.Unif.PTime.listing_fin {α : Type} {e : α → Tree} {n : α → ℕ} {U : ∀ a, Finset (Fin (n a))} (hn : PTime e n)
    (hU : PTime e U) : PTime e fun a => listing (U a) :=
  PTime.congr (f := fun a => (List.finRange (n a)).filter (· ∈ U a)) (by ptime) fun _ => Pke.listing_fin _

namespace Pke.IndependentFactors.Pass

open Pke.Keys Pke.BiasedNoise Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded]
  [∀ a, Coded (Nd a)]

/-- The signature, its first region, the first region in which two names differ, and the order of its chunks are
computed from the input `e a` in polynomial time. -/
structure UMarks (e : α → Unif.Tree) (C : α → Codes) [∀ a, (C a).IsCoded] : Prop where
  codes : UCodes e C
  r₀ : PTime e fun a => r₀ (C a)
  diff : PTime (ext e fun a => ((C a).Area → (C a).Chunk) × ((C a).Area → (C a).Chunk))
    fun q => firstDifference q.2.1 q.2.2
  lt : PDec (ext e fun a => (C a).Chunk × (C a).Chunk) fun q => (fixedOrder (C q.1).Chunk).lt q.2.1 q.2.2

theorem UMarks.pull (h : UMarks e C) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UMarks e' fun a => C (φ a) :=
  ⟨h.codes.pull φ hφ, h.r₀.pull φ hφ, h.diff.pull _ (hφ.ext_map _), h.lt.pull _ (hφ.ext_map _)⟩

/-- Both regions are found by going through the list of all regions in increasing order. -/
theorem UMarks.of_listing (codes : UCodes e C) (areas : PTime e fun a => listing (Finset.univ : Finset (C a).Area))
    (lt : PDec (ext e fun a => (C a).Chunk × (C a).Chunk) fun q => (fixedOrder (C q.1).Chunk).lt q.2.1 q.2.2) :
    UMarks e C := by
  have first : PTime e fun a => BiasedNoise.r₀ (C a) :=
    .of_some (areas.head?.congr fun _ => (List.head?_eq_some_head _).symm)
  refine ⟨codes, first, ?_, lt⟩
  unfold BiasedNoise.firstDifference
  ptime

namespace UMarks

variable (h : UMarks e C) {t : α → Bool} {c : ∀ a, (C a).Region} {y : ∀ a, (C a).Chunk}
  {z z' : ∀ a, (C a).Area → (C a).Chunk}
include h

/-- The first region r₀ is computable. -/
@[ptime] theorem base : PTime e fun a => BiasedNoise.r₀ (C a) := h.r₀

/-- The first region in which two names differ is computable. -/
@[ptime] theorem differ (hz : PTime e z) (hz' : PTime e z') :
    PTime e fun a => BiasedNoise.firstDifference (z a) (z' a) :=
  h.diff.pull (fun a => ⟨a, z a, z' a⟩) (hz.pair hz').ptree_ext

/-- The literal of a region code at the region r₀, with a given sign and chunk, is computable. -/
@[ptime] theorem sgn (ht : PTime e t) (hc : PTime e c) (hy : PTime e y) :
    PTime e fun a => (firstRegionLit (t a) (c a) (y a) : Lit (Nd a) (C a)) := .litReg ht hc h.r₀ hy
end UMarks

end Pke.IndependentFactors.Pass
