import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import Foundations.PolyTime.Bits.Spanned

/-! # Computing spanning sets of thin codes

A form of Lemma 29.8(f). If tables have polynomial length and the window W is computable in polynomial time, then so is
a list that spans Bl(W) (`uSpan_Bl`). The same follows for the code U_κ of a set system (`USystem.space`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e : α → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- A list that spans Bl(W) is computable in polynomial time: take tables that span everything and set the coordinates
in W to zero. -/
theorem uSpan_Bl (hX : Listed e X) (bd : PBound e fun a => 2 ^ Fintype.card (X a)) {W : ∀ a, Finset (X a)}
    (hW : PTime e W) : USpan e fun a => Bl (W a) := by
  have points : Listed e fun a => X a → F2 := .tables hX bd
  refine ((USpan.top (W := fun a => Table (X a)) (by ptime)).map
    (A := fun a => LinearMap.funLeft F2 F2 (zeroOn (W a))) ?_).congr fun a => le_antisymm
      (fun f hf => ⟨f, trivial, funext (Bl.apply_zeroOn hf)⟩) fun _ ⟨f, _, eq⟩ => eq ▸ ?_
  · change PTime _ fun p : Σ a, Table (X a) => fun x : X p.1 → F2 => p.2 fun c => if c ∈ W p.1 then 0 else x c
    ptime
  · exact Bl.mono (Bl.comp_zeroOn (W := ∅) (f := f) (by simp) (W a)) Finset.subset_union_left

/-- For constant κ, a list that spans U_κ is computable in polynomial time. -/
theorem USystem.space {σ : ∀ a, System (Nd a) (C a) (X a)} (h : USystem e σ)
    (bd : PBound e fun a => 2 ^ Fintype.card (X a)) (ka : ℕ) : USpan e fun a => (σ a).space ka := by
  have sets := h.lit.card_le_const ka
  let T (a) := {L : {L : Finset (Lit (Nd a) (C a)) // L.card ≤ ka} // NoClash L.1}
  have terms : Listed e T := sets.subtype (.noClash (L := fun p : Σ a, {L : Finset (Lit (Nd a) (C a)) // L.card ≤ ka} =>
    p.2.1) .var)
  have up := ptree_ext (e := e) (ι := fun a => Zone × T a)
  have each := uSpan_Bl (h.points.pull _ up) (bd.pull _ up)
    ((h.pull _ up).ptime_basicSet (z := fun p => p.2.1) (L := fun p => p.2.2.1.1) PTime.var.fst PTree.self.snd.snd)
  exact (USpan.iSup (U := fun a (q : Zone × T a) => Bl ((σ a).basicSet q.1 q.2.1.1))
    (.prod (.const _) terms) each).congr
    fun a => le_antisymm (iSup_le fun z => iSup₂_le fun L hL => le_iSup_of_le (z, ⟨⟨L, hL.1⟩, hL.2⟩) le_rfl)
      (iSup_le fun q => System.Bl_basicSet_le_space _ q.2.1.2 q.2.2)

end Pke.IndependentFactors
