import ThreeXors.Background.Library
import ThreeXors.IndependentFactors.RunningTime.OneBitStretchGenerator
import ThreeXors.IndependentFactors.RunningTime.PrescribedCutsAndForests

/-! # One bit of stretch from the generator family

Any member of a computable generator family gives a pseudorandom generator that stretches by one bit, as Proposition
29.10(ii) requires. Its windows are large enough for `OneBitStretchGenerator`, because each contains the set of a short
term. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Split
open Filter Finset Notions Pke.Keys Pke.IndependentFactors Pke.IndependentFactors.Time Unif

/-- The member of a generator family at a given source and name, with the empty cut, gives a computable generator `G`
with one bit of stretch. It is as secure as the family, provided that there are at most 2^i components and the sets of
short terms have more than `i` elements. -/
theorem exists_uStep_of_cutLaw {α : Type} {e : α → Unif.Tree} {n : α → ℕ} {Nd Src Ty Cmp : α → Type} {C : α → Codes}
    [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Finite (Nd a)] [∀ a, Coded (Src a)] [∀ a, Coded (Ty a)]
    [∀ a, Coded (Cmp a)] [∀ a, Fintype (Ty a)] [∀ a, Fintype (Cmp a)] {σ : ∀ a, System (Nd a) (C a) (Fin (n a))}
    {L : ∀ a, CutLaw (σ a) (Src a) (Ty a) (Cmp a)} {so : ∀ a, Src a} {name : ∀ a, (C a).Area → (C a).Chunk}
    (h : UCutWindows e L) (hn : PTime e n) (points : PBound e fun a => 2 ^ n a) (hso : PTime e so)
    (hname : PTime e name) : ∃ (N c : α → ℕ) (G : ∀ a, V (N a) → V (N a) × F2), UStep e G c ∧ ∀ a ka i d,
      (Fintype.card (Ty a) * 2 + 1) * Fintype.card (Cmp a) ≤ 2 ^ i → i < d → (L a).size ≤ ka → (σ a).Meets ka d →
      ∀ s ε, (L a).Holds s ε → Pseudorandom s ε (G a) := by
  obtain ⟨N, c, G, step, safe⟩ := exists_uStep_of_quadratic (q := fun a => (L a).law (so a) (name a) ∅) hn points h.ty
    ((h.ty.prod (.const _)).option.prod h.cmp) PTime.var.fst
    ((h.pull _ ptree_ext).win_of hso.weaken hname.weaken .empty .var)
  refine ⟨N, c, G, step, fun a ka i d few lt short meets s ε holds =>
    safe a i d (by simpa using few) lt (fun γ => ?_) s ε (holds _ _ _)⟩
  obtain ⟨t, ht, sub⟩ := (L a).short (so a) (name a) ∅ γ
  exact (meets .all t (ht.card_le.trans short) ht.noClash).trans (card_le_card sub)

end Pke.Split
