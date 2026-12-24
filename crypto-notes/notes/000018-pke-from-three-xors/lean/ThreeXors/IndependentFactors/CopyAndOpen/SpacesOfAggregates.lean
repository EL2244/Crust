import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies

/-! # The spaces of the aggregates

An aggregate keeps its space when two copies are composed, and when a copy along a binary tree is made into an
opening. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Copy

open Pke.Keys

variable {X : Type}

section Comp
variable {P : Pairs X} (σ : Copy P) {w : P.O → σ.Comp → Fin 2 → Finset X} (σ' : Copy (.ofComps P.O σ.Comp w))

/-- An aggregate of the first copy keeps its space. -/
theorem space_comp_inl (l : σ.L) : (σ.comp σ').space (.inl l) = σ.space l :=
  iSup_congr fun _ => by simp [iSup_sum]

/-- An aggregate of the second copy keeps its space. -/
theorem space_comp_inr (l : σ'.L) : (σ.comp σ').space (.inr l) = σ'.space l :=
  iSup_congr fun _ => by simp [iSup_sum]

end Comp

/-- The opening has the same posts as its copy, so its aggregates have the same spaces. -/
theorem space_rename {Cell Name Comp : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Comp] {m : ℕ}
    {w : Cell → Word m → Comp → Fin 2 → Finset X} (σ : Copy (rounds w)) (D : Cell → Finset X)
    (free : Cell → Keys.Sub X) (nm : Name → Word m) (l : σ.L) : (σ.rename D free nm).space l = σ.space l :=
  le_antisymm (iSup₂_le fun κ i => le_iSup₂_of_le (κ, i.1) i.2 le_rfl)
    (iSup₂_le fun o i => le_iSup₂_of_le o.1 ⟨o.2, i⟩ le_rfl)

end Pke.IndependentFactors.Copy
