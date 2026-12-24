import ThreeXors.Compression.RunningTime.GridsAndAtoms
import ThreeXors.ThinTables.Windows.RelabelingSetSystems

/-! # Computing relabeled set systems

The generator at a prescribed cut (Section 21.8) runs on the given set system with new labels. The labels are first read
through embeddings of the template that a name chooses (`usystem_mix`), and then prescribed on some parts of a partition
according to the cut (`usystem_cutAt`). Both steps take polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Time

open Finset Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd X ι κ : α → Type} {C C₀ : α → Codes}
  [∀ a, (C a).IsCoded] [∀ a, (C₀ a).IsCoded] [∀ a, Coded (Nd a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

open Classical in
/-- An injective map given by its table can be inverted by a search. -/
@[ptime] theorem ptime_partialInv [∀ a, Finite (ι a)] {f : ∀ a, ι a ↪ κ a} {y : ∀ a, κ a}
    (hf : PTime e fun a => ⇑(f a)) (hy : PTime e y) : PTime e fun a => Function.partialInv (f a) (y a) :=
  have := hf.listed
  (UFew.dite_choose (P := fun a x => f a x = y a) (g := fun _ => some) (.of_pdec this (by ptime))
    (fun a _ _ h h' => congrArg some ((f a).injective (h.trans h'.symm))) (by ptime) .none).congr fun _ => rfl

/-- An embedding of one signature in another (Definition 21.34) is computable in polynomial time. -/
structure UCodeEmb (e : α → Unif.Tree) (i : ∀ a, CodeEmb (C₀ a) (C a)) : Prop where
  region : PTime e fun a => ⇑(i a).region
  area : PTime e fun a => ⇑(i a).area
  area_symm : PTime e fun a => ⇑(i a).area.symm
  chunk : PTime e fun a => ⇑(i a).chunk
  plain : PTime e fun a => ⇑(i a).plain
  part : PTime e fun a => ⇑(i a).part
  cell : PTime e fun a => ⇑(i a).cell

namespace UCodeEmb
variable {i : ∀ a, CodeEmb (C₀ a) (C a)} (h : UCodeEmb e i)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : UCodeEmb e' fun a => i (φ a) :=
  ⟨h.region.pull φ hφ, h.area.pull φ hφ, h.area_symm.pull φ hφ, h.chunk.pull φ hφ, h.plain.pull φ hφ,
    h.part.pull φ hφ, h.cell.pull φ hφ⟩

/-- So is a label read through the embedding. -/
theorem label {ω : ∀ a, (C a).Label} (hω : PTime e ω) : PTime e fun a => (i a).pull (ω a) := by
  obtain ⟨region, area, _, chunk, plain, part, _⟩ := h
  have := region.listed
  have := area.listed
  have := chunk.listed
  have := plain.listed
  have := part.listed
  unfold CodeEmb.pull
  ptime

/-- It is decidable whether the embedding occupies the source of a literal. -/
theorem own {l : ∀ a, Lit (Nd a) (C a)} (hl : PTime e l) : PDec e fun a => (i a).Own (l a) := by
  obtain ⟨region, -, -, -, plain, part, -⟩ := h
  have := region.listed
  have := plain.listed
  have := part.listed
  exact PDec.congr (p := fun a => (∃ v, source (l a) = some (.inl ((i a).region v))) ∨
    (∃ v, source (l a) = some (.inr (.inl ((i a).plain v)))) ∨ ∃ v, source (l a) = some (.inr (.inr ((i a).part v))))
    (by ptime) fun _ => by simp [CodeEmb.Own, CodeEmb.src]

end UCodeEmb

/-- It is decidable whether a literal belongs to the region code `r` or to one of a list of embeddings. -/
theorem pdec_mixOwn [∀ a, Finite (ι a)] {r : ∀ a, (C a).Region} {i : ∀ a, ι a → CodeEmb (C₀ a) (C a)}
    {l : ∀ a, Lit (Nd a) (C a)} (hι : Listed e ι) (hr : PTime e r) (hi : UCodeEmb (ext e ι) fun q => i q.1 q.2)
    (hl : PTime e l) : PDec e fun a => MixOwn (r a) (i a) (l a) :=
  .or (by ptime) (.ex hι (hi.own hl.weaken))

variable [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] {σ : ∀ a, System (Nd a) (C a) (X a)}
  (hσ : USystem e σ) (hC : UCodes e C₀)
include hσ hC

/-- A computable set system with new computable labels is computable. -/
theorem usystem_relabel {f : ∀ a, X a → (C₀ a).Label} (hf : PTime e f) : USystem e fun a => relabel (σ a) (f a) :=
  ⟨hC, hf, hσ.low, hσ.path, hσ.below, hσ.depth, hσ.root, hσ.mid, hσ.last⟩

/-- The labels that are read, in each region of the code `r`, through that region's embedding. -/
theorem usystem_mix {r : ∀ a, (C a).Region} {i : ∀ a, (C a).Area → CodeEmb (C₀ a) (C a)} (hr : PTime e r)
    (hi : UCodeEmb (ext e fun a => (C a).Area) fun q => i q.1 q.2) : USystem e fun a => mix (σ a) (r a) (i a) :=
  have := hσ.label
  usystem_relabel hσ hC (.lam hσ.points
    ((hi⟪fun q => ⟨q.1, ((σ q.1).label q.2).area (r q.1)⟩⟫ : UCodeEmb (ext e X) _).label hσ.label.unlam))

/-- The labels that are prescribed on some parts of the partition `p`, one on each side of a cut. -/
theorem usystem_cutAt [∀ a, DecidableEq (X a)] [∀ a, Finite (ι a)] {p : ∀ a, (C a).Part} {cell : ∀ a, ι a ↪ (C a).Cell}
    {om : ∀ a, ι a → Fin 2 → (C₀ a).Label} {S : ∀ a, ι a → Finset (X a)} {base : ∀ a, X a → (C₀ a).Label}
    (hp : PTime e p) (hcell : PTime e fun a => ⇑(cell a)) (hom : PTime e om) (hS : PTime e S) (hbase : PTime e base) :
    USystem e fun a => cutAt (σ a) (p a) (cell a) (om a) (S a) (base a) :=
  have := hσ.label
  have := hσ.points
  usystem_relabel hσ hC (by ptime)

end Pke.IndependentFactors.Time
