import ThreeXors.IndependentFactors.QuadraticGenerator.WindowsAtPrescribedCut
import ThreeXors.IndependentFactors.RunningTime.RelabeledSetSystems
import ThreeXors.IndependentFactors.RunningTime.WindowsOfGenerator

/-! # Computing the generator family

This is a form of Theorem 21.35(c). From the set system with its filtration, the source data and the naming data, we
compute in polynomial time the windows of the quadratic generator at any source, name and cut (`USources.cutWindows`),
and a short term in each of them (`USources.exists_terms`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors.Time

open Pke.Keys Unif

variable {α α' : Type} {e : α → Unif.Tree} {e' : α' → Unif.Tree} {Nd J V Jx X Src : α → Type} {C : α → Codes} {b : ℕ}
  [∀ a, (C a).IsCoded] [∀ a, Coded (Src a)]

/-- Source data (Definition 21.34) are computable in polynomial time: the parts for the types, and the partition, region
code and embeddings of the template for each source. -/
structure USources (e : α → Unif.Tree) (Sr : ∀ a, Sources (C a) b (Src a)) : Prop where
  part : PTime (ext e Src) fun q => (Sr q.1).part q.2
  region : PTime (ext e Src) fun q => (Sr q.1).region q.2
  cell : PTime e fun a => ⇑(Sr a).cell
  copy : UCodeEmb (ext e fun a => Src a × (C a).Chunk) fun q => (Sr q.1).copy q.2.1 q.2.2

namespace USources
variable {Sr : ∀ a, Sources (C a) b (Src a)} (h : USources e Sr)
include h

theorem pull (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : USources e' fun a => Sr (φ a) :=
  ⟨h.part.pull _ (hφ.ext_map _), h.region.pull _ (hφ.ext_map _), h.cell.pull φ hφ, h.copy.pull _ (hφ.ext_map _)⟩

variable [∀ a, Coded (Nd a)] {so : ∀ a, Src a} (hso : PTime e so)
include hso

theorem part_of : PTime e fun a => (Sr a).part (so a) := h.part.subst (f := fun a => (Sr a).part) hso
theorem region_of : PTime e fun a => (Sr a).region (so a) := h.region.subst (f := fun a => (Sr a).region) hso

/-- The pool of a source is decidable. -/
theorem own {l : ∀ a, Lit (Nd a) (C a)} (chunk : Unif.Listed e fun a => (C a).Chunk) (hl : PTime e l) :
    PDec e fun a => (Sr a).Own (so a) (l a) :=
  .or (.eq (ptime_source hl) (h.part_of hso).inr.inr.some)
    (pdec_mixOwn chunk (h.region_of hso) h.copy⟪fun q => ⟨q.1, so q.1, q.2⟩⟫ hl)
theorem cellLit {t : α → Quad.Ty b} (ht : PTime e t) :
    PTime e fun a => ((Sr a).cellLit (so a) (t a) : Lit (Nd a) (C a)) :=
  .litPart (.const _) (h.part_of hso) (h.cell.app _ _ ht.some)

variable [∀ a, Coded (J a)] [∀ a, Coded (V a)] [∀ a, Coded (Jx a)] [∀ a, Coded (X a)] [∀ a, Fintype (Nd a)]
  [∀ a, Fintype (J a)] [∀ a, Fintype (V a)] [∀ a, Fintype (Jx a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {Φ : ∀ a, Quad.Frame (Nd a) (J a) (V a) (Jx a) (C a) b} {σ : ∀ a, System (Nd a) (C a) (X a)} (hΦ : UFrame e Φ)
  (hσ : USystem e σ)
include hΦ hσ

/-- The relabeled set system for a source, a name and a cut is computable. -/
theorem system {n : ∀ a, (C a).Area → (C a).Chunk} {S : ∀ a, Finset (X a)} (hn : PTime e n) (hS : PTime e S) :
    USystem e fun a => (Sr a).system (Φ a) (σ a) (so a) (n a) (S a) :=
  have codes := ucodes_template hΦ.codes b
  usystem_cutAt hσ codes (h.part_of hso) (.lam (.const _) (h.cell.weaken.app _ _ PTime.var.some)) hΦ.label
    (.lam (.const _) hS.weaken)
    (usystem_mix hσ codes (h.region_of hso) h.copy⟪fun q => ⟨q.1, so q.1, n q.1 q.2⟩⟫).label

omit hso

variable {Λ : ∀ a, Levels (σ a)} (hΛ : ULevels e Λ) (lam : α → ℕ) (top : ∀ a, (Λ a).B = b + 1)
include hΛ

/-- The windows of the generator family are computable: relabel the set system, and compute the generator there. -/
theorem cutWindows : UCutWindows e fun a => (Sr a).cutLaw (Φ a) (lam a) (Λ a) (top a) where
  sys := hσ
  ty := .const _
  cmp := hΦ.names
  size := ⟨42, fun _ => rfl⟩
  own := (h.pull _ ptree_ext).own PTime.var.fst (hσ.codes.chunk.pull _ ptree_ext) PTime.var.snd
  cell := (h.pull _ ptree_ext).cellLit PTime.var.fst PTime.var.snd
  win :=
    have hΦ := hΦ.pull _ ptree_ext
    have hΛ := hΛ.pull _ ptree_ext
    UQuad.law ⟨hΦ, (h.pull _ ptree_ext).system PTime.var.fst hΦ (hσ.pull _ ptree_ext) PTime.var.snd.fst
      PTime.var.snd.snd.fst, hΛ.B, hΛ.lows, hΛ.deps⟩ PTime.var.snd.snd.snd

/-- The short terms can be chosen so that the whole generator family is computable. -/
theorem exists_terms : ∃ T : ∀ a, ((Sr a).cutLaw (Φ a) (lam a) (Λ a) (top a)).Terms,
    UCutLaw e fun a => ((Sr a).cutLaw (Φ a) (lam a) (Λ a) (top a)).withTerms (T a) :=
  (h.cutWindows hΦ hσ hΛ lam top).exists_terms

end USources

end Pke.IndependentFactors.Time
