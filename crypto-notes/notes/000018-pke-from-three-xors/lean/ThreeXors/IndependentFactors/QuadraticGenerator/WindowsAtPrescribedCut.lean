import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorAtPrescribedCut
import ThreeXors.IndependentFactors.QuadraticGenerator.GeneratorIsPseudorandom

/-! # The generator at a prescribed cut

Theorem 21.35(a) (`Sources.cutLaw`). The generator is secure for every labeling of the coordinates, and we use this
freedom twice. For each type we set aside one part of a partition, and give its coordinates the label of the left factor
outside the cut and that of the right factor inside it. So on this part the two factors respect the cut. The other
coordinates read their labels in a copy of the template that the name selects. So generators with different names have
overlapping windows. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys Filter Notions

/-- Source data (Definition 21.34). Each source has a partition, a region code and one embedding of the template for
each chunk, and all of these are disjoint. There is a part for each type, and one free part (`none`). -/
structure Sources (C : Codes) (b : ℕ) (Src : Type) : Type where
  /-- The partition whose parts are set aside for the types. -/
  part : Src ↪ C.Part
  /-- The region code that decides which chunk of the name a coordinate uses. -/
  region : Src ↪ C.Region
  /-- The part of each type, and the free part. -/
  cell : Option (Quad.Ty b) ↪ C.Cell
  /-- The embedding of the template that a chunk selects. -/
  copy : Src → C.Chunk → CodeEmb (Quad.template C b) C
  part_ne : ∀ so so' a p, (copy so' a).part p ≠ part so
  region_ne : ∀ so so' a r, (copy so' a).region r ≠ region so
  disjoint : Pairwise fun x x' : Src × C.Chunk => (copy x.1 x.2).Disjoint (copy x'.1 x'.2)

namespace Sources
variable {Nd J V Jx X Src : Type} [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] [Fintype X] [DecidableEq X]
  {C : Codes} {b : ℕ} (Sr : Sources C b Src) (Φ : Quad.Frame Nd J V Jx C b) (lam : ℕ) {σ : System Nd C X}
  (Λ : Levels σ)

/-- The pool of a source: the literals of its partition, its region code and its embeddings. -/
def Own (so : Src) (l : Lit Nd C) : Prop :=
  source l = some (.inr (.inr (Sr.part so))) ∨ MixOwn (Sr.region so) (Sr.copy so) l

variable (σ) in
/-- The set system with the labels of Theorem 21.35 for a source, a name and a cut. -/
noncomputable def system (so : Src) (n : C.Area → C.Chunk) (S : Finset X) : System Nd (Quad.template C b) X :=
  cutAt σ (Sr.part so) (Function.Embedding.some.trans Sr.cell) Φ.label (fun _ => S)
    (mix σ (Sr.region so) fun j => Sr.copy so (n j)).label

/-- The windows of the generator for a source, a name and a cut. -/
noncomputable def win (so : Src) (n : C.Area → C.Chunk) (S : Finset X) :
    Role (Quad.Ty b) × (Fin Φ.len → C.Chunk) → Finset X :=
  (Φ.law lam (σ := Sr.system Φ σ so n S) (Λ.relabel _)).win

/-- The literal of the part that is set aside for the type `t`. -/
def cellLit (so : Src) (t : Quad.Ty b) : Lit Nd C := .part true (Sr.part so) (Sr.cell (some t))

omit [Fintype Nd] in
/-- The partition of a source conflicts with no region code or embedding of any source. -/
theorem apart_part_mix (so so' : Src) :
    Apart (fun l : Lit Nd C => source l = some (.inr (.inr (Sr.part so)))) (MixOwn (Sr.region so') (Sr.copy so')) :=
  apart_of_source fun _ _ h h' e => by
    rcases h' with h' | ⟨a, _ | _ | _, h'⟩ <;> simp [← e, h, CodeEmb.src, (Sr.part_ne so so' _ _).symm] at h'

omit [Fintype Nd] in
/-- (Gen-pools): the pools of different sources do not conflict. -/
theorem apart : Pairwise fun so so' => Apart (Sr.Own (Nd := Nd) so) (Sr.Own so') := by
  intro so so' ne l l' h h'
  rcases h with h | h
  · rcases h' with h' | h'
    · exact fun e => ne (by simpa [h, h'] using source_eq_of_clash e)
    · exact Sr.apart_part_mix so so' l l' h h'
  rcases h' with h' | h'
  · exact (Sr.apart_part_mix so' so).symm l l' h h'
  rcases h with h | ⟨a, h⟩ <;> rcases h' with h' | ⟨a', h'⟩
  · exact fun e => ne (by simpa [h, h'] using source_eq_of_clash e)
  · exact CodeEmb.apart_region (Sr.region_ne so so' a') l l' h h'
  · exact (CodeEmb.apart_region (Sr.region_ne so' so a)).symm l l' h h'
  · exact (Sr.disjoint (i := (so, a)) (j := (so', a')) fun e => ne (congrArg Prod.fst e)).apart l l' h h'

/-- The literal of the free part. -/
def freeLit (so : Src) : Lit Nd C := .part true (Sr.part so) (Sr.cell none)

omit [Fintype Nd] [Fintype J] [Fintype V] [Fintype Jx] in
/-- On the free part the labels are those that the name selects, whatever the cut is. -/
theorem free_inter_subset (so n S) (L : Finset (Lit Nd (Quad.template C b))) :
    σ.real (Sr.freeLit so) ∩ (mix σ (Sr.region so) fun j => Sr.copy so (n j)).meet L ⊆ (Sr.system Φ σ so n S).meet L :=
  inter_subset_cutAt_meet fun _ => by simp

omit [Fintype Nd] in
/-- A window that is large within the free part is large with one more literal. -/
theorem inside_of_free {so c M} {W : Finset X} (h : Fresh (MixOwn (Sr.region so) (Sr.copy so)) c M)
    (sub : σ.real (Sr.freeLit so) ∩ σ.meet M ⊆ W) : Inside σ (Sr.Own so) (c + 1) .univ W :=
  ⟨_, (h.mono (fun _ => .inr) le_rfl).insert (l := Sr.freeLit so) (.inl rfl) fun l hl =>
    (Fresh.singleton (by rfl)).not_clash h (Sr.apart_part_mix so so) _ (Finset.mem_singleton_self _) l hl,
    by rwa [Finset.univ_inter, System.meet_insert]⟩

variable (top : Λ.B = b + 1)
include top

/-- Theorem 21.32(a) for the new labels: each window contains the set of a short term over the template. For a factor,
its label satisfies the term. -/
theorem exists_template_term (so n S c) : ∃ L, Fresh (c.1.elim ⊤ fun r l => l.Holds (Φ.label r.1 r.2)) 40 L ∧
    (Sr.system Φ σ so n S).meet L ⊆ Sr.win Φ lam Λ so n S c :=
  let ⟨L, hL, sub⟩ := (Φ.all_short lam (Λ.relabel _) top c.1).window ⟨∅, .empty, Finset.subset_univ _⟩ c.2
  ⟨L, hL, (Finset.univ_inter _).ge.trans sub⟩

/-- (Gen-cut). On the part of its type and on its side of the cut, every coordinate has the label of the factor, so only
the nodes of the term matter. -/
theorem exists_core (so n S) (r : Quad.Ty b × Fin 2) (w) : ∃ L, Fresh (· = Sr.cellLit so r.1) 42 L ∧
    σ.meet L ∩ cutSide S r.2 ⊆ Sr.win Φ lam Λ so n S (some r, w) := by
  obtain ⟨L, hL, sub⟩ := Sr.exists_template_term Φ lam Λ top so n S (some r, w)
  have holds : ∀ l ∈ L, l.Holds (Φ.label r.1 r.2) := (hL.mono (le_inf le_top le_rfl) le_rfl).holds
  have nodes := (fresh_nodeLits (L := L) (· = Sr.cellLit so r.1)).mono le_rfl hL.card_le
  refine ⟨_, (nodes.insert rfl fun l hl => ?_).mono le_rfl (by decide), .trans ?_ sub⟩
  · obtain ⟨ν, -, rfl⟩ := mem_nodeLits.1 hl
    exact not_clash_node _ _
  · rw [System.meet_insert, Finset.inter_right_comm]
    exact subset_cutAt_meet (S := fun _ => S) (cell := Function.Embedding.some.trans Sr.cell) holds

/-- (Gen-large). Two more literals fix the free part and one region, and there the term is read in a single
embedding. -/
theorem inside_win (so n S c) : Inside σ (Sr.Own so) 42 .univ (Sr.win Φ lam Λ so n S c) := by
  have : Nonempty C.Chunk := ⟨Φ.tag true⟩
  obtain ⟨L, hL, sub⟩ := Sr.exists_template_term Φ lam Λ top so n S c
  obtain ⟨M, hM, mixed⟩ := exists_subset_mix (σ := σ) (Sr.region_ne so so) n hL
  exact Sr.inside_of_free hM ((Finset.inter_subset_inter_left mixed).trans
    ((Sr.free_inter_subset Φ so n S L).trans sub))

/-- (Gen-names). In a region where the names differ, the two terms are read in disjoint embeddings, so they do not
conflict. -/
theorem inside_win_inter (so n n' S S' c c') (ne : n ≠ n') :
    Inside σ (Sr.Own so) (2 * 42) .univ (Sr.win Φ lam Λ so n S c ∩ Sr.win Φ lam Λ so n' S' c') := by
  have : Nonempty C.Chunk := ⟨Φ.tag true⟩
  obtain ⟨L, hL, sub⟩ := Sr.exists_template_term Φ lam Λ top so n S c
  obtain ⟨L', hL', sub'⟩ := Sr.exists_template_term Φ lam Λ top so n' S' c'
  obtain ⟨M, hM, mixed⟩ := exists_subset_mix_inter (σ := σ) (Sr.region_ne so so)
    (fun a a' h => Sr.disjoint (i := (so, a)) (j := (so, a')) fun e => h (congrArg Prod.snd e)) ne hL hL'
  refine (Sr.inside_of_free hM ((Finset.inter_subset_inter_left mixed).trans ?_)).mono le_rfl (by decide) le_rfl le_rfl
  rw [Finset.inter_inter_distrib_left]
  exact Finset.inter_subset_inter ((Sr.free_inter_subset Φ so n S L).trans sub)
    ((Sr.free_inter_subset Φ so n' S' L').trans sub')

/-- **Theorem 21.35(a).** The generator family of term width 42. -/
noncomputable def cutLaw : CutLaw σ Src (Quad.Ty b) (Fin Φ.len → C.Chunk) where
  own := Sr.Own
  size := 42
  cell := Sr.cellLit
  win := Sr.win Φ lam Λ
  core so n S r w := (Sr.exists_core Φ lam Λ top so n S r w).choose
  apart := Sr.apart
  own_cell _ _ := .inl rfl
  core_fresh so n S r w := (Sr.exists_core Φ lam Λ top so n S r w).choose_spec.1
  core_subset so n S r w := (Sr.exists_core Φ lam Λ top so n S r w).choose_spec.2
  term so n S c := (Sr.inside_win Φ lam Λ top so n S c).choose
  term_fresh so n S c := (Sr.inside_win Φ lam Λ top so n S c).choose_spec.1
  term_subset so n S c := (Finset.univ_inter _).ge.trans (Sr.inside_win Φ lam Λ top so n S c).choose_spec.2
  pair := Sr.inside_win_inter Φ lam Λ top

end Sources

end Pke.IndependentFactors
