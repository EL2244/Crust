import ThreeXors.Pads.Tree.TruncatedTree
import ThreeXors.ThinTables.Windows.ChainOfLevels
import ThreeXors.ThinTables.Windows.StocksOfLiterals

/-! # New labels on the same tree

Definition 21.34, and the set theory in the proof of Theorem 21.35. The windows of the quadratic generator are defined
once, over a small signature C₀, the template. Many generators are obtained from that one by giving the coordinates new
labels over C₀, while the nodes keep their sets (`relabel`).

The new label is read from the old one through an embedding of the template (`CodeEmb`). In `mix` the embedding depends
on the region of the coordinate, which makes the windows for different names overlap. In `cutAt` the label is prescribed
on the two sides of a given cut, which makes the windows fit the cut. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

variable {Nd : Type} {C₀ C₁ C : Codes} {X : Type}

/-- The system with its labels replaced by `f` and its nodes unchanged. -/
def relabel (σ : System Nd C X) (f : X → C₀.Label) : System Nd C₀ X := { σ with label := f }

section Relabel
variable [Fintype X] [DecidableEq X] (σ : System Nd C X) (f : X → C₀.Label)

omit [Fintype X] [DecidableEq X] in
@[simp] theorem relabel_label : (relabel σ f).label = f := rfl

omit [Fintype X] in
@[simp] theorem relabel_la (ν : Nd) : (relabel σ f).la ν = σ.la ν := rfl

@[simp] theorem relabel_zone (z : Zone) : (relabel σ f).zone z = σ.zone z := by cases z <;> rfl

omit [Fintype X] in
@[simp] theorem relabel_padTree [Fintype Nd] (J : Type) [Fintype J] (e lam : ℕ) :
    (relabel σ f).padTree J e lam = σ.padTree J e lam := rfl

variable {σ f} in
/-- After relabeling, the literals of a term test the new label, and its nodes have their old sets. -/
theorem mem_relabel_meet {L : Finset (Lit Nd C₀)} {x : X} :
    x ∈ (relabel σ f).meet L ↔ ∀ l ∈ L, l.Holds (f x) ∧ ∀ ν, l = .node ν → x ∈ σ.la ν := by
  simp only [System.mem_meet, System.mem_real, relabel_label, relabel_la]

variable {σ} in
/-- A filtration does not depend on the labels. -/
def Levels.relabel (Λ : Levels σ) : Levels (relabel σ f) := { Λ with }

end Relabel

/-- An embedding of the signature C₀ in the signature C (Definition 21.34). -/
structure CodeEmb (C₀ C : Codes) : Type where
  region : C₀.Region ↪ C.Region
  area : C₀.Area ≃ C.Area
  chunk : C₀.Chunk ↪ C.Chunk
  plain : C₀.Plain ↪ C.Plain
  part : C₀.Part ↪ C.Part
  cell : C₀.Cell ↪ C.Cell

namespace CodeEmb

variable (i : CodeEmb C₀ C) (i' : CodeEmb C₁ C)

open Classical in
/-- The label over C₀ that is read from a label over C through the embedding, the paper's ι*λ. -/
noncomputable def pull (ω : C.Label) : C₀.Label where
  area r := i.area.symm (ω.area (i.region r))
  half r j a := ω.half (i.region r) (i.area j) (i.chunk a)
  plain y := ω.plain (i.plain y)
  cell p := (ω.cell (i.part p)).bind (Function.partialInv i.cell)

/-- The image of a literal under the embedding. Nodes are fixed. -/
def lit : Lit Nd C₀ ↪ Lit Nd C where
  toFun
    | .node ν => .node ν
    | .reg s r j a => .reg s (i.region r) (i.area j) (i.chunk a)
    | .plain s y => .plain s (i.plain y)
    | .part s p c => .part s (i.part p) (i.cell c)
  inj' l l' h := by cases l <;> cases l' <;> simp_all

@[simp] theorem lit_node (ν : Nd) : i.lit (.node ν) = .node ν := rfl
@[simp] theorem lit_reg (s r j a) :
    i.lit (.reg s r j a : Lit Nd C₀) = .reg s (i.region r) (i.area j) (i.chunk a) := rfl
@[simp] theorem lit_plain (s y) : i.lit (.plain s y : Lit Nd C₀) = .plain s (i.plain y) := rfl
@[simp] theorem lit_part (s p c) : i.lit (.part s p c : Lit Nd C₀) = .part s (i.part p) (i.cell c) := rfl

/-- The label read through the embedding satisfies a literal exactly if the original label satisfies its image. -/
theorem holds_pull {l : Lit Nd C₀} {ω : C.Label} : l.Holds (i.pull ω) ↔ (i.lit l).Holds ω := by
  classical
  cases l with
  | part s p c =>
    have : (ω.cell (i.part p)).bind (Function.partialInv i.cell) = some c ↔ ω.cell (i.part p) = some (i.cell c) := by
      cases ω.cell (i.part p) <;> simp [i.cell.injective.isPartialInv c, eq_comm]
    simp only [Lit.Holds, pull, lit_part, this]
  | _ => simp [Lit.Holds, pull, Equiv.symm_apply_eq]

@[simp] theorem clash_lit {l l' : Lit Nd C₀} : (i.lit l).Clash (i.lit l') ↔ l.Clash l' := by
  cases l <;> cases l' <;> simp [Lit.Clash]

@[simp] theorem noClash_map {L : Finset (Lit Nd C₀)} : NoClash (L.map i.lit) ↔ NoClash L := by simp [NoClash]

/-- The image under the embedding of a source: a region code, a bipartition or a partition. -/
def src : C₀.Region ⊕ C₀.Plain ⊕ C₀.Part ↪ C.Region ⊕ C.Plain ⊕ C.Part := i.region.sumMap (i.plain.sumMap i.part)

/-- The pool of the embedding: the literals of the sources that it occupies. -/
def Own (l : Lit Nd C) : Prop := ∃ v, source l = some (i.src v)

/-- The two embeddings occupy different region codes, bipartitions and partitions. -/
structure Disjoint : Prop where
  region : ∀ r r', i.region r ≠ i'.region r'
  plain : ∀ y y', i.plain y ≠ i'.plain y'
  part : ∀ p p', i.part p ≠ i'.part p'

variable {i i'}

/-- Embeddings that occupy different sources have non-conflicting pools. -/
theorem Disjoint.apart (h : i.Disjoint i') : Apart (i.Own (Nd := Nd)) i'.Own :=
  apart_of_source fun _ _ ⟨v, hv⟩ ⟨v', hv'⟩ e => by
    have e := Option.some.inj (hv.symm.trans (e.trans hv'))
    rcases v with _ | _ | _ <;> rcases v' with _ | _ | _ <;> simp [src, h.region, h.plain, h.part] at e

/-- The literals of a region code that the embedding does not occupy do not conflict with its pool. -/
theorem apart_region {r : C.Region} (h : ∀ r₀, i.region r₀ ≠ r) :
    Apart (fun l : Lit Nd C => source l = some (.inl r)) i.Own :=
  apart_of_source fun _ _ hv ⟨v, hv'⟩ e => by
    have e := Option.some.inj (hv'.symm.trans (e.symm.trans hv))
    rcases v with _ | _ | _ <;> simp [src, h] at e

variable (i) [Fintype X] [DecidableEq X] (σ : System Nd C X)

/-- The set system over C₀ in which every label is read through the embedding. -/
noncomputable def system : System Nd C₀ X := relabel σ fun x => i.pull (σ.label x)

@[simp] theorem system_real (l : Lit Nd C₀) : (i.system σ).real l = σ.real (i.lit l) := by
  ext x
  rw [System.mem_real, System.mem_real, ← holds_pull]
  cases l <;> simp [system]

@[simp] theorem system_meet (L : Finset (Lit Nd C₀)) : (i.system σ).meet L = σ.meet (L.map i.lit) := by
  ext x
  simp [System.mem_meet]

end CodeEmb

section Fresh
variable {own : Lit Nd C₀ → Prop} {c c' : ℕ} {L L' : Finset (Lit Nd C₀)}

/-- The image of a pool term is a term of the pool of the embedding. -/
theorem Fresh.map (h : Fresh own c L) (i : CodeEmb C₀ C) : Fresh i.Own c (L.map i.lit) := by
  refine ⟨i.noClash_map.2 h.noClash, by simpa using h.card_le, fun l hl => ?_⟩
  obtain ⟨l, -, rfl⟩ := mem_map.1 hl
  cases l
  exacts [.inl ⟨_, rfl⟩, .inr ⟨.inl _, rfl⟩, .inr ⟨.inr (.inl _), rfl⟩, .inr ⟨.inr (.inr _), rfl⟩]

/-! ## Embeddings that depend on the region -/

variable [Fintype X] [DecidableEq X] {σ : System Nd C X} {r : C.Region}

/-- The set system in which the coordinates in the region j of the region code r read their labels through the embedding
`i j`. -/
noncomputable def mix (σ : System Nd C X) (r : C.Region) (i : C.Area → CodeEmb C₀ C) : System Nd C₀ X :=
  relabel σ fun x => (i ((σ.label x).area r)).pull (σ.label x)

/-- A coordinate lies in the new set of a term if it lies in the old set of the term's image under the embedding of its
region. -/
theorem mem_mix_meet {i : C.Area → CodeEmb C₀ C} {x : X} :
    x ∈ (mix σ r i).meet L ↔ x ∈ σ.meet (L.map (i ((σ.label x).area r)).lit) := by
  rw [← CodeEmb.system_meet, mix, CodeEmb.system, mem_relabel_meet, mem_relabel_meet]

/-- If the term M has a literal that fixes the region j, and contains the image of L under `i j`, then its set lies in
the new set of L. -/
theorem meet_subset_mix (i : C.Area → CodeEmb C₀ C) (s : Bool) (j : C.Area) (a : C.Chunk) {M : Finset (Lit Nd C)}
    (reg : .reg s r j a ∈ M) (sub : L.map (i j).lit ⊆ M) : σ.meet M ⊆ (mix σ r i).meet L := fun x hx => by
  rw [mem_mix_meet, (System.mem_real_reg.1 (System.mem_meet.1 hx _ reg)).1]
  exact System.meet_antitone sub hx

/-- The pool of the region code r together with the pools of all the embeddings. -/
def MixOwn {A : Type} (r : C.Region) (i : A → CodeEmb C₀ C) (l : Lit Nd C) : Prop :=
  source l = some (.inl r) ∨ ∃ a, (i a).Own l

variable {A : Type} {i : A → CodeEmb C₀ C}

/-- A literal of the region code r can be added to a term of the pools of the embeddings, if none of them occupies r. -/
theorem Fresh.insert_reg {M : Finset (Lit Nd C)} (h : Fresh (fun l => ∃ a, (i a).Own l) c M)
    (off : ∀ a r₀, (i a).region r₀ ≠ r) (s : Bool) (j : C.Area) (a : C.Chunk) :
    Fresh (MixOwn r i) (c + 1) (Insert.insert (.reg s r j a) M) :=
  (h.mono (fun _ => .inr) le_rfl).insert (.inl rfl) fun l hl => (h.mem l hl).elim (fun ⟨_, e⟩ => by simp [e])
    fun ⟨b, e⟩ => CodeEmb.apart_region (off b) _ l rfl e

/-- Let a name z pick one embedding for each region. The new set of a term is still large: it contains the old set of a
term with one more literal. This is the step behind (Gen-large). -/
theorem exists_subset_mix [Nonempty C.Chunk] (off : ∀ a r₀, (i a).region r₀ ≠ r) (z : C.Area → A)
    (h : Fresh own c L) : ∃ M, Fresh (MixOwn r i) (c + 1) M ∧ σ.meet M ⊆ (mix σ r fun j => i (z j)).meet L := by
  obtain ⟨j⟩ := C.nonemptyArea
  obtain ⟨a⟩ := ‹Nonempty C.Chunk›
  exact ⟨_, ((h.map (i (z j))).mono (fun _ e => ⟨_, e⟩) le_rfl).insert_reg off true j a,
    meet_subset_mix _ true j a (mem_insert_self ..) (subset_insert ..)⟩

/-- The new sets of two terms, under two different names, have a large intersection. In a region where the names differ
they use disjoint embeddings, so the images of the terms cannot conflict. This is the step behind (Gen-names). -/
theorem exists_subset_mix_inter [Nonempty C.Chunk] (off : ∀ a r₀, (i a).region r₀ ≠ r)
    (apart : Pairwise fun a a' => (i a).Disjoint (i a')) {z z' : C.Area → A} (ne : z ≠ z')
    {own' : Lit Nd C₀ → Prop} (h : Fresh own c L) (h' : Fresh own' c' L') :
    ∃ M, Fresh (MixOwn r i) (c + c' + 1) M ∧
      σ.meet M ⊆ (mix σ r fun j => i (z j)).meet L ∩ (mix σ r fun j => i (z' j)).meet L' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  obtain ⟨a⟩ := ‹Nonempty C.Chunk›
  refine ⟨_, (((h.map (i (z j))).union (h'.map (i (z' j))) (apart hj).apart).mono
    (fun _ e => e.elim (⟨_, ·⟩) (⟨_, ·⟩)) le_rfl).insert_reg off true j a, subset_inter ?_ ?_⟩
  · exact meet_subset_mix _ true j a (mem_insert_self ..) (subset_union_left.trans (subset_insert ..))
  · exact meet_subset_mix _ true j a (mem_insert_self ..) (subset_union_right.trans (subset_insert ..))

end Fresh

/-! ## Prescribing the labels on certain parts of a partition -/

section Cut
variable {L : Finset (Lit Nd C₀)}

open Classical in
/-- The nodes of the term L, as a term over the signature C. -/
noncomputable def nodeLits (C : Codes) (L : Finset (Lit Nd C₀)) : Finset (Lit Nd C) :=
  (L.preimage .node fun _ _ _ _ => Lit.node.inj).image .node

theorem mem_nodeLits {l : Lit Nd C} : l ∈ nodeLits C L ↔ ∃ ν, .node ν ∈ L ∧ .node ν = l :=
  open Classical in mem_image.trans (exists_congr fun _ => and_congr_left' mem_preimage)

/-- The nodes of a term form a term of every pool. -/
theorem fresh_nodeLits (own : Lit Nd C → Prop) : Fresh own #L (nodeLits C L) := by
  refine ⟨fun l hl l' _ => ?_, card_image_le.trans (card_le_card_of_injOn .node (fun _ => mem_preimage.1)
    fun _ _ _ _ => Lit.node.inj), fun l hl => ?_⟩ <;> obtain ⟨ν, -, rfl⟩ := mem_nodeLits.1 hl
  exacts [not_node_clash _ _, .inl ⟨ν, rfl⟩]

/-- A term of the pool restricted to a label, the paper's Own|λ, is satisfied by that label. -/
theorem Fresh.holds {own : Lit Nd C₀ → Prop} {c : ℕ} {ω : C₀.Label} (h : Fresh (own ⊓ Lit.Holds ω) c L) :
    ∀ l ∈ L, l.Holds ω := fun l hl => (h.mem l hl).elim (fun ⟨_, e⟩ => e ▸ trivial) And.right

variable [Fintype X] [DecidableEq X] {Pr : Type} (σ : System Nd C X) (p : C.Part) (cell : Pr ↪ C.Cell)
  (om : Pr → Fin 2 → C₀.Label) (S : Pr → Finset X) (base : X → C₀.Label)

open Classical in
/-- The set system with prescribed labels at the cuts `S c`. Inside the part `cell c` of the partition p, the label is
`om c 1` on `S c` and `om c 0` outside it. All other coordinates have the label given by `base`. -/
noncomputable def cutAt : System Nd C₀ X :=
  relabel σ fun x => (((σ.label x).cell p).bind (Function.partialInv cell)).elim (base x)
    fun c => om c (if x ∈ S c then 1 else 0)

variable {σ p cell om S base}

/-- If the prescribed label for one side of a cut satisfies L, then the new set of L contains all coordinates of that
part and side that lie in the sets of the nodes of L. This is the step behind (Gen-cut). -/
theorem subset_cutAt_meet {c : Pr} {a : Fin 2} (h : ∀ l ∈ L, l.Holds (om c a)) :
    σ.real (.part true p (cell c)) ∩ (if a = 0 then (S c)ᶜ else S c) ∩ σ.meet (nodeLits C L) ⊆
      (cutAt σ p cell om S base).meet L := fun x hx => by
  simp only [mem_inter, System.mem_real_part, iff_true, System.mem_meet] at hx
  obtain ⟨⟨part, side⟩, nodes⟩ := hx
  have : (if x ∈ S c then 1 else 0) = a := by fin_cases a <;> simp_all
  refine mem_relabel_meet.2 fun l hl => ⟨?_, fun ν e => nodes _ (mem_nodeLits.2 ⟨ν, e ▸ hl, rfl⟩)⟩
  simpa [part, Function.partialInv_left cell.injective, this] using h l hl

/-- In a part that no cut uses, the set of a term contains what it would with the labels `base` alone. -/
theorem inter_subset_cutAt_meet {free : C.Cell} (h : ∀ c, cell c ≠ free) :
    σ.real (.part true p free) ∩ (relabel σ base).meet L ⊆ (cutAt σ p cell om S base).meet L := fun x hx => by
  simp only [mem_inter, System.mem_real_part, iff_true] at hx
  have : Function.partialInv cell free = none := dite_eq_right (by simpa using h)
  simpa [cutAt, mem_relabel_meet, hx.1, this] using hx.2

end Cut

end Pke.IndependentFactors
