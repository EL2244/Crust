import Mathlib
import Foundations.Extra

/-! # Signatures, labels and literals

Definition 18.1 and Lemma 18.2. The public windows are described by symbols, so that one can see that an intersection of
them is large without counting coordinates. Each coordinate has a label, and a literal (`Lit`) is a node of the tree or
a simple condition on labels. A term, that is, a set of literals, is consistent (`NoClash`) exactly if one label
satisfies all of it (`noClash_iff_exists_label`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- A signature (Definition 18.1): the finite sets of region codes (`Region`), regions (`Area`), chunks (`Chunk`),
bipartitions (`Plain`), partitions (`Part`) and parts (`Cell`). -/
structure Codes : Type 1 where
  /-- The region codes. Each divides the coordinates into regions, and gives one cut for each name. -/
  Region : Type
  /-- The regions of a region code. -/
  Area : Type
  /-- The chunks. Each divides each region into two sides, and a name picks one chunk for every region. -/
  Chunk : Type
  /-- The bipartitions. Each divides the coordinates into two sides. -/
  Plain : Type
  /-- The partitions. Each marks off several disjoint sets of coordinates. -/
  Part : Type
  /-- The parts of a partition. A coordinate may lie in none of them. -/
  Cell : Type
  [fintypeRegion : Fintype Region]
  [fintypeArea : Fintype Area]
  [fintypeChunk : Fintype Chunk]
  [fintypePlain : Fintype Plain]
  [fintypePart : Fintype Part]
  [fintypeCell : Fintype Cell]
  [nonemptyArea : Nonempty Area]

attribute [instance] Codes.fintypeRegion Codes.fintypeArea Codes.fintypeChunk Codes.fintypePlain Codes.fintypePart
  Codes.fintypeCell Codes.nonemptyArea

/-- A literal, where s is a sign: a node ν of the tree; the side s of the chunk a in the region j of the region code c;
the side s of the bipartition y; or the part i of the partition p, for `s = true`, and its complement, for `s =
false`. -/
inductive Lit (Nd : Type) (C : Codes) : Type
  | node (ν : Nd)
  | reg (s : Bool) (c : C.Region) (j : C.Area) (a : C.Chunk)
  | plain (s : Bool) (y : C.Plain)
  | part (s : Bool) (p : C.Part) (i : C.Cell)

/-- The label of a coordinate: its region in each region code, its side of each chunk in each region, its side of each
bipartition, and its part, if any, in each partition. -/
structure Codes.Label (C : Codes) : Type where
  /-- The region in each region code. -/
  area : C.Region → C.Area
  /-- The side of each chunk, in each region of each region code. -/
  half : C.Region → C.Area → C.Chunk → Bool
  /-- The side of each bipartition. -/
  plain : C.Plain → Bool
  /-- The part in each partition, if any. -/
  cell : C.Part → Option C.Cell

variable {Nd : Type} {C : Codes}

namespace Lit

noncomputable instance : DecidableEq (Lit Nd C) := Classical.decEq _

/-- The label ω satisfies the literal. Every label satisfies a node. -/
def Holds (ω : C.Label) : Lit Nd C → Prop
  | node _ => True
  | reg s c j a => ω.area c = j ∧ ω.half c j a = s
  | plain s y => ω.plain y = s
  | part s p i => (ω.cell p = some i ↔ s = true)

/-- Two literals conflict: they differ in the sign only, or name different regions of one region code, or select
different parts of one partition. -/
def Clash : Lit Nd C → Lit Nd C → Prop
  | reg s c j a, reg s' c' j' a' => c = c' ∧ (j ≠ j' ∨ a = a' ∧ s ≠ s')
  | plain s y, plain s' y' => y = y' ∧ s ≠ s'
  | part s p i, part s' p' i' => p = p' ∧ (i = i' ∧ s ≠ s' ∨ i ≠ i' ∧ s = true ∧ s' = true)
  | _, _ => False

theorem Clash.symm {l l' : Lit Nd C} (h : Clash l l') : Clash l' l := by
  cases l <;> cases l' <;> simp only [Clash] at h ⊢ <;> grind

theorem not_clash_self (l : Lit Nd C) : ¬Clash l l := by
  cases l <;> simp [Clash]

/-- No label satisfies two conflicting literals. -/
theorem not_clash_of_holds {l l' : Lit Nd C} {ω : C.Label} (h : l.Holds ω) (h' : l'.Holds ω) : ¬Clash l l' := by
  cases l <;> cases l' <;> simp only [Clash, Holds] at h h' ⊢ <;> grind

end Lit

/-- The term L is consistent: no two of its literals conflict. -/
def NoClash (L : Finset (Lit Nd C)) : Prop := ∀ l ∈ L, ∀ l' ∈ L, ¬l.Clash l'

variable {L L' : Finset (Lit Nd C)}

theorem NoClash.mono (h : NoClash L') (hL : L ⊆ L') : NoClash L := fun l hl l' hl' => h l (hL hl) l' (hL hl')

@[simp] theorem noClash_empty : NoClash (∅ : Finset (Lit Nd C)) := by simp [NoClash]

@[simp] theorem noClash_singleton (l : Lit Nd C) : NoClash {l} := by simpa [NoClash] using l.not_clash_self

/-- A union of two terms is consistent if each is and no literal of one conflicts with a literal of the other. -/
theorem noClash_union : NoClash (L ∪ L') ↔ NoClash L ∧ NoClash L' ∧ ∀ l ∈ L, ∀ l' ∈ L', ¬l.Clash l' := by
  refine ⟨fun h => ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right, fun l hl l' hl' =>
    h l (Finset.mem_union_left _ hl) l' (Finset.mem_union_right _ hl')⟩, fun ⟨h, h', e⟩ l hl l' hl' => ?_⟩
  rcases Finset.mem_union.1 hl with hl | hl <;> rcases Finset.mem_union.1 hl' with hl' | hl'
  exacts [h l hl l' hl', e l hl l' hl', fun c => e l' hl' l hl c.symm, h' l hl l' hl']

/-- Lemma 18.2: a term is consistent if and only if some label satisfies all its literals. -/
theorem noClash_iff_exists_label : NoClash L ↔ ∃ ω : C.Label, ∀ l ∈ L, l.Holds ω := by
  classical
  -- Read the label off the term: take the regions and the parts that it selects, and the sign + exactly where it has
  -- that sign.
  refine ⟨fun h => ⟨⟨fun c => if e : ∃ j s a, .reg s c j a ∈ L then e.choose else Classical.arbitrary _,
    fun c j a => decide (.reg true c j a ∈ L), fun y => decide (.plain true y ∈ L),
    fun p => if e : ∃ i, .part true p i ∈ L then some e.choose else none⟩, fun l hl => ?_⟩,
    fun ⟨ω, h⟩ l hl l' hl' => Lit.not_clash_of_holds (h l hl) (h l' hl')⟩
  -- A literal of the term that this label fails would conflict with the one that decided the label.
  cases l with
  | node ν => trivial
  | reg s c j a =>
    have e : ∃ j s a, Lit.reg s c j a ∈ L := ⟨j, s, a, hl⟩
    obtain ⟨s', a', h'⟩ := e.choose_spec
    have h1 := h _ h' _ hl
    have h2 := h _ hl (.reg true c j a)
    refine ⟨(dite_eq_left e).trans (by grind [Lit.Clash]), ?_⟩
    cases s <;> simp_all [Lit.Clash]
  | plain s y =>
    have h2 := h _ hl (.plain true y)
    cases s <;> simp_all [Lit.Holds, Lit.Clash]
  | part s p i =>
    by_cases e : ∃ i, Lit.part true p i ∈ L
    · have h1 := h _ e.choose_spec _ hl
      cases s <;> simp_all [Lit.Holds, Lit.Clash]
    · cases s
      · simp [Lit.Holds, e]
      · exact absurd ⟨i, hl⟩ e

end Pke.Keys
