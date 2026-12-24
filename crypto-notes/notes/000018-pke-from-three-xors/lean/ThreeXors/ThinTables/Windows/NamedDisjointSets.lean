import ThreeXors.ThinTables.Windows.StocksOfLiterals

/-! # Targets and codes

Definition 21.8 and the core of Lemma 21.16(b). A target is the family of sets from which a copy of a product gets its
new windows. It has a pair of disjoint primary sets for each primary name and, outside these, three disjoint sets with a
subset for each auxiliary name. Four parts of a partition, each with a region code, give a target (`Code.target`), and
within one part the sets of two different names have a large intersection. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

/-- A target (Definition 21.8) with primary names `Ta` and auxiliary names `Nm`. The primary sets of the name `ta` are
`plus ta` and `minus ta`. These two and the three sets `E a` are pairwise disjoint, and each auxiliary name n selects a
subset `g a n` of `E a`. The set `E 0` separates products that are merged later, and `E 1`, `E 2` separate the products
of the pads on the left and on the right. -/
structure Target (X Ta Nm : Type) : Type where
  /-- One of the two primary sets of a primary name. -/
  plus : Ta → Finset X
  /-- The other primary set. -/
  minus : Ta → Finset X
  /-- The three sets outside the primary ones. -/
  E : Fin 3 → Finset X
  /-- The subset of `E a` that an auxiliary name selects. -/
  g : Fin 3 → Nm → Finset X
  g_subset : ∀ a n, g a n ⊆ E a
  disjoint_E : Pairwise fun a a' => Disjoint (E a) (E a')
  disjoint_plus_E : ∀ ta a, Disjoint (plus ta) (E a)
  disjoint_minus_E : ∀ ta a, Disjoint (minus ta) (E a)
  disjoint_plus_minus : ∀ ta, Disjoint (plus ta) (minus ta)

/-- A code (Definition 21.8): a partition, four of its parts, and a region code for each of them. The primary part has
the index `none`. Here the four region codes are different, which the paper does not require. -/
structure Code (C : Codes) : Type where
  /-- The partition. -/
  part : C.Part
  /-- Its four parts: the primary part, and one for each set `E a` of the target. -/
  cell : Option (Fin 3) ↪ C.Cell
  /-- The region code that cuts each of these parts. -/
  region : Option (Fin 3) ↪ C.Region

namespace Code

variable {Nd : Type} {C : Codes} {X : Type} [Fintype X] [DecidableEq X] (κ : Code C) (σ : System Nd C X)

/-- The literal that selects the part o of the code. -/
def cellLit (o : Option (Fin 3)) : Lit Nd C := .part true κ.part (κ.cell o)

/-- The literal for the side s of the chunk a in the region j, in the region code of the part o. -/
def halfLit (s : Bool) (o : Option (Fin 3)) (j : C.Area) (a : C.Chunk) : Lit Nd C := .reg s (κ.region o) j a

/-- The pool of the code: the literals whose source is its partition or one of its four region codes. -/
def Own (l : Lit Nd C) : Prop := source l = some (.inr (.inr κ.part)) ∨ ∃ o, source l = some (.inl (κ.region o))

/-- The set of sign s of the name y, inside the part o of the code. -/
noncomputable def named (s : Bool) (o : Option (Fin 3)) (y : C.Area → C.Chunk) : Finset X :=
  σ.real (κ.cellLit o) ∩ σ.coded s (κ.region o) y

/-- The four parts of a code are pairwise disjoint. -/
theorem disjoint_cells {o o' : Option (Fin 3)} (h : o ≠ o') : Disjoint (σ.real (κ.cellLit o)) (σ.real (κ.cellLit o')) :=
  System.disjoint_real_of_clash ⟨rfl, .inr ⟨κ.cell.injective.ne h, rfl, rfl⟩⟩

theorem named_subset (s o y) : κ.named σ s o y ⊆ σ.real (κ.cellLit o) := inter_subset_left

/-- The two signs of a name divide the part between them. -/
theorem sdiff_named (s o y) : σ.real (κ.cellLit o) \ κ.named σ s o y = κ.named σ (!s) o y := by
  rw [named, named, sdiff_inter_self_left, ← System.compl_coded, sdiff_eq_inter_compl]

/-- The target of a code. Its primary sets are the two sides of a name in the primary part, and the sets `E a` are the
other three parts. -/
noncomputable def target : Target X (C.Area → C.Chunk) (C.Area → C.Chunk) where
  plus := κ.named σ true none
  minus := κ.named σ false none
  E a := σ.real (κ.cellLit (some a))
  g a := κ.named σ true (some a)
  g_subset _ _ := κ.named_subset ..
  disjoint_E _ _ h := κ.disjoint_cells σ (by simpa using h)
  disjoint_plus_E _ _ := (κ.disjoint_cells σ (by simp)).mono_left (κ.named_subset ..)
  disjoint_minus_E _ _ := (κ.disjoint_cells σ (by simp)).mono_left (κ.named_subset ..)
  disjoint_plus_minus y := by
    rw [← Bool.not_true, ← sdiff_named]
    exact disjoint_sdiff

theorem own_cellLit (o) : κ.Own (κ.cellLit o : Lit Nd C) := .inl rfl

theorem own_halfLit (s o j a) : κ.Own (κ.halfLit s o j a : Lit Nd C) := .inr ⟨o, rfl⟩

/-- Codes with different partitions and no common region code have non-conflicting pools. -/
theorem apart_of_ne {κ κ' : Code C} (part : κ.part ≠ κ'.part) (region : ∀ o o', κ.region o ≠ κ'.region o') :
    Apart (κ.Own (Nd := Nd)) κ'.Own :=
  apart_of_source fun _ _ hl hl' e => by
    rcases hl with h | ⟨o, h⟩ <;> rcases hl' with h' | ⟨o', h'⟩ <;> simp_all

/-- Each part is large: it contains the set of a pool term with one literal. -/
theorem exists_subset_cell (o) : ∃ L, Fresh κ.Own 1 L ∧ σ.meet L ⊆ σ.real (κ.cellLit o) :=
  ⟨_, .singleton (κ.own_cellLit o), by simp⟩

/-- Within one part, the intersection of the sets of two different names is large: it contains the set of a pool term
with three literals. -/
theorem exists_subset_named_inter (s s' o) {y y' : C.Area → C.Chunk} (h : y ≠ y') :
    ∃ L, Fresh κ.Own 3 L ∧ σ.meet L ⊆ κ.named σ s o y ∩ κ.named σ s' o y' := by
  obtain ⟨j, clash, sub⟩ := exists_pair_subset_coded (σ := σ) s s' (κ.region o) h
  refine ⟨_, ((Fresh.singleton (κ.own_halfLit s' o j (y' j))).insert (κ.own_halfLit s o j (y j))
    (by simpa [halfLit] using noClash_pair.1 clash)).insert (κ.own_cellLit o)
    (by simp [cellLit, halfLit, Lit.Clash]), ?_⟩
  rw [System.meet_insert, named, named, ← inter_inter_distrib_left]
  exact inter_subset_inter_left sub

end Code

end Pke.IndependentFactors
