import Mathlib
import ThreeXors.ThinTables.Windows.SetSystems

/-! # Pools and pool terms

Definition 18.8 and parts of Lemma 18.9. A pool is a set of literals, given here as a predicate `own`. To see that an
intersection of windows is large, it is enough to know how many literals describe each window (`Fresh`) and that they
come from pools that cannot conflict (`Apart`).

The file ends with Lemma 18.4(c), on which merging rests: the sets of two different names have a 2-basic set in common,
whatever their signs (`exists_pair_subset_coded`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Finset Pke.Keys

variable {Nd : Type} {C : Codes} {own own' : Lit Nd C → Prop} {c c' : ℕ} {L L' : Finset (Lit Nd C)}

/-- L is a pool term (Definition 18.8): it is consistent and has at most c literals, each a node or a member of the pool
`own`. -/
structure Fresh (own : Lit Nd C → Prop) (c : ℕ) (L : Finset (Lit Nd C)) : Prop where
  noClash : NoClash L
  card_le : #L ≤ c
  mem : ∀ l ∈ L, (∃ ν, l = .node ν) ∨ own l

/-- The two pools are non-conflicting: no literal of one conflicts with a literal of the other. -/
def Apart (own own' : Lit Nd C → Prop) : Prop := ∀ l l', own l → own' l' → ¬l.Clash l'

/-- The source of a literal: the region code, bipartition or partition that it speaks of. A node has none. -/
def source : Lit Nd C → Option (C.Region ⊕ C.Plain ⊕ C.Part)
  | .node _ => none
  | .reg _ r _ _ => some (.inl r)
  | .plain _ y => some (.inr (.inl y))
  | .part _ p _ => some (.inr (.inr p))

/-- Conflicting literals have the same source (Lemma 18.2). -/
theorem source_eq_of_clash {l l' : Lit Nd C} (h : l.Clash l') : source l = source l' := by
  cases l <;> cases l' <;> simp_all [Lit.Clash, source]

@[simp] theorem not_node_clash (ν : Nd) (l : Lit Nd C) : ¬(Lit.node ν).Clash l := by cases l <;> exact id

@[simp] theorem not_clash_node (ν : Nd) (l : Lit Nd C) : ¬l.Clash (.node ν) := fun h => not_node_clash ν l h.symm

theorem Apart.symm (h : Apart own own') : Apart own' own := fun l l' hl hl' e => h l' l hl' hl e.symm

theorem Apart.mono {o o' : Lit Nd C → Prop} (h : Apart own own') (e : o ≤ own) (e' : o' ≤ own') : Apart o o' :=
  fun l l' hl hl' => h l l' (e l hl) (e' l' hl')

/-- Pools without a common source are non-conflicting (Lemma 18.9(b)). -/
theorem apart_of_source (h : ∀ l l', own l → own' l' → source l ≠ source l') : Apart own own' :=
  fun l l' hl hl' e => h l l' hl hl' (source_eq_of_clash e)

theorem noClash_insert {l : Lit Nd C} : NoClash (insert l L) ↔ NoClash L ∧ ∀ l' ∈ L, ¬l.Clash l' := by
  rw [insert_eq, noClash_union]
  simp

theorem noClash_pair {l l' : Lit Nd C} : NoClash {l, l'} ↔ ¬l.Clash l' := by simp [noClash_insert]

namespace Fresh

/-- The pool and the bound may be increased (Lemma 18.9(a)). -/
theorem mono (h : Fresh own c L) (e : own ≤ own') (hc : c ≤ c') : Fresh own' c' L :=
  ⟨h.noClash, h.card_le.trans hc, fun l hl => (h.mem l hl).imp_right (e l)⟩

/-- A subset of a pool term is a pool term. -/
theorem subset (h : Fresh own c L) (e : L' ⊆ L) : Fresh own c L' :=
  ⟨h.noClash.mono e, (card_le_card e).trans h.card_le, fun l hl => h.mem l (e hl)⟩

theorem empty : Fresh own c ∅ := ⟨noClash_empty, c.zero_le, by simp⟩

theorem singleton {l : Lit Nd C} (h : own l) : Fresh own 1 {l} := ⟨noClash_singleton l, le_rfl, by simp [h]⟩

/-- A single node is a term of every pool. -/
theorem node (ν : Nd) : Fresh own 1 {.node ν} := ⟨noClash_singleton _, le_rfl, by simp⟩

/-- Terms of non-conflicting pools do not conflict with each other. -/
theorem not_clash (h : Fresh own c L) (h' : Fresh own' c' L') (apart : Apart own own') :
    ∀ l ∈ L, ∀ l' ∈ L', ¬l.Clash l' := fun l hl l' hl' => by
  rcases h.mem l hl with ⟨ν, rfl⟩ | e
  · simp
  rcases h'.mem l' hl' with ⟨ν, rfl⟩ | e'
  exacts [by simp, apart l l' e e']

/-- Two terms of one pool that do not conflict with each other can be united, and their bounds add. -/
theorem union_of_not_clash (h : Fresh own c L) (h' : Fresh own c' L') (e : ∀ l ∈ L, ∀ l' ∈ L', ¬l.Clash l') :
    Fresh own (c + c') (L ∪ L') :=
  ⟨noClash_union.2 ⟨h.noClash, h'.noClash, e⟩, (card_union_le ..).trans (Nat.add_le_add h.card_le h'.card_le),
    fun l hl => (mem_union.1 hl).elim (h.mem l) (h'.mem l)⟩

/-- Lemma 18.9(c): the union of terms of two non-conflicting pools is a term of the union of the pools. -/
theorem union (h : Fresh own c L) (h' : Fresh own' c' L') (apart : Apart own own') :
    Fresh (own ⊔ own') (c + c') (L ∪ L') :=
  (h.mono le_sup_left le_rfl).union_of_not_clash (h'.mono le_sup_right le_rfl) (h.not_clash h' apart)

/-- A literal of the pool that conflicts with nothing in the term can be added to it. -/
theorem insert {l : Lit Nd C} (h : Fresh own c L) (hl : own l) (e : ∀ l' ∈ L, ¬l.Clash l') :
    Fresh own (c + 1) (insert l L) := by
  rw [insert_eq, add_comm]
  exact (singleton hl).union_of_not_clash h (by simpa using e)

/-- A node can be added to any pool term. -/
theorem insert_node (h : Fresh own c L) (ν : Nd) : Fresh own (c + 1) (Insert.insert (.node ν) L) := by
  rw [insert_eq, add_comm]
  exact (node ν).union_of_not_clash h (by simp)

end Fresh

variable {X : Type} [Fintype X] [DecidableEq X] {σ : System Nd C X}

/-- In every region, the set of a name includes the set of a single literal. -/
theorem meet_reg_subset_coded (s : Bool) (r : C.Region) (y : C.Area → C.Chunk) (j : C.Area) :
    σ.meet {.reg s r j (y j)} ⊆ σ.coded s r y := by
  simpa using System.real_reg_subset_coded s r y j

/-- Lemma 18.4(c): for any signs, the sets of two different names both contain the set of one consistent pair of
literals, taken in a region where the names differ. -/
theorem exists_pair_subset_coded (s s' : Bool) (r : C.Region) {y y' : C.Area → C.Chunk} (h : y ≠ y') :
    ∃ j, NoClash ({.reg s r j (y j), .reg s' r j (y' j)} : Finset (Lit Nd C)) ∧
      σ.meet {.reg s r j (y j), .reg s' r j (y' j)} ⊆ σ.coded s r y ∩ σ.coded s' r y' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  refine ⟨j, noClash_pair.2 (by simp [Lit.Clash, hj]), ?_⟩
  rw [System.meet_insert, System.meet_singleton]
  exact inter_subset_inter (System.real_reg_subset_coded ..) (System.real_reg_subset_coded ..)

end Pke.IndependentFactors
