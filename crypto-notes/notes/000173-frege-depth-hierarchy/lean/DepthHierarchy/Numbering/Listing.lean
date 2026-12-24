import DepthHierarchy.Formulas.Ordering
/-!
# Listing the variables and clauses of a 3-CNF

A program spells each name as a word, that is, a list of numbers, and then replaces every word by its position in the list.
-/
namespace DepthHierarchy
open ProofSystems List
variable {α : Type}

abbrev Word := List ℕ

/-- The names of the variables, and the clauses together with their names. -/
abbrev Listing (α : Type) := List α × List (α × Clause α)

namespace Listing

/-- The entry of the clause `c` in a listing. -/
def entry {τ : ThreeCNF} (name : τ.Var → α) (label : τ.Clause → α) (c : τ.Clause) : α × Clause α :=
  (label c, (τ.clause c).map fun l => (name l.1, l.2))

/-- `L` lists the variables and the clauses of `τ`, under distinct names. -/
structure Lists (L : Listing α) (τ : ThreeCNF) (name : τ.Var → α) (label : τ.Clause → α) : Prop where
  name_injective : Function.Injective name
  label_injective : Function.Injective label
  vars : ∀ x, x ∈ L.1 ↔ ∃ v, name v = x
  clauses : ∀ x, x ∈ L.2 ↔ ∃ c, entry name label c = x

def toCNF (L : Listing α) : CNF α := L.2.map Prod.snd

/-- One more than the number of variables and clauses. -/
def weight (L : Listing α) : ℕ := L.1.length + L.2.length + 1

section
variable {L : Listing α} {τ : ThreeCNF} {name label} (h : L.Lists τ name label)
include h

theorem Lists.renamed : τ.Renamed name L.toCNF :=
  ⟨h.name_injective, fun C => by simp only [toCNF, mem_map, h.clauses, exists_exists_eq_and, entry]⟩

theorem Lists.length_clause {x} (hx : x ∈ L.2) : x.2.length = 3 := by
  obtain ⟨c, rfl⟩ := (h.clauses x).1 hx
  rfl

theorem Lists.size : L.toCNF.size = L.2.length * 3 := by
  rw [CNF.size, toCNF, map_map, map_congr_left (f := length ∘ Prod.snd) (g := fun _ => 3) fun _ => h.length_clause]
  simp

theorem Lists.exists_var (P : α → Prop) : (∃ x, x ∈ L.1 ∧ P x) ↔ ∃ v, P (name v) := by
  simp only [h.vars, exists_exists_eq_and]

theorem Lists.exists_clause (P : α × Clause α → Prop) : (∃ x, x ∈ L.2 ∧ P x) ↔ ∃ c, P (entry name label c) := by
  simp only [h.clauses, exists_exists_eq_and]

end

/-- Replace each word by its position. -/
def renumber (L : Listing Word) : Listing ℕ :=
  (L.1.map fun v => L.1.idxOf v, L.2.map fun c => ((L.2.map Prod.fst).idxOf c.1, c.2.map fun l => (L.1.idxOf l.1, l.2)))

private theorem injective_idxOf {ι : Type} {f : ι → Word} {l : List Word} (hf : Function.Injective f) (mem : ∀ i, f i ∈ l) :
    Function.Injective fun i => l.idxOf (f i) := fun i _ e => hf ((idxOf_inj (mem i)).1 e)

/-- `L` lists `τ`, and the numbers that it uses as names are no larger than necessary. -/
structure Numbers (L : Listing ℕ) (τ : ThreeCNF) : Prop where
  lists : ∃ name label, L.Lists τ name label
  small_vars : ∀ v ∈ L.1, v ≤ L.weight
  small_clauses : ∀ c ∈ L.2, c.1 ≤ L.weight ∧ ∀ l ∈ c.2, l.1 ≤ L.weight

@[simp] theorem weight_renumber (L : Listing Word) : L.renumber.weight = L.weight := by simp [renumber, weight]

@[simp] theorem length_renumber (L : Listing Word) : L.renumber.2.length = L.2.length := by simp [renumber]

theorem Lists.renumber {L : Listing Word} {τ : ThreeCNF} {name label} (h : L.Lists τ name label) : L.renumber.Numbers τ := by
  have var : ∀ v, L.1.idxOf v ≤ L.renumber.weight := fun v => idxOf_le_length.trans (by rw [weight_renumber, weight]; omega)
  refine ⟨⟨_, _, injective_idxOf h.name_injective fun v => (h.vars _).2 ⟨v, rfl⟩,
    injective_idxOf h.label_injective fun c => mem_map_of_mem (f := Prod.fst) ((h.clauses _).2 ⟨c, rfl⟩), fun x => ?_, fun x => ?_⟩,
    forall_mem_map.2 fun v _ => var v, forall_mem_map.2 fun c _ => ⟨?_, forall_mem_map.2 fun l _ => var l.1⟩⟩
  · simp only [Listing.renumber, mem_map, h.exists_var]
  · simp only [Listing.renumber, mem_map, h.exists_clause]
    rfl
  · exact idxOf_le_length.trans (by rw [weight_renumber, weight, length_map]; omega)

/-! ## Loops -/

theorem exists_range (n : ℕ) (P : ℕ → Prop) : (∃ x, x ∈ range n ∧ P x) ↔ ∃ i : Fin n, P i :=
  ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, mem_range.1 hx⟩, h⟩, fun ⟨i, h⟩ => ⟨i, mem_range.2 i.2, h⟩⟩

/-- The position of a piece in the split clause. -/
def position {m : ℕ} : Piece m → ℕ
  | .first => m
  | .step j => j
  | .last => m + 1

theorem position_inj {m : ℕ} {p p' : Piece m} : position p = position p' ↔ p = p' := by
  cases p <;> cases p' <;> simp [position] <;> omega

def pieces (m : ℕ) : List ℕ := range (m + 2)

theorem exists_piece (m : ℕ) (P : ℕ → Prop) : (∃ x, x ∈ pieces m ∧ P x) ↔ ∃ p : Piece m, P (position p) := by
  refine ⟨fun ⟨x, hx, h⟩ => ?_, fun ⟨p, h⟩ => ⟨_, mem_range.2 (by cases p <;> simp only [position] <;> omega), h⟩⟩
  obtain lt | rfl | rfl : x < m ∨ x = m ∨ x = m + 1 := by have := mem_range.1 hx; omega
  exacts [⟨.step ⟨x, lt⟩, h⟩, ⟨.first, h⟩, ⟨.last, h⟩]

/-- The piece at position `p` of the split clause `v 0 ∨ … ∨ v (m-1)`. -/
def pieceAt (m : ℕ) (e v : ℕ → Word) (p : ℕ) : Clause Word :=
  if p < m then [(e p, true), (v p, true), (e (p + 1), false)]
  else if p = m then [(e 0, false), (e 0, false), (e 0, false)]
  else [(e m, true), (e m, true), (e m, true)]

/-! ## The ordering principle -/

def ordering (m : ℕ) : Listing Word :=
  (((range m).flatMap fun a => (range m).map fun b => [0, a, b]) ++
    ((range m).flatMap fun b => (range (m + 1)).map fun j => [1, b, j]),
   ((range m).map fun a => ([0, a], [([0, a, a], false), ([0, a, a], false), ([0, a, a], false)])) ++
    ((range m).flatMap fun a => (range m).flatMap fun b => (range m).map fun c =>
      ([1, a, b, c], [([0, a, b], false), ([0, b, c], false), ([0, a, c], true)])) ++
    ((range m).flatMap fun b => (pieces m).map fun p => ([2, b, p], pieceAt m (fun j => [1, b, j]) (fun a => [0, a, b]) p)))

def orderingName {m : ℕ} : OP.Var m → Word
  | .precedes a b => [0, a, b]
  | .aux b j => [1, b, j]

def orderingLabel {m : ℕ} : OP.Clause m → Word
  | .irreflexive a => [0, a]
  | .transitive a b c => [1, a, b, c]
  | .notMinimal b p => [2, b, position p]

theorem ordering_lists (m : ℕ) : (ordering m).Lists (OP m) orderingName orderingLabel where
  name_injective := by rintro ⟨⟩ ⟨⟩ <;> simp [orderingName, Fin.val_inj]
  label_injective := by rintro ⟨⟩ ⟨⟩ <;> simp [orderingLabel, Fin.val_inj, position_inj]
  vars x := by
    simp only [ordering, mem_append, mem_flatMap, mem_map, exists_range]
    constructor
    · rintro (⟨a, b, h⟩ | ⟨b, j, h⟩)
      exacts [⟨.precedes a b, h⟩, ⟨.aux b j, h⟩]
    · rintro ⟨⟨a, b⟩ | ⟨b, j⟩, h⟩
      exacts [.inl ⟨a, b, h⟩, .inr ⟨b, j, h⟩]
  clauses x := by
    have piece (b : Fin m) (p : Piece m) : ([2, b.val, position p], pieceAt m (fun j => [1, b, j]) (fun a => [0, a, b]) (position p)) =
        entry (τ := OP m) orderingName orderingLabel (.notMinimal b p) := by
      cases p <;> simp [entry, pieceAt, position, ThreeCNF.clause, OP.lit, split, orderingName, orderingLabel]
    simp only [ordering, mem_append, mem_flatMap, mem_map, exists_range, exists_piece, piece]
    constructor
    · rintro ((⟨a, h⟩ | ⟨a, b, c, h⟩) | ⟨b, p, h⟩)
      exacts [⟨.irreflexive a, h⟩, ⟨.transitive a b c, h⟩, ⟨.notMinimal b p, h⟩]
    · rintro ⟨a | ⟨a, b, c⟩ | ⟨b, p⟩, h⟩
      exacts [.inl (.inl ⟨a, h⟩), .inl (.inr ⟨a, b, c, h⟩), .inr ⟨b, p, h⟩]

theorem weight_ordering {m : ℕ} (hm : 9 ≤ m) : (ordering m).weight ≤ m ^ 4 := by
  have count : (ordering m).weight = m ^ 3 + 3 * m ^ 2 + 4 * m + 1 := by
    simp [ordering, weight, length_flatMap, pieces]
    ring
  have h₁ := Nat.mul_le_mul_right m hm
  have h₂ := Nat.mul_le_mul_right m h₁
  have h₃ := Nat.mul_le_mul_right m h₂
  linarith

theorem le_length_ordering (m : ℕ) : m ≤ (ordering m).2.length := by simp [ordering]

end Listing
end DepthHierarchy
