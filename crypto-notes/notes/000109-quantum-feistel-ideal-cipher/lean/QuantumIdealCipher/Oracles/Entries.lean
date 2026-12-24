import QuantumIdealCipher.Definitions.TestCircuits

/-! # Oracles, their entries, and the entries that a compressed oracle keeps

All four ideal objects of the two constructions are families of functions or permutations on tuples of words. The words
come from any type `V`: bit strings in a quantum execution, and formal sums in a symbolic one.

On formal sums we can say outright what a compressed oracle remembers. It drops an entry whose answer is independent of
everything else, and so it holds the largest set of entries from which nothing can be dropped (`Oracle.held`). -/

noncomputable section
namespace QuantumIdealCipher

/-- The shape of an oracle. A function of the family is selected by a tag, which is control data, and by `keyWords`
words. It maps `width` words to `width` words. If `invertible` is set, it is a permutation and can also be queried
backwards. -/
structure Shape : Type 1 where
  Tag : Type
  [fintype : Fintype Tag] [decidableEq : DecidableEq Tag] [inhabited : Inhabited Tag]
  keyWords : ℕ
  width : ℕ
  invertible : Bool

attribute [instance] Shape.fintype Shape.decidableEq Shape.inhabited

namespace Shape
variable (σ : Shape)

/-- The words of a query: the key and the block. -/
abbrev Arg : Type := Fin σ.keyWords ⊕ Fin σ.width

/-- The words of an entry: the key, the input (`false`) and the output (`true`). -/
abbrev Part : Type := Fin σ.keyWords ⊕ Bool × Fin σ.width

/-- The words of an entry that a query supplies. Only a permutation takes notice of `back`. -/
def asked (back : Bool) : σ.Arg → σ.Part := Sum.map id fun l => (back && σ.invertible, l)

/-- The words of an entry that answer a query. -/
def answered (back : Bool) (l : Fin σ.width) : σ.Part := .inr (!(back && σ.invertible), l)

/-- The shape of an oracle with no words, for programs that make no queries. -/
@[reducible] def absent : Shape := { Tag := Unit, keyWords := 0, width := 0, invertible := false }

end Shape

/-- A query point. -/
@[ext] structure Point (σ : Shape) (V : Type) where
  back : Bool
  tag : σ.Tag
  word : σ.Arg → V

/-- An input with its output (Definition 9.3). -/
@[ext] structure Entry (σ : Shape) (V : Type) where
  tag : σ.Tag
  word : σ.Part → V

variable {σ : Shape} {V V' : Type}

/-- Applies `f` to every word of the point. -/
def Point.map (f : V → V') (z : Point σ V) : Point σ V' := ⟨z.back, z.tag, fun i => f (z.word i)⟩

/-- Applies `f` to every word of the entry. -/
def Entry.map (f : V → V') (e : Entry σ V) : Entry σ V' := ⟨e.tag, fun i => f (e.word i)⟩

/-- The query, forwards or backwards, that the entry answers. -/
def Entry.point (e : Entry σ V) (back : Bool) : Point σ V := ⟨back, e.tag, fun i => e.word (σ.asked back i)⟩

/-- Its answer to that query. -/
def Entry.answer (e : Entry σ V) (back : Bool) : Fin σ.width → V := fun l => e.word (σ.answered back l)

/-- The entry answers the query `z`. -/
def Entry.Matches (e : Entry σ V) (z : Point σ V) : Prop := e.point z.back = z

/-- The entry that matches `z` with the answer `a`. -/
def Point.entry (z : Point σ V) (a : Fin σ.width → V) : Entry σ V :=
  ⟨z.tag, Sum.elim (fun l => z.word (.inl l))
    fun p => if p.1 = (z.back && σ.invertible) then z.word (.inr p.2) else a p.2⟩

/-- A family of functions, or of permutations with their inverses. -/
@[ext] structure Oracle (σ : Shape) (V : Type) where
  answer : Point σ V → Fin σ.width → V
  /-- The entry that one query reveals is also right in the other direction. -/
  consistent : ∀ (z : Point σ V) back, answer ((z.entry (answer z)).point back) = (z.entry (answer z)).answer back

/-- The oracle of a program that makes no queries. -/
def Oracle.absent : Oracle .absent V := ⟨fun _ => Fin.elim0, fun _ _ => funext fun l => l.elim0⟩

/-- The entry that a query at `z` reveals. -/
def Oracle.entryAt (O : Oracle σ V) (z : Point σ V) : Entry σ V := z.entry (O.answer z)

/-- The graph of the oracle. -/
def Oracle.entries (O : Oracle σ V) : Set (Entry σ V) := Set.range O.entryAt

section Symbolic
variable [AddCommGroup V] [Module F2 V]

/-- The word `p` of the entry `e` is linearly independent of `K` and of all the other words in the entries of `A`. -/
def Free (K : Submodule F2 V) (A : Set (Entry σ V)) (e : Entry σ V) (p : σ.Part) : Prop :=
  ∃ f : V →ₗ[F2] F2, (∀ v ∈ K, f v = 0) ∧ f (e.word p) = 1 ∧ ∀ e' ∈ A, ∀ p', (e', p') ≠ (e, p) → f (e'.word p') = 0

/-- Nobody knows the answer of `e`, so a compressed oracle would drop it. -/
def Useless (K : Submodule F2 V) (A : Set (Entry σ V)) (e : Entry σ V) : Prop :=
  ∃ back, ∀ l, Free K A e (σ.answered back l)

/-- No entry of `A` can be dropped. -/
def Reduced (K : Submodule F2 V) (A : Set (Entry σ V)) : Prop := ∀ e ∈ A, ¬ Useless K A e

/-- The entries that a compressed oracle for `O` holds while the words known outside it span `K`: those that belong to a
finite set with no useless entry. -/
def Oracle.held (O : Oracle σ V) (K : Submodule F2 V) : Set (Entry σ V) :=
  {e | ∃ A ⊆ O.entries, A.Finite ∧ Reduced K A ∧ e ∈ A}

/-- The span of the words in some entries. -/
def spanOf (A : Set (Entry σ V)) : Submodule F2 V := Submodule.span F2 {v | ∃ e ∈ A, ∃ p, e.word p = v}

end Symbolic

/-! ## Points and entries -/

theorem Shape.asked_or_answered (back : Bool) (p : σ.Part) :
    (∃ i, p = σ.asked back i) ∨ ∃ l, p = σ.answered back l := by
  rcases p with l | ⟨b, l⟩
  · exact .inl ⟨.inl l, rfl⟩
  obtain rfl | rfl := Bool.eq_or_eq_not b (back && σ.invertible)
  · exact .inl ⟨.inr l, rfl⟩
  · exact .inr ⟨l, rfl⟩

theorem Shape.asked_ne_answered (back : Bool) (i : σ.Arg) (l : Fin σ.width) : σ.asked back i ≠ σ.answered back l := by
  rcases i with i | i
  · exact Sum.inl_ne_inr
  · exact fun h => Bool.self_ne_not _ (congrArg Prod.fst (Sum.inr_injective h))

@[simp] theorem Point.entry_tag (z : Point σ V) (a : Fin σ.width → V) : (z.entry a).tag = z.tag := rfl

@[simp] theorem Point.entry_asked (z : Point σ V) (a : Fin σ.width → V) (i : σ.Arg) :
    (z.entry a).word (σ.asked z.back i) = z.word i := by
  rcases i with i | i
  · rfl
  · exact ite_eq_left rfl

@[simp] theorem Point.entry_answered (z : Point σ V) (a : Fin σ.width → V) (l : Fin σ.width) :
    (z.entry a).word (σ.answered z.back l) = a l := ite_eq_right (Bool.not_ne_self _)

@[simp] theorem Point.entry_point (z : Point σ V) (a : Fin σ.width → V) : (z.entry a).point z.back = z :=
  Point.ext rfl rfl (funext (z.entry_asked a))

@[simp] theorem Point.entry_answer (z : Point σ V) (a : Fin σ.width → V) : (z.entry a).answer z.back = a :=
  funext (z.entry_answered a)

@[simp] theorem Entry.point_back (e : Entry σ V) (back : Bool) : (e.point back).back = back := rfl

@[simp] theorem Entry.point_entry (e : Entry σ V) (back : Bool) : (e.point back).entry (e.answer back) = e := by
  refine Entry.ext rfl (funext fun p => ?_)
  rcases σ.asked_or_answered back p with ⟨i, rfl⟩ | ⟨l, rfl⟩
  · exact (e.point back).entry_asked _ i
  · exact (e.point back).entry_answered _ l

@[simp] theorem Entry.map_point (f : V → V') (e : Entry σ V) (back : Bool) :
    (e.point back).map f = (e.map f).point back := rfl

theorem Point.map_entry (f : V → V') (z : Point σ V) (a : Fin σ.width → V) :
    (z.entry a).map f = (z.map f).entry fun l => f (a l) := by
  refine Entry.ext rfl (funext fun p => ?_)
  rcases p with l | p
  · rfl
  · exact apply_ite f _ _ _

namespace Oracle
variable {O : Oracle σ V} {e : Entry σ V} {z : Point σ V}

theorem entryAt_mem (O : Oracle σ V) (z : Point σ V) : O.entryAt z ∈ O.entries := ⟨z, rfl⟩

theorem entryAt_matches (O : Oracle σ V) (z : Point σ V) : (O.entryAt z).Matches z := z.entry_point _

theorem answer_point (he : e ∈ O.entries) (back : Bool) : O.answer (e.point back) = e.answer back := by
  obtain ⟨z, rfl⟩ := he
  exact O.consistent z back

theorem entryAt_point (he : e ∈ O.entries) (back : Bool) : O.entryAt (e.point back) = e := by
  rw [entryAt, answer_point he, Entry.point_entry]

/-- Exactly one entry of an oracle matches a given point. -/
theorem eq_entryAt (he : e ∈ O.entries) (h : e.Matches z) : e = O.entryAt z := by
  rw [← h, entryAt_point he]

end Oracle
end QuantumIdealCipher
