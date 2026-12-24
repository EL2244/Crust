import Mathlib

/-! # Kept pairs and batches: what the algorithm needs of them -/

namespace CliqueCounting

/-- Some pairs of vertices are *kept*, and the others are divided into *batches* by their labels. Every batch is an induced
matching of the bipartite graph of the pairs that are not kept. -/
structure Batching (U L : Type) where
  Kept : U × U → Prop
  label : U × U → L
  /-- The cross term of two different pairs of one batch lands in a kept row. -/
  kept_cross {p q : U × U} : ¬Kept p → ¬Kept q → label p = label q → p ≠ q → Kept (p.1, q.2)

namespace Batching

variable {U V L : Type} (P : Batching U L)

/-- The pair `p` belongs to the batch with the label `ℓ`. -/
def In (ℓ : L) (p : U × U) : Prop := ¬P.Kept p ∧ P.label p = ℓ

/-- `p` and `q` are different pairs of one batch. -/
def Together (p q : U × U) : Prop := ¬P.Kept p ∧ ¬P.Kept q ∧ P.label p = P.label q ∧ p ≠ q

/-- The wording of Lemma 3.2(c). That a batch is a matching follows from its being induced. -/
theorem Together.induced_matching {P : Batching U L} {p q : U × U} (h : P.Together p q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ P.Kept (p.1, q.2) :=
  have kept := P.kept_cross h.1 h.2.1 h.2.2.1 h.2.2.2
  ⟨fun eq => h.2.1 (by rwa [eq] at kept), fun eq => h.1 (by rwa [← eq] at kept), kept⟩

/-- A batching restricts to any subset of the vertices. -/
def restrict (f : V ↪ U) : Batching V L where
  Kept p := P.Kept (f p.1, f p.2)
  label p := P.label (f p.1, f p.2)
  kept_cross hp hq same ne := P.kept_cross hp hq same ((f.prodMap f).injective.ne ne)

end Batching

end CliqueCounting
