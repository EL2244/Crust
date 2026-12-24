import ThreeXors.IndependentFactors.Shifts.RepeatedOpening.PostingOneFactor

/-! # Posting both factors

Lemma 23.13. Post a under P and b under Q. Where both aggregates vanish, ab equals PQ plus a remainder from the other
posts (`Rekey.identity`). After the normal form, this completes the version of the tool Copy for polynomials. -/

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys MvPolynomial Classical

namespace Rekey
open Post
variable {X N Cl O Lt : Type} [Fintype O] (cls : O → Lt)

/-- The remainder of posting both factors: the foreign part of the first aggregate times `b`, and `P` times the foreign
part of the second. -/
noncomputable def rest (a b P Q : O → Poly X N) (o : O) : Poly X N :=
  foreign cls (a + P) o * b o + P o * foreign cls (b + Q) o

variable {cls} {a b P Q : O → Poly X N} {φ : Poly X N →+* F2} {o : O}

/-- **Lemma 23.13.** Replace `a` by `P` and then `b` by `Q`, each by Lemma 23.12. -/
theorem identity (ha : φ (letter cls (a + P) (cls o)) = 0) (hb : φ (letter cls (b + Q) (cls o)) = 0) :
    φ (a o * b o) = φ (P o * Q o + rest cls a b P Q o) := by
  have left := Post.identity ha (fun _ => rfl) (b o)
  have right := Post.identity hb (fun _ => rfl) (P o)
  simp only [rest, map_add, map_mul] at left right ⊢
  rw [left, mul_comm (φ (P o)), right]
  ring

/-- The remainder reads only what the four families read. -/
theorem rest_mem_supported {A : Set N} (ha : ∀ o, a o ∈ supported (Table X) A) (hb : ∀ o, b o ∈ supported (Table X) A)
    (hP : ∀ o, P o ∈ supported (Table X) A) (hQ : ∀ o, Q o ∈ supported (Table X) A) (o : O) :
    rest cls a b P Q o ∈ supported (Table X) A :=
  add_mem (mul_mem (foreign_mem_supported (fun o => add_mem (ha o) (hP o)) o) (hb o))
    (mul_mem (hP o) (foreign_mem_supported (fun o => add_mem (hb o) (hQ o)) o))

variable [DecidableEq X] {S : Symbols X N Cl} {pa pb pP pQ : O → Triples X Cl}

variable (cls pa pb pP pQ) in
/-- The triples of the remainder. Each comes from a left and a right polynomial of different origins in the bucket, one
of which is `o`. -/
inductive Rest (o : O) : Triples X Cl
  /-- A post of another origin in the first aggregate, times `b`. -/
  | left {o' F G t F' G' t'} (ne : o' ≠ o) (eq : cls o' = cls o) (h : pa o' F G t ∨ pP o' F G t) (h' : pb o F' G' t') :
    Rest o (F ∩ F') ((F ∪ G) ∩ (F' ∪ G')) (t + t')
  /-- `P` times a post of another origin in the second aggregate. -/
  | right {o' F G t F' G' t'} (ne : o' ≠ o) (eq : cls o' = cls o) (h : pP o F G t)
    (h' : pb o' F' G' t' ∨ pQ o' F' G' t') : Rest o (F ∩ F') ((F ∪ G) ∩ (F' ∪ G')) (t + t')

/-- The remainder is a sum on the triples `Rest`. -/
theorem rest_mem (ha : ∀ o, a o ∈ S.span (pa o)) (hb : ∀ o, b o ∈ S.span (pb o)) (hP : ∀ o, P o ∈ S.span (pP o))
    (hQ : ∀ o, Q o ∈ S.span (pQ o)) (o : O) : rest cls a b P Q o ∈ S.span (Rest cls pa pb pP pQ o) := by
  simp only [rest, foreign, Finset.sum_mul, Finset.mul_sum, Pi.add_apply, add_mul, mul_add]
  refine add_mem (sum_mem fun o' ho' => ?_) (sum_mem fun o' ho' => ?_) <;>
    obtain ⟨-, ne, eq⟩ := Finset.mem_filter.1 ho'
  · exact add_mem (Symbols.mul_mem_span (ha o') (hb o) fun _ _ _ _ _ _ h => .left ne eq (.inl h))
      (Symbols.mul_mem_span (hP o') (hb o) fun _ _ _ _ _ _ h => .left ne eq (.inr h))
  · exact add_mem (Symbols.mul_mem_span (hP o) (hb o') fun _ _ _ _ _ _ h h' => .right ne eq h (.inl h'))
      (Symbols.mul_mem_span (hP o) (hQ o') fun _ _ _ _ _ _ h h' => .right ne eq h (.inr h'))

end Rekey

end Pke.IndependentFactors
