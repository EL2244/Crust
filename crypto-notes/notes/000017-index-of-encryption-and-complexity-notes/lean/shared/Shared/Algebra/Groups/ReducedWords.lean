import Shared.Algebra.Groups.FreeGroup

/-!
# Reduced words, and the ping-pong lemma

A family generates freely when no nonempty reduced word in it has the value `1`. The ping-pong lemma is given in the form
with a base point, which allows any number of generators and regions that overlap.
-/

namespace FreeGroup

variable {α G : Type*} [Group G] {u v w : List (α × Bool)} {a b : α × Bool}

theorem IsReduced.tail (h : IsReduced (a :: w)) : IsReduced w := h.infix (List.suffix_cons a w).isInfix

section Reduce

variable [DecidableEq α]

/-- Puts a letter in front of a word, or cancels it against the first letter. -/
def consReduce (a : α × Bool) : List (α × Bool) → List (α × Bool)
  | [] => [a]
  | b :: w => if b = (a.1, !a.2) then w else a :: b :: w

theorem reduce_cons : reduce (a :: w) = consReduce a (reduce w) := by
  rw [reduce.cons]
  cases reduce w with
  | nil => rfl
  | cons b v => exact if_congr (by obtain ⟨x, _ | _⟩ := a <;> obtain ⟨y, _ | _⟩ := b <;> simp [eq_comm]) rfl rfl

theorem IsReduced.consReduce_eq (h : IsReduced (a :: w)) : consReduce a w = a :: w := by
  cases w with
  | nil => rfl
  | cons b w => exact ite_eq_right (by rintro rfl; simp at h)

theorem isReduced_reduce (w : List (α × Bool)) : IsReduced (reduce w) := isReduced_toWord (x := mk w)

theorem reduce_sublist (w : List (α × Bool)) : (reduce w).Sublist w := reduce.red.sublist

theorem mk_eq_mk_iff : mk u = mk v ↔ reduce u = reduce v := ⟨reduce.sound, reduce.exact⟩

end Reduce

/-- Different reduced words stand for different elements. -/
theorem IsReduced.eq_of_mk_eq (hu : IsReduced u) (hv : IsReduced v) (h : mk u = mk v) : u = v := by
  classical rwa [mk_eq_mk_iff, hu.reduce_eq, hv.reduce_eq] at h

theorem exists_isReduced (g : FreeGroup α) : ∃ w, IsReduced w ∧ mk w = g := by
  classical exact ⟨_, isReduced_toWord, mk_toWord⟩

/-- A family generates freely exactly when no nonempty reduced word in it has the value `1`. -/
theorem injective_lift_iff {f : α → G} : Function.Injective (lift f) ↔ ∀ w, IsReduced w → evalWord f w = 1 → w = [] := by
  rw [injective_iff_map_eq_one]
  refine ⟨fun h w hw e => hw.eq_of_mk_eq .nil (h (mk w) e), fun h g e => ?_⟩
  obtain ⟨w, hw, rfl⟩ := exists_isReduced g
  rw [h w hw e]; rfl

/-- **The ping-pong lemma.** Each letter `a` has a region `X a`, and the point `p` lies in none of them. If `a` sends `p`,
and every region but that of its inverse, into `X a`, then the family generates freely. -/
theorem injective_lift_of_pingPong {Ω : Type*} [MulAction G Ω] (f : α → G) (X : α × Bool → Set Ω) (p : Ω)
    (hp : ∀ a, p ∉ X a) (start : ∀ a, cond a.2 (f a.1) (f a.1)⁻¹ • p ∈ X a)
    (step : ∀ a b, (a.1 = b.1 → a.2 = b.2) → ∀ x ∈ X b, cond a.2 (f a.1) (f a.1)⁻¹ • x ∈ X a) :
    Function.Injective (lift f) := by
  have key (w : List (α × Bool)) (a : α × Bool) (h : IsReduced (a :: w)) : evalWord f (a :: w) • p ∈ X a := by
    induction w generalizing a with
    | nil => simpa using start a
    | cons b w ih =>
      rw [evalWord_cons, mul_smul]
      exact step a b (isReduced_cons_cons.1 h).1 _ (ih b h.tail)
  refine injective_lift_iff.2 fun w hw e => ?_
  cases w with
  | nil => rfl
  | cons a w => exact (hp a (by simpa only [e, one_smul] using key w a hw)).elim

end FreeGroup
