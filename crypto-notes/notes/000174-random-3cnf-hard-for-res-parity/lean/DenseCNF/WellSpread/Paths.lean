import DenseCNF.WellSpread.Vertex
/-!
# Paths in the forest

Every clause owns the form of one of its child edges, and can be satisfied by it. It also has a second edge, `next`, to
which it can shift. If another clause owns that form, then the owner shifts in turn, and so on along a path, which ends
at a form that nobody owns: a sink. A clause on the way has weight `1 + a` and accounts for only one dimension, so it
sends weight `a` to its sink. Sinks cannot carry more weight than three times their rank modulo the owned forms. So for
the sinks of any `j` clauses, this rank is at least `a j / 3`. This is Lemma 10.3.
-/
noncomputable section
namespace DenseCNF.WellSpread
open Finset Relation
variable {G α ι κ : Type} [AddCommGroup G] [Module 𝔽₂ G] [Fintype α] [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- A weighted forest of clauses and parts, in the sense of `Rooted`, in which the parts are linearly independent of
each other. -/
structure Forest (clause : α → ι) (form : α → G) (part : α → κ) (a : ℝ) where
  y : α → ℝ
  children : Finset α
  weights : Weights (fun S => dim (spanOf form S)) clause a y
  rooted : Rooted clause part y children
  dim_eq_sum : ∀ S, dim (spanOf form S) = ∑ k, dim (spanOf form {e ∈ S | part e = k})

/-- The clauses own independent forms, and any set `D` of them can give these up in exchange for their sinks. -/
structure Exchanges [Fintype ι] (clause : α → ι) (form : α → G) (a : ℝ) where
  (own sink : ι → G)
  independent : IndependentOver ⊥ own univ
  sinks_spread : ∀ D : Finset ι, a * #D ≤ 3 * dimOver (spanOf sink D) (spanOf own univ)
  exchange : ∀ D : Finset ι, ∃ t : ι → α, (∀ i, clause (t i) = i) ∧
    spanOf own Dᶜ ⊔ spanOf sink D ≤ spanOf (form ∘ t) univ

namespace Forest
variable {clause : α → ι} {form : α → G} {part : α → κ} {a : ℝ} (Γ : Forest clause form part a)

theorem weight_le_card (S : Finset α) : ∑ e ∈ S, Γ.y e ≤ #S :=
  (Γ.weights.le_rank S).trans (Nat.cast_le.2 (dim_spanOf_le form S))

theorem form_ne_zero {e : α} (he : Γ.y e ≠ 0) : form e ≠ 0 := fun zero =>
  he <| (Γ.weights.nonneg e).antisymm' <| by simpa [spanOf, zero] using Γ.weights.le_rank {e}

theorem card_children_le {T : Finset α} (hT : T ⊆ Γ.children) (k : κ) : #{e ∈ T | part e = k} ≤ 1 :=
  card_le_one.2 fun e he e' he' => by
    rw [mem_filter] at he he'
    exact Γ.rooted.part_unique e (hT he.1) e' (hT he'.1) (he.2.trans he'.2.symm)

variable [DecidableEq α]

/-- The weight that may be sent to an edge: its own weight, plus 2 if it is a child edge. Each part has at most one
child edge, so this adds only a constant to the part's total. -/
def capacity (e : α) : ℝ := Γ.y e + if e ∈ Γ.children then 2 else 0

/-- Two edges of each clause: a child edge that it owns, and one with enough capacity for the rest of its weight. -/
structure Pointers where
  (own next : ι → α)
  clause_own : ∀ i, clause (own i) = i
  clause_next : ∀ i, clause (next i) = i
  distinct : ∀ i, own i ≠ next i
  own_child : ∀ i, own i ∈ Γ.children
  own_weight : ∀ i, Γ.y (own i) ≠ 0
  next_weight : ∀ i, Γ.y (next i) ≠ 0
  heavy : ∀ i, 1 + a ≤ Γ.y (own i) + Γ.capacity (next i)

/-- A clause has at least two child edges, or else just one child edge and its parent edge. -/
theorem exists_pointers (ha : 0 < a) (ha1 : a ≤ 1) : Nonempty Γ.Pointers := by
  suffices ∀ i, ∃ e f, (clause e = i ∧ Γ.y e ≠ 0) ∧ (clause f = i ∧ Γ.y f ≠ 0) ∧ e ≠ f ∧ e ∈ Γ.children ∧
      1 + a ≤ Γ.y e + Γ.capacity f by
    choose own next h₁ h₂ distinct child heavy using this
    exact ⟨own, next, (h₁ · |>.1), (h₂ · |>.1), distinct, child, (h₁ · |>.2), (h₂ · |>.2), heavy⟩
  intro i
  have total := Γ.weights.total i
  rw [← sum_filter_ne_zero, filter_filter] at total
  obtain ⟨e, he, f, hf, ne⟩ := one_lt_card.1 <| Nat.one_lt_cast.1 <|
    (lt_add_of_pos_right 1 ha).trans_le (total.ge.trans (Γ.weight_le_card _))
  simp only [mem_filter, mem_univ, true_and] at he hf
  wlog child : e ∈ Γ.children generalizing e f
  · exact this f e ne.symm hf he <| by_contra fun h => ne (Γ.rooted.clause_unique e child f h he.2 hf.2 (by grind))
  by_cases! second : ∃ g, (clause g = i ∧ Γ.y g ≠ 0) ∧ e ≠ g ∧ g ∈ Γ.children
  · obtain ⟨g, hg, ne, child'⟩ := second
    refine ⟨e, g, he, hg, ne, child, ?_⟩
    rw [capacity, ite_eq_left child']
    linarith [Γ.weights.nonneg e, Γ.weights.nonneg g]
  refine ⟨e, f, he, hf, ne, child, ?_⟩
  rw [capacity, ite_eq_right (second f hf ne), add_zero, ← sum_pair ne, ← total]
  refine sum_le_sum_of_subset_of_nonneg (fun g => ?_) fun g _ _ => Γ.weights.nonneg g
  have := Γ.rooted.clause_unique f (second f hf ne) g
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  grind

variable [Finite G]

/-- **Sinks have little capacity.** Contracting child edges `T` takes only one dimension from each part, and so only a
constant factor from the rank of a set `S` of edges that are parallel to none of them. -/
theorem capacity_le {T S : Finset α} (hT : T ⊆ Γ.children)
    (hS : ∀ e ∈ S, Γ.y e ≠ 0 ∧ ∀ t ∈ T, part e = part t → form e ≠ form t) :
    ∑ e ∈ S, Γ.capacity e ≤ 3 * dimOver (spanOf form S) (spanOf form T) := by
  rw [cast_dimOver, ← spanOf_union, Γ.dim_eq_sum (T ∪ S), Γ.dim_eq_sum T, Nat.cast_sum, Nat.cast_sum,
    ← sum_sub_distrib, mul_sum, ← sum_fiberwise S part]
  refine sum_le_sum fun k _ => ?_
  have one_owned := Γ.card_children_le hT k
  have one_child := Γ.card_children_le (inter_subset_right (s₁ := S)) k
  rw [← filter_inter] at one_child
  rw [filter_union]
  set Tk := {e ∈ T | part e = k}
  set Sk := {e ∈ S | part e = k}
  obtain empty | ⟨e, he⟩ := Sk.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨weight, not_parallel⟩ := hS e (mem_filter.1 he).1
  have outside : form e ∉ spanOf form Tk := by
    obtain empty | ⟨t, ht⟩ := Tk.eq_empty_or_nonempty
    · simpa [empty] using Γ.form_ne_zero weight
    rw [eq_singleton_iff_unique_mem.2 ⟨ht, fun _ h => card_le_one.1 one_owned _ h _ ht⟩, spanOf, coe_singleton,
      Set.image_singleton, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    obtain rfl | rfl := (by decide : ∀ c : 𝔽₂, c = 0 ∨ c = 1) c
    · exact Γ.form_ne_zero weight (by simpa using hc.symm)
    · exact not_parallel t (mem_filter.1 ht).1 ((mem_filter.1 he).2.trans (mem_filter.1 ht).2.symm)
        (by simpa using hc.symm)
  have grows : (dim (spanOf form Tk) + 1 : ℝ) ≤ dim (spanOf form (Tk ∪ Sk)) := mod_cast dim_lt_dim <|
    lt_of_le_not_ge (spanOf_mono subset_union_left) fun h => outside (h (mem_spanOf form (mem_union_right _ he)))
  have small : (dim (spanOf form Tk) : ℝ) ≤ 1 := mod_cast (dim_spanOf_le form Tk).trans one_owned
  have light : ∑ e ∈ Sk, Γ.y e ≤ dim (spanOf form (Tk ∪ Sk)) :=
    (Γ.weights.le_rank Sk).trans (Nat.cast_le.2 (dim_mono (spanOf_mono subset_union_right)))
  simp only [capacity, sum_add_distrib, sum_ite_mem, sum_const, nsmul_eq_mul]
  obtain no_child | ⟨c, hc⟩ := (Sk ∩ Γ.children).eq_empty_or_nonempty
  · rw [no_child, card_empty, Nat.cast_zero]
    linarith
  -- The only child edge of the part is in `S`, so none is contracted.
  have none_owned : Tk = ∅ := eq_empty_of_forall_notMem fun t ht => by
    simp only [Tk, Sk, mem_inter, mem_filter] at hc ht
    have same_part := hc.1.2.trans ht.2.symm
    exact (hS c hc.1.1).2 t ht.1 same_part (congrArg form (Γ.rooted.part_unique c hc.2 t (hT ht.1) same_part))
  have : (dim (spanOf form Tk) : ℝ) = 0 := by simp [none_owned]
  linarith [(Nat.cast_le_one (α := ℝ)).2 one_child]

namespace Pointers
variable {Γ} (P : Γ.Pointers)

/-- The clause `j` owns the form to which `i` would shift. -/
def Step (i j : ι) : Prop := part (P.next i) = part (P.own j) ∧ form (P.next i) = form (P.own j)

/-- Nobody owns the form to which `i` would shift. -/
def IsLast (i : ι) : Prop := ∀ j, ¬P.Step i j

omit [Finite G] in
theorem owned_subset (R : Finset ι) : R.image P.own ⊆ Γ.children := image_subset_iff.2 fun i _ => P.own_child i

variable [Fintype ι]

/-- The owned forms are nonzero and lie in different parts. -/
theorem independent : IndependentOver ⊥ (form ∘ P.own) univ := by
  rw [independentOver_iff, dimOver_bot, ← spanOf_image, Γ.dim_eq_sum,
    ← card_image_of_injective univ (Function.LeftInverse.injective P.clause_own),
    card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
  refine sum_le_sum fun k _ => ?_
  obtain empty | ⟨e, he⟩ := {e ∈ univ.image P.own | part e = k}.eq_empty_or_nonempty
  · simp [empty]
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 he).1
  refine (Γ.card_children_le (P.owned_subset _) k).trans (Nat.pos_of_ne_zero fun zero => ?_)
  exact Γ.form_ne_zero (P.own_weight i) ((dim_eq_zero.1 zero).le (mem_spanOf form he))

/-- **Each clause sends weight `a` to its sink.** The paths from `R` stay in `R` until they end in `X`. -/
theorem card_le {R X : Finset ι} (last : ∀ i ∈ X, P.IsLast i) (closed : ∀ i ∈ R \ X, ∃ j ∈ R, P.Step i j) :
    a * #R ≤ 3 * dimOver (spanOf (form ∘ P.next) X) (spanOf (form ∘ P.own) univ) := by
  have own_injective := Function.LeftInverse.injective P.clause_own
  have next_injective := Function.LeftInverse.injective P.clause_next
  have parent (i) (hi : i ∈ R \ X) : P.next i ∉ Γ.children := fun child => by
    obtain ⟨j, -, step⟩ := closed i hi
    have same := Γ.rooted.part_unique _ child _ (P.own_child j) step.1
    obtain rfl : i = j := by rw [← P.clause_next i, same, P.clause_own]
    exact P.distinct i same.symm
  -- The edges inside the paths span only the `#R` owned forms.
  have inside : ∑ i ∈ R, Γ.y (P.own i) + ∑ i ∈ R \ X, Γ.capacity (P.next i) ≤ #R := by
    have spanned : spanOf form (R.image P.own ∪ (R \ X).image P.next) ≤ spanOf (form ∘ P.own) R := by
      simp only [spanOf_union, spanOf_image, sup_le_iff, le_refl, true_and]
      exact spanOf_le.2 fun i hi => let ⟨j, hj, step⟩ := closed i hi; by
        simpa [step.2] using mem_spanOf (form ∘ P.own) hj
    refine le_trans ?_ ((Γ.weights.le_rank _).trans (Nat.cast_le.2 ((dim_mono spanned).trans (dim_spanOf_le _ R))))
    rw [sum_union (disjoint_right.2 (forall_mem_image.2 fun i hi h => parent i hi (P.owned_subset R h))),
      sum_image own_injective.injOn, sum_image next_injective.injOn]
    exact add_le_add le_rfl (sum_le_sum fun i hi => by simp [capacity, parent i hi])
  have sinks := Γ.capacity_le (P.owned_subset univ) (S := X.image P.next) <| forall_mem_image.2 fun i hi =>
    ⟨P.next_weight i, forall_mem_image.2 fun j _ h h' => last i hi j ⟨h, h'⟩⟩
  rw [sum_image next_injective.injOn, spanOf_image, spanOf_image] at sinks
  have split : ∑ i ∈ R, Γ.capacity (P.next i) ≤ ∑ i ∈ R \ X ∪ X, Γ.capacity (P.next i) :=
    sum_le_sum_of_subset_of_nonneg (by grind) fun i _ _ => add_nonneg (Γ.weights.nonneg _) (by split_ifs <;> simp)
  have total := sum_le_sum fun i (_ : i ∈ R) => P.heavy i
  rw [sum_union sdiff_disjoint] at split
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at total
  linarith

/-- Every path ends, since the weight has to go somewhere. -/
theorem exists_last (ha : 0 < a) (i : ι) : ∃ j, ReflTransGen P.Step i j ∧ P.IsLast j := by
  classical
  by_contra endless
  let R : Finset ι := {i | ¬∃ j, ReflTransGen P.Step i j ∧ P.IsLast j}
  have := P.card_le (R := R) (X := ∅) (by simp) fun i hi => by
    simp only [R, sdiff_empty, mem_filter, mem_univ, true_and] at hi ⊢
    obtain ⟨j, step⟩ := not_forall_not.1 fun h => hi ⟨i, .refl, h⟩
    exact ⟨j, fun ⟨k, path, last⟩ => hi ⟨k, path.head step, last⟩, step⟩
  rw [spanOf_empty, dimOver_of_le bot_le, Nat.cast_zero, mul_zero] at this
  exact this.not_gt (mul_pos ha (Nat.cast_pos.2 (card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, endless⟩⟩)))

end Pointers

include Γ in
/-- **Lemma 10.3.** Shifting along paths exchanges owned forms for sinks, and the sinks of many clauses have large
rank. -/
theorem exists_exchanges [Fintype ι] (ha : 0 < a) (ha1 : a ≤ 1) : Nonempty (Exchanges clause form a) := by
  classical
  obtain ⟨P⟩ := Γ.exists_pointers ha ha1
  choose last path isLast using P.exists_last ha
  refine ⟨form ∘ P.own, (form ∘ P.next) ∘ last, P.independent, fun D => ?_, fun D => ?_⟩
  · rw [← spanOf_image]
    refine le_trans ?_ (P.card_le (R := {j | ∃ i ∈ D, ReflTransGen P.Step j (last i)})
      (forall_mem_image.2 fun i _ => isLast i) fun j hj => ?_)
    · gcongr
      exact fun i hi => mem_filter.2 ⟨mem_univ i, i, hi, path i⟩
    simp only [mem_sdiff, mem_filter, mem_univ, true_and] at hj ⊢
    obtain ⟨⟨i, hi, path⟩, not_last⟩ := hj
    obtain rfl | ⟨k, step, rest⟩ := path.cases_head
    exacts [(not_last (mem_image_of_mem last hi)).elim, ⟨k, ⟨i, hi, rest⟩, step⟩]
  · -- The clauses on the paths from `D` shift. A form that one of them gives up is taken by the clause before it.
    let Shifts (j : ι) := ∃ i ∈ D, ReflTransGen P.Step i j
    let t (j : ι) := if Shifts j then P.next j else P.own j
    have taken (j : ι) := mem_spanOf (form ∘ t) (mem_univ j)
    have shifted {j : ι} (h : Shifts j) : form (P.next j) ∈ spanOf (form ∘ t) univ := by simpa [t, h] using taken j
    refine ⟨t, fun j => by simp [t, apply_ite clause, P.clause_own, P.clause_next],
      _root_.sup_le (spanOf_le.2 fun j hj => ?_) (spanOf_le.2 fun i hi => shifted ⟨i, hi, path i⟩)⟩
    by_cases h : Shifts j
    · obtain ⟨i, hi, path⟩ := h
      obtain rfl | ⟨k, before, step⟩ := path.cases_tail
      · exact (mem_compl.1 hj hi).elim
      · simpa [step.2] using shifted ⟨i, hi, before⟩
    · simpa [t, h] using taken j

end Forest
end DenseCNF.WellSpread
