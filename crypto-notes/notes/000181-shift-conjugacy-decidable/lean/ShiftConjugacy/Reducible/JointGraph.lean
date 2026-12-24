import ShiftConjugacy.Reducible.Partners
import ShiftConjugacy.Reducible.TwoBlocks
/-!
# The joint graph

The joint graph `fromBlocks A R S B` of a shift equivalence has the vertices of A on the left and those of B on the
right. Its components are the pairs of corresponding components, and single vertices. To prove the hard half of
Theorem 13.2 we join them one at a time, from the bottom up, by `realizable_of_two_blocks`.
-/
namespace ShiftConjugacy.Components
open Matrix Finset Sum
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} {R : Matrix ι κ ℤ} {S : Matrix κ ι ℤ} {l : ℕ} {i i' v : ι} {j j' w : κ}

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Reaches.map (h : Reaches A i i') (f : ι → κ) (hf : ∀ x y, A x y ≠ 0 → B (f x) (f y) ≠ 0) :
    Reaches B (f i) (f i') := Relation.ReflTransGen.lift f hf i i' h

omit [DecidableEq ι] in
/-- A non-empty set of vertices has a component that is not entered from the rest of the set. -/
theorem exists_top_component (A : Matrix ι ι ℤ) {U : Finset ι} (hU : U.Nonempty) :
    ∃ u ∈ U, ∀ x ∈ U, Reaches A x u → x ∈ component A u := by
  obtain ⟨u, hu, top⟩ := U.exists_maximalFor (fun u => {y | Reaches A u y}) hU
  exact ⟨u, hu, fun x hx h => mem_component.2 ⟨top hx (fun _ => h.trans) Reaches.refl, h⟩⟩

omit [Fintype ι] in
theorem exists_sum_equiv {K K₁ K₂ : Finset ι} (sub : K₁ ⊆ K) (h : K₂ = K \ K₁) :
    ∃ e : K₁ ⊕ K₂ ≃ K, (∀ x, (e (inl x)).1 = x) ∧ ∀ x, (e (inr x)).1 = x := by
  subst h
  exact ⟨(Equiv.Finset.union _ _ disjoint_sdiff).trans (Equiv.subtypeEquivRight fun x => by
    rw [union_sdiff_of_subset sub]), fun _ => rfl, fun _ => rfl⟩

namespace NonnegEquivalence
variable (h : NonnegEquivalence A B R S l)
include h

/-! ## Its components -/

/-- A path in the joint graph between two vertices of A gives a path in A. -/
theorem reaches_left : Reaches (fromBlocks A R S B) (inl i) (inl i') ↔ Reaches A i i' := by
  refine ⟨fun path => ?_, fun path => path.map inl fun _ _ e => e⟩
  suffices ∀ u, Reaches (fromBlocks A R S B) (inl i) u →
      Sum.elim (Reaches A i) (fun j' => ∃ x j, Reaches A i x ∧ R x j ≠ 0 ∧ Reaches B j j') u from this _ path
  intro u path
  induction path with
  | refl => exact Reaches.refl
  | @tail u u' _ e ih =>
    rcases u with u | u <;> rcases u' with u' | u'
    · exact Reaches.trans ih (.edge e)
    · exact ⟨u, u', ih, e, .refl⟩
    · obtain ⟨x, j, first, out, rest⟩ := ih; exact first.trans (h.reaches out rest e)
    · obtain ⟨x, j, first, out, rest⟩ := ih; exact ⟨x, j, first, out, rest.trans (.edge e)⟩

theorem reaches_right : Reaches (fromBlocks A R S B) (inr j) (inr j') ↔ Reaches B j j' :=
  ⟨fun path => h.symm.reaches_left.1 (path.map Sum.swap (by rintro (x | x) (y | y) e <;> exact e)),
    fun path => path.map inr fun _ _ e => e⟩

theorem component_left : (component (fromBlocks A R S B) (inl v)).toLeft = component A v := by
  ext i; simp only [mem_toLeft, mem_component, h.reaches_left]

theorem component_right : (component (fromBlocks A R S B) (inr w)).toRight = component B w := by
  ext i; simp only [mem_toRight, mem_component, h.reaches_right]

/-- The shift equivalence restricts to any set of vertices that a path cannot leave and enter again. -/
theorem restrict {U : Finset (ι ⊕ κ)}
    (hU : ∀ x ∈ U, ∀ z ∈ U, ∀ y, Reaches (fromBlocks A R S B) x y → Reaches (fromBlocks A R S B) y z → y ∈ U) :
    NonnegEquivalence (block U.toLeft U.toLeft A) (block U.toRight U.toRight B) (block U.toLeft U.toRight R)
      (block U.toRight U.toLeft S) l := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, nonneg_block h.nonneg_A, nonneg_block h.nonneg_B, nonneg_block h.nonneg_R,
    nonneg_block h.nonneg_S⟩
  on_goal 4 => rw [block_mul, block_pow, h.SR]
  on_goal 3 => rw [block_mul, block_pow, h.RS]
  on_goal 2 => rw [block_mul, block_mul, h.BS]
  on_goal 1 => rw [block_mul, block_mul, h.AR]
  all_goals
    simp only [mem_toLeft, mem_toRight, ← h.reaches_left, ← h.reaches_right]
    intro x hx z hz y first second
    first | exact hU _ hx _ hz _ first second | exact hU _ hx _ hz _ (.edge first) (.edge second)

/-- A component that meets no cycle of A has no edges of A or of B, and there R is a single step. -/
theorem realizableOn_joint_of_acyclic (hl : 0 < l) {u : ι ⊕ κ}
    (acyclic : ∀ v, inl v ∈ component (fromBlocks A R S B) u → ¬ OnCycle A v) :
    RealizableOn (component (fromBlocks A R S B) u).toLeft (component (fromBlocks A R S B) u).toRight A B R := by
  have e := h.restrict (U := component _ u) fun _ hx _ hz _ => mem_component_of_between hx hz
  have noA : block (component (fromBlocks A R S B) u).toLeft (component (fromBlocks A R S B) u).toLeft A = 0 := by
    ext ⟨i, hi⟩ ⟨i', hi'⟩
    rw [mem_toLeft] at hi hi'
    by_contra edge
    exact acyclic i hi (.of_return (i := i') h.nonneg_A one_pos (by rwa [pow_one])
      (h.reaches_left.1 ((returns_of_mem hi').trans (reaches_of_mem hi))))
  have noB : block (component (fromBlocks A R S B) u).toRight (component (fromBlocks A R S B) u).toRight B = 0 := by
    ext ⟨j, hj⟩ ⟨j', hj'⟩
    rw [mem_toRight] at hj hj'
    by_contra edge
    -- The edge lies on a cycle of B, whose partner is a cycle of A.
    obtain ⟨v, p⟩ := h.symm.exists_partner (.of_return (v := j) (i := j') h.nonneg_B one_pos (by rwa [pow_one])
      (h.reaches_right.1 ((returns_of_mem hj').trans (reaches_of_mem hj))))
    refine acyclic v ?_ (h.symm.onCycle_partner hl p).2
    obtain ⟨out, x, back, path⟩ := p
    exact mem_component_of_between hj hj (.edge out) (.trans (j := inr x) (.edge back) (h.reaches_right.2 path))
  exact Steps.realizable (.step _ e.nonneg_R e.nonneg_S (by rw [e.RS, noA, zero_pow hl.ne'])
    (by rw [e.SR, noB, zero_pow hl.ne']))

/-- Any other component of the joint graph is a pair of corresponding components. -/
theorem realizableOn_joint (hl : 0 < l)
    (r : ∀ v w, Partner A R S v w → RealizableOn (component A v) (component B w) A B R) (u : ι ⊕ κ) :
    RealizableOn (component (fromBlocks A R S B) u).toLeft (component (fromBlocks A R S B) u).toRight A B R := by
  by_cases cycle : ∃ v, inl v ∈ component (fromBlocks A R S B) u ∧ OnCycle A v
  · obtain ⟨v, hv, cycle⟩ := cycle
    obtain ⟨w, p⟩ := h.exists_partner cycle
    have ⟨out, v', back, path⟩ := p
    have hw : inr w ∈ component (fromBlocks A R S B) u :=
      mem_component_of_between hv hv (.edge out) (.trans (j := inl v') (.edge back) (h.reaches_left.2 path))
    have := r v w p
    rwa [← h.component_left, ← h.component_right, component_eq hv, component_eq hw] at this
  · exact h.realizableOn_joint_of_acyclic hl fun v hv on => cycle ⟨v, hv, on⟩

/-! ## Joining them -/

/-- Let `U` be a set of vertices that no path leaves, and `C` a part of it that no edge enters from the rest. On `U` the
shift equivalence is block triangular, so it is realizable if it is realizable on `C` and on the rest. -/
theorem realizableOn_of_top_and_rest {C U : Finset (ι ⊕ κ)} (sub : C ⊆ U)
    (closed : ∀ x ∈ U, ∀ y, Reaches (fromBlocks A R S B) x y → y ∈ U)
    (zero : ∀ {x y}, x ∈ U \ C → y ∈ C → fromBlocks A R S B x y = 0) (top : RealizableOn C.toLeft C.toRight A B R)
    (rest : RealizableOn (U \ C).toLeft (U \ C).toRight A B R) : RealizableOn U.toLeft U.toRight A B R := by
  obtain ⟨e, e₁, e₂⟩ := exists_sum_equiv (toLeft_monotone sub) (toLeft_sdiff (u := U) (v := C))
  obtain ⟨e', e₁', e₂'⟩ := exists_sum_equiv (toRight_monotone sub) (toRight_sdiff (u := U) (v := C))
  refine realizable_of_two_blocks (h.restrict fun x hx _ _ y path _ => closed x hx y path) e e' ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j; rw [block_apply, e₁, e₂]; exact zero (mem_toLeft.1 i.2) (mem_toLeft.1 j.2)
  · intro i j; rw [block_apply, e₁', e₂']; exact zero (mem_toRight.1 i.2) (mem_toRight.1 j.2)
  · intro i j; rw [block_apply, e₁', e₂]; exact zero (mem_toLeft.1 i.2) (mem_toRight.1 j.2)
  · intro i j; rw [block_apply, e₁, e₂']; exact zero (mem_toRight.1 i.2) (mem_toLeft.1 j.2)
  · simp only [toBlocks₁₁, submatrix_apply, block_apply, e₁, e₁']; exact top
  · simp only [toBlocks₂₂, submatrix_apply, block_apply, e₂, e₂']; exact rest

/-- **R is realizable if it is realizable on every component of the joint graph.** The induction is over the sets of
vertices that no path leaves, and takes away a component at the top. -/
theorem realizable_of_joint (r : ∀ u,
    RealizableOn (component (fromBlocks A R S B) u).toLeft (component (fromBlocks A R S B) u).toRight A B R) :
    RealizableBySteps A B R := by
  suffices ∀ U : Finset (ι ⊕ κ), (∀ x ∈ U, ∀ y, Reaches (fromBlocks A R S B) x y → y ∈ U) →
      RealizableOn U.toLeft U.toRight A B R from
    (realizable_rename (Equiv.subtypeUnivEquiv (p := (· ∈ (univ : Finset (ι ⊕ κ)).toLeft)) (by simp))
      (Equiv.subtypeUnivEquiv (p := (· ∈ (univ : Finset (ι ⊕ κ)).toRight)) (by simp))).1 (this univ (by simp))
  intro U
  induction U using Finset.strongInduction with | H U ih => ?_
  intro closed
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact Steps.realizable (.step 0 (nonneg_block h.nonneg_R) Nonneg.zero
      (by ext ⟨i, hi⟩; simp at hi) (by ext ⟨i, hi⟩; simp at hi))
  obtain ⟨u, hu, top⟩ := exists_top_component (fromBlocks A R S B) hU
  have sub : component (fromBlocks A R S B) u ⊆ U := fun x hx => closed u hu x (reaches_of_mem hx)
  have rest_closed : ∀ x ∈ U \ component (fromBlocks A R S B) u, ∀ y, Reaches (fromBlocks A R S B) x y →
      y ∈ U \ component (fromBlocks A R S B) u := by
    simp only [mem_sdiff]
    exact fun x hx y path => ⟨closed x hx.1 y path, fun hy => hx.2 (top x hx.1 (path.trans (returns_of_mem hy)))⟩
  exact h.realizableOn_of_top_and_rest sub closed
    (fun hx hy => by_contra fun e => (mem_sdiff.1 (rest_closed _ hx _ (.edge e))).2 hy) (r u)
    (ih _ (sdiff_ssubset sub ⟨u, self_mem_component⟩) rest_closed)

end NonnegEquivalence
end ShiftConjugacy.Components
