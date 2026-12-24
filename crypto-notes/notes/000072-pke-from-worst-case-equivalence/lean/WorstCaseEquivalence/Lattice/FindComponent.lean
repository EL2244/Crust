import WorstCaseEquivalence.Background.Subspaces
import WorstCaseEquivalence.Lattice.RationalPart

/-!
# Finding a component in which a subspace is not invariant (Lemma 7.5)

A component `E` is determined by its *signature*, the small fractions `tr (E g) / tr E` for the spanning elements `g`. By Lagrange
interpolation we can compute the sum of all components whose signature has some prescribed values. So we prescribe one value after
another, taking care that this sum still does not leave the subspace invariant, until a single component is left.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix PermGroups

section Components
variable {n q : ℕ} [Fact q.Prime] {G : Subgroup (Perm (Fin n))} {Γ : Finset (Perm (Fin n))} {E E' X Y Z : Square ℚ n}

/-- The components add up to the identity. -/
theorem eq_of_forall_component (h : ∀ E, IsComponent G E → E * X = E * Y) : X = Y := by
  simpa only [one_mul] using IsCentral.idempotent_induction (G := G) (p := fun E => E * X = E * Y) (by simp) h
    (fun _ _ _ _ _ _ _ h h' => by simp only [add_mul, h, h']) .one (mul_one 1)

theorem IsComponent.mul_eq_zero_of_ne (hE : IsComponent G E) (hE' : IsComponent G E') (ne : E ≠ E') : E * E' = 0 := by
  have comm : E' * E = E * E' := hE.toIsCentral.commute hE'.mem
  have left : E * (E * E') = E * E' := by rw [← mul_assoc, hE.idem]
  have right : E' * (E * E') = E * E' := by rw [← comm, ← mul_assoc, hE'.idem]
  have idem : E * E' * (E * E') = E * E' := by rw [mul_assoc, right, left]
  have central := hE.toIsCentral.mul hE'.toIsCentral
  exact of_not_not fun nonzero => ne (((hE.primitive _ central idem left).resolve_left nonzero).symm.trans
    ((hE'.primitive _ central idem right).resolve_left nonzero))

/-- The normalized character of a component. -/
def signature (E : Square ℚ n) (g : Perm (Fin n)) : ℚ := (E * permMatrix ℚ g).trace / E.trace

theorem IsComponent.eq_of_signature (hE : IsComponent G E) (hE' : IsComponent G E') (spans : Spans Γ G)
    (same : ∀ g : Γ, signature E g = signature E' g) : E = E' := by
  obtain ⟨c, eq⟩ := spans.mem_iff.1 hE.mem
  have linear (X : Square ℚ n) : (X * E).trace / X.trace = ∑ g, c g * signature X g := by
    simp only [← eq, Finset.mul_sum, trace_sum, Finset.sum_div, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc, signature]
  refine of_not_not fun ne => one_ne_zero (α := ℚ) ?_
  calc 1 = (E * E).trace / E.trace := by rw [hE.idem, div_self (hE.trace_ne_zero charAbove_rat)]
    _ = (E' * E).trace / E'.trace := by simp only [linear, same]
    _ = 0 := by rw [hE'.mul_eq_zero_of_ne hE (Ne.symm ne), trace_zero, zero_div]

/-- A fraction whose numerator and denominator are at most `n`. -/
abbrev SmallFraction (n : ℕ) : Type := Fin (2 * n + 1) × Fin (2 * n + 1)

def SmallFraction.value (x : SmallFraction n) : ℚ := (x.1.val - n) / (x.2.val - n)

theorem IsComponent.exists_smallFraction (hE : IsComponent G E) {g : Perm (Fin n)} (hg : g ∈ G) :
    ∃ x : SmallFraction n, signature E g = x.value := by
  have small {g} (hg : g ∈ G) : ∃ k : Fin (2 * n + 1), (E * permMatrix ℚ g).trace = k.val - n := by
    obtain ⟨t, eq, le⟩ := hE.toIsCentral.exists_trace_eq_int hE.idem hg
    rw [abs_le] at le
    exact ⟨⟨(t + n).toNat, by omega⟩, eq.trans (by exact_mod_cast (by omega : t = (t + n).toNat - n))⟩
  obtain ⟨a, ha⟩ := small hg
  obtain ⟨b, hb⟩ := small G.one_mem
  exact ⟨(a, b), by rw [signature, SmallFraction.value, ← ha, ← hb, permMatrix_one, mul_one]⟩

/-! ## Selecting components by their signatures -/

/-- The wish that the signature at a spanning element have a certain value. -/
abbrev Wish (Γ : Finset (Perm (Fin n))) : Type := Γ × SmallFraction n

variable (G) in
/-- A factor of Lagrange's formula. It is 1 on the components that fulfil the wish, and 0 on those that have the other value `x`. -/
def lagrangeFactor (wish : Wish Γ) (x : SmallFraction n) : Square ℚ n :=
  1 + (wish.2.value - x.value)⁻¹ • (classAverage G (rationalPart wish.1.1) - wish.2.value • 1)

variable (G) in
/-- The sum of the components that fulfil all the wishes. -/
def selected (wishes : Finset (Wish Γ)) : Square ℚ n :=
  ((sorted (wishes ×ˢ Finset.univ)).map fun p => lagrangeFactor G p.1 p.2).prod

variable {wishes : Finset (Wish Γ)}

open Classical in
theorem IsComponent.mul_selected (hE : IsComponent G E) (spans : Spans Γ G) (wishes : Finset (Wish Γ)) :
    E * selected G wishes = if ∀ wish ∈ wishes, signature E wish.1 = wish.2.value then E else 0 := by
  have product (l : List (Wish Γ × SmallFraction n)) : E * (l.map fun p => lagrangeFactor G p.1 p.2).prod =
      (l.map fun p => 1 + (p.1.2.value - p.2.value)⁻¹ * (signature E p.1.1 - p.1.2.value)).prod • E := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have : E * lagrangeFactor G p.1 p.2 = (1 + (p.1.2.value - p.2.value)⁻¹ * (signature E p.1.1 - p.1.2.value)) • E := by
        rw [lagrangeFactor, mul_add, Matrix.mul_smul, mul_sub, hE.mul_classAverage_rationalPart (spans.subset _ p.1.1.2),
          Matrix.mul_smul, mul_one, add_smul, one_smul, mul_smul, sub_smul, signature]
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, this, Matrix.smul_mul, ih, smul_smul]
  rw [selected, product, prod_map_sorted]
  split_ifs with fulfils
  · rw [Finset.prod_eq_one fun p hp => by simp [fulfils p.1 (Finset.mem_product.1 hp).1], one_smul]
  · push Not at fulfils
    obtain ⟨wish, mem, ne⟩ := fulfils
    obtain ⟨x, eq⟩ := hE.exists_smallFraction (spans.subset _ wish.1.2)
    rw [Finset.prod_eq_zero (i := (wish, x)) (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩), zero_smul]
    rw [← eq, ← neg_sub wish.2.value, mul_neg, inv_mul_cancel₀ (sub_ne_zero.2 ne.symm), add_neg_cancel]

theorem isCentral_selected (spans : Spans Γ G) : IsCentral G (selected G wishes) :=
  List.prod_induction _ (fun _ _ => .mul) .one <| List.forall_mem_map.2 fun p _ =>
    IsCentral.one.add (((isCentral_classAverage (rationalPart_mem (spans.subset _ p.1.1.2))).sub (IsCentral.one.smul _)).smul _)

theorem selected_idem (spans : Spans Γ G) : selected G wishes * selected G wishes = selected G wishes :=
  eq_of_forall_component (G := G) fun E hE => by
    have := hE.mul_selected spans wishes
    rw [← mul_assoc]
    split_ifs at this <;> simp only [this, zero_mul]

/-! ## Where a subspace is invariant -/

variable {D : LinearCode (𝔽 q) (Fin n)}

variable (Γ D) in
/-- The part of `D` that the central idempotent `Z` cuts out is invariant. -/
def InvariantIn (Z : Square ℚ n) : Prop := ∀ g ∈ Γ, ∀ i, (reduce q Z * permMatrix (𝔽 q) g) *ᵥ generatorMatrix D i ∈ D

theorem invariantIn_iff (spans : Spans Γ G) :
    InvariantIn Γ D Z ↔ ∀ X ∈ groupAlgebra (𝔽 q) G, ∀ x ∈ D, (reduce q Z * X) *ᵥ x ∈ D := by
  refine ⟨fun h X hX x hx => ?_, fun h g hg i =>
    h _ (groupAlgebra.perm_mem (spans.subset g hg)) _ (generatorMatrix_mem D i)⟩
  obtain ⟨c, rfl⟩ := spans.mem_iff.1 hX
  simp only [Finset.mul_sum, Matrix.sum_mulVec, Matrix.mul_smul, smul_mulVec]
  refine D.sum_mem fun g _ => D.smul_mem _ ?_
  exact (Submodule.span_le (p := D.comap (reduce q Z * permMatrix (𝔽 q) g.1).mulVecLin)).2 (Set.range_subset_iff.2 (h g g.2))
    ((span_generatorMatrix D).ge hx)

private theorem central_mulVec_mem (summand : IsSummand G D) {z : Square (𝔽 q) n} (hz : IsCentral G z) {x} (hx : x ∈ D) :
    z *ᵥ x ∈ D := by
  obtain ⟨P, hP, -, rfl⟩ := summand
  obtain ⟨y, rfl⟩ := hx
  exact ⟨z *ᵥ y, by simp only [mulVecLin_apply, mulVec_mulVec, hz.commute hP]⟩

theorem invariantIn_of_fixes (spans : Spans Γ G) (summand : IsSummand G D) (central : IsCentral G (reduce q Z))
    (fixes : Fixes G (D.map (reduce q Z).mulVecLin)) : InvariantIn Γ D Z := fun g hg i => by
  obtain ⟨y, hy, eq⟩ : (permMatrix _ g * reduce q Z) *ᵥ generatorMatrix D i ∈ D.map (reduce q Z).mulVecLin := by
    rw [← fixes g (spans.subset g hg), mem_smul_code, ← mulVec_mulVec, permMatrix_mulVec]
    exact ⟨_, generatorMatrix_mem D i, by ext; simp⟩
  rw [← central.comm g (spans.subset g hg), ← eq]
  exact central_mulVec_mem summand central hy

theorem fixes_of_invariantIn_one (spans : Spans Γ G) (h : InvariantIn Γ D 1) : Fixes G D := by
  have moved (g) (hg : g ∈ G) (x) (hx : x ∈ D) : x ∘ g ∈ D := by
    simpa [permMatrix_mulVec, Function.comp_def] using (invariantIn_iff spans).1 h _ (groupAlgebra.perm_mem (G.inv_mem hg)) x hx
  exact fun g hg =>
    le_antisymm (fun x hx => by simpa [Function.comp_def] using moved _ (G.inv_mem hg) _ (mem_smul_code.1 hx)) (moved g hg)

/-- If `D` is not invariant in a sum of components, then it is not invariant in one of them. -/
theorem exists_component_of_not_invariantIn (hq : n < q) (hZ : IsCentral G Z) (idem : Z * Z = Z) :
    ¬InvariantIn Γ D Z → ∃ E, IsComponent G E ∧ E * Z = E ∧ ¬InvariantIn Γ D E := by
  refine IsCentral.idempotent_induction (p := fun Z => ¬InvariantIn Γ D Z → ∃ E, IsComponent G E ∧ E * Z = E ∧ ¬InvariantIn Γ D E)
    (by simp [InvariantIn]) (fun E hE h => ⟨E, hE, hE.idem, h⟩) (fun Z Z' hZ hZ' idem idem' orthogonal ih ih' h => ?_) hZ idem
  by_cases first : InvariantIn Γ D Z
  · obtain ⟨E, hE, eq, no⟩ := ih' fun second => h fun g hg i => by
      rw [reduce_add (hZ.reducible idem hq) (hZ'.reducible idem' hq), add_mul, add_mulVec]
      exact add_mem (first g hg i) (second g hg i)
    exact ⟨E, hE, by rw [← eq, mul_assoc, mul_add, ← hZ'.commute hZ.mem, orthogonal, idem', zero_add], no⟩
  · obtain ⟨E, hE, eq, no⟩ := ih first
    exact ⟨E, hE, by rw [← eq, mul_assoc, mul_add, orthogonal, idem, add_zero], no⟩

/-- When no wish can be added, a single component is left. -/
theorem isComponent_selected (hq : n < q) (spans : Spans Γ G) (summand : IsSummand G D)
    (uneven : ¬InvariantIn Γ D (selected G wishes))
    (maximal : ∀ wish, ¬InvariantIn Γ D (selected G (insert wish wishes)) → wish ∈ wishes) :
    IsComponent G (selected G wishes) := by
  obtain ⟨E, hE, below, uneven⟩ := exists_component_of_not_invariantIn hq (isCentral_selected spans) (selected_idem spans) uneven
  have fulfils : ∀ wish ∈ wishes, signature E wish.1 = wish.2.value :=
    of_not_not fun no => hE.ne_zero (by rw [← below, hE.mul_selected spans, ite_eq_right no])
  have wished (g : Γ) : ∃ x, (g, x) ∈ wishes := (hE.exists_smallFraction (spans.subset _ g.2)).imp fun x eq =>
    maximal _ fun invariant => uneven fun h hh i => by
      have below := hE.mul_selected spans (insert (g, x) wishes)
      rw [ite_eq_left (by rw [Finset.forall_mem_insert]; exact ⟨eq, fulfils⟩)] at below
      rw [← below, reduce_mul (hE.reducible hE.idem hq) ((isCentral_selected spans).reducible (selected_idem spans) hq),
        mul_assoc, ← mulVec_mulVec]
      exact central_mulVec_mem summand (hE.toIsCentral.isCentral_reduce hE.idem hq) (invariant h hh i)
  convert hE
  refine eq_of_forall_component (G := G) fun E' hE' => ?_
  obtain rfl | ne := eq_or_ne E' E
  · rw [below, hE.idem]
  · rw [hE'.mul_eq_zero_of_ne hE ne, hE'.mul_selected spans, ite_eq_right]
    exact fun h => ne (hE'.eq_of_signature hE spans fun g => (wished g).elim fun x mem => (h _ mem).trans (fulfils _ mem).symm)

end Components

/-! ## The algorithm -/

variable {α : Type} {e : α → Tree} {n q : α → ℕ} [∀ a, Fact (q a).Prime] {G : ∀ a, Subgroup (Perm (Fin (n a)))}
  {Γ : ∀ a, Finset (Perm (Fin (n a)))} {D : ∀ a, LinearCode (𝔽 (q a)) (Fin (n a))}

theorem ptime_selected {wishes : ∀ a, Finset (Wish (Γ a))} (hn : PTime e n) (hG : PTime e G) (h : PTime e wishes) :
    PTime e fun a => selected (G a) (wishes a) := by
  have points : Listed (ext e fun a => Wish (Γ a) × SmallFraction (n a)) fun p => Fin (n p.1) := .fin hn.weaken
  have one := ptime_ratMatrix_one points
  exact ptime_ratMatrix_listProd (.fin hn) <| PTime.map (by ptime) <| ptime_ratMatrix_add points one <|
    ptime_ratMatrix_smul points (by polytime) <| ptime_ratMatrix_sub points
      (ptime_classAverage_rat hn.weaken hG.weaken (ptime_rationalPart hn.weaken (by ptime)))
      (ptime_ratMatrix_smul points (by polytime) one)

theorem pdec_invariantIn {Z : ∀ a, Square ℚ (n a)} (hn : PTime e n) (hq : BTime e q) (hΓ : PTime e Γ) (hD : PTime e D)
    (hZ : PTime e Z) : PDec e fun a => InvariantIn (Γ a) (D a) (Z a) := by
  have hF := pfield_primeField hq
  have := ptime_reduce hn hq hZ
  have := ptime_generatorMatrix hD
  polytime

/-- If `G` does not fix `D`, **one finds in polynomial time a rational component in which it does not.** -/
theorem exists_component (hn : PTime e n) (hq : BTime e q) (hG : PTime e G) (hΓ : PTime e Γ) (hD : PTime e D) :
    ∃ E : ∀ a, Square ℚ (n a), PTime e E ∧ ∀ a, n a < q a → Spans (Γ a) (G a) → IsSummand (G a) (D a) → ¬Fixes (G a) (D a) →
      IsComponent (G a) (E a) ∧ ¬Fixes (G a) ((D a).map (reduce (q a) (E a)).mulVecLin) := by
  classical
  have elements := Listed.coeFinset hΓ
  obtain ⟨invariant, test, eq⟩ : ∃ p : ∀ a, Finset (Wish (Γ a)) → Prop,
      (PDec (ext e fun a => Finset (Wish (Γ a))) fun S => p S.1 S.2) ∧ ∀ a S, p a S ↔ InvariantIn (Γ a) (D a) (selected (G a) S) :=
    ⟨_, pdec_invariantIn hn.weaken hq.weaken hΓ.weaken hD.weaken (ptime_selected hn.weaken hG.weaken PTime.var), fun _ _ => .rfl⟩
  obtain ⟨wishes, hwishes, result⟩ := SmallIf.local_search (e := e) (P := fun a S => invariant a S → invariant a ∅)
    (.of_bounded (by ptime)) (fun _ => ∅) (fun a S => (Sᶜ.image fun wish => insert wish S).filter fun S' => ¬invariant a S')
    (fun _ S => Sᶜ.card) (by ptime) (by ptime) (PTime.pbound (by ptime)) (fun _ => id) fun a S _ S' move => by
      obtain ⟨move, uneven⟩ := Finset.mem_filter.1 move
      obtain ⟨wish, new, rfl⟩ := Finset.mem_image.1 move
      exact ⟨uneven.elim, by simpa only [Finset.compl_insert] using Finset.card_erase_lt_of_mem new⟩
  refine ⟨_, ptime_selected hn hG hwishes, fun a lt spans summand moved => ?_⟩
  simp only [eq, Finset.filter_eq_empty_iff, Finset.forall_mem_image, Finset.mem_compl, not_imp_not] at result
  have uneven := mt (result a).1 fun h => moved (fixes_of_invariantIn_one spans (by simpa [selected, sorted] using h))
  exact ⟨isComponent_selected lt spans summand uneven fun _ h => (result a).2 h,
    mt (invariantIn_of_fixes spans summand ((isCentral_selected spans).isCentral_reduce (selected_idem spans) lt)) uneven⟩

end WorstCaseEquivalence
