import AaronsonAmbainis.Compatibility.Leaves

/-!
# The revealment lemma

In a function of low degree and small influences, the terms that involve the coordinates read by a shallow tree are small,
even though the tree chooses these coordinates adaptively (Lemma 9.4). They cannot cancel the other terms, so the function
vanishes identically on few leaves.

The functions here are real. For complex ones, add the inequalities for the real and the imaginary part.
-/

noncomputable section
namespace AaronsonAmbainis.Compatibility
open Finset EfronStein

variable {Ω : ProductSpace} {β : Type} {d : ℕ} {a : Ω → ℝ}

/-- The paper's `ã`: the sum of the components of `a` that involve no coordinate in `Q`. -/
def untouched (a : Ω → ℝ) (Q : Finset Ω.Coord) : Ω → ℝ := part a {S | Disjoint S Q}

/-- The components that meet `Q` weigh at most as much as the influences in `Q`. -/
theorem touched_weight_le (a : Ω → ℝ) (Q : Finset Ω.Coord) :
    ∑ S with ¬Disjoint S Q, weight Ω.marginal a S ≤ ∑ i ∈ Q, EfronStein.influence Ω.marginal a i := by
  simp only [influence_eq_sum, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun S _ => ?_
  have nonneg : ∀ i ∈ Q, 0 ≤ if i ∈ S then weight Ω.marginal a S else 0 := fun i _ => by
    split_ifs <;> simp [weight_nonneg]
  split_ifs with h
  · exact sum_nonneg nonneg
  · obtain ⟨i, hS, hQ⟩ := not_disjoint_iff.1 h
    exact (ite_eq_left hS).ge.trans (single_le_sum nonneg hQ)

/-- Among sets of one size, none contains another. So on each leaf the components that the tree has touched are orthogonal
to the others, and their norm can be computed exactly. -/
theorem ex_touched_level_sq (t : QueryTree Ω β) (a : Ω → ℝ) (j : ℕ) :
    (Ω.law.ex fun x => part a {S ∈ univ.powersetCard j | ¬Disjoint S (t.queried x)} x ^ 2) =
      Ω.law.ex fun x => ∑ S ∈ univ.powersetCard j with ¬Disjoint S (t.queried x), weight Ω.marginal a S := by
  let level : Finset (Finset Ω.Coord) := univ.powersetCard j
  let rest (Q : Finset Ω.Coord) := {S ∈ level | Disjoint S Q}
  have split (Q) (c : Finset Ω.Coord → ℝ) :
      ∑ S ∈ univ.powersetCard j with ¬Disjoint S Q, c S = ∑ S ∈ level, c S - ∑ S ∈ rest Q, c S :=
    eq_sub_of_add_eq' (sum_filter_add_sum_filter_not _ _ _)
  have square : (Ω.law.ex fun x => part a (rest (t.queried x)) x ^ 2) =
      Ω.law.ex fun x => ∑ S ∈ rest (t.queried x), weight Ω.marginal a S := by
    rw [ex_eq_ex_leaves t fun Q x => part a (rest Q) x ^ 2]
    exact Law.ex_congr _ fun x => condEx_part_sq a (fun S hS => (mem_filter.1 hS).2) x
  have cross : (Ω.law.ex fun x => part a (rest (t.queried x)) x * part a level x) =
      Ω.law.ex fun x => ∑ S ∈ rest (t.queried x), weight Ω.marginal a S := by
    rw [ex_eq_ex_leaves t fun Q x => part a (rest Q) x * part a level x]
    refine Law.ex_congr _ fun x => condEx_part_mul a (filter_subset _ _) (fun S hS T hT subset => ?_) x
    obtain ⟨hS, avoids⟩ := mem_filter.1 hS
    rwa [← eq_of_subset_of_card_le subset (by rw [(mem_powersetCard.1 hS).2, (mem_powersetCard.1 hT).2])]
  have expand (Q) (x : Ω) : part a {S ∈ univ.powersetCard j | ¬Disjoint S Q} x ^ 2 =
      part a level x ^ 2 - 2 * (part a (rest Q) x * part a level x) + part a (rest Q) x ^ 2 := by
    simp only [part, split]
    ring
  simp only [expand, split, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const, ex_part_sq, square, cross]
  ring

/-- A set that meets `Q` is not empty, so only the sizes `1, …, d` matter. -/
theorem sum_touched_eq_sum_levels (Q : Finset Ω.Coord) {c : Finset Ω.Coord → ℝ} (zero : ∀ S, d < S.card → c S = 0) :
    ∑ S with ¬Disjoint S Q, c S = ∑ j ∈ Icc 1 d, ∑ S ∈ univ.powersetCard j with ¬Disjoint S Q, c S := by
  simp only [powersetCard_eq_filter, powerset_univ, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_ite_eq]
  obtain rfl | nonempty := S.eq_empty_or_nonempty
  · simp
  rcases le_or_gt S.card d with small | large
  · rw [ite_eq_left (mem_Icc.2 ⟨card_pos.2 nonempty, small⟩)]
  · simp [zero S large]

/-- **Lemma 9.4.** -/
theorem revealment (degree : DegreeAtMost d a) (t : QueryTree Ω β) :
    (Ω.law.ex fun x => (a x - untouched a (t.queried x) x) ^ 2) ≤
      d * ∑ i, Ω.law.pr (i ∈ t.queried ·) * EfronStein.influence Ω.marginal a i := by
  have cauchy_schwarz (Q) (x : Ω) : (a x - untouched a Q x) ^ 2 ≤
      d * ∑ j ∈ Icc 1 d, part a {S ∈ univ.powersetCard j | ¬Disjoint S Q} x ^ 2 := by
    have : a x - untouched a Q x = ∑ S with ¬Disjoint S Q, component Ω.marginal a S x := by
      rw [sub_eq_iff_eq_add', untouched, part, sum_filter_add_sum_filter_not, sum_component]
    rw [this, sum_touched_eq_sum_levels Q fun S large => degree.component_eq_zero _ large x]
    exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp [part])
  have no_weight (S : Finset Ω.Coord) (large : d < S.card) : weight Ω.marginal a S = 0 := by
    simp [weight, degree.component_eq_zero _ large]
  calc (Ω.law.ex fun x => (a x - untouched a (t.queried x) x) ^ 2)
      ≤ d * Ω.law.ex fun x => ∑ S with ¬Disjoint S (t.queried x), weight Ω.marginal a S := by
        refine (Law.ex_mono _ fun x => cauchy_schwarz (t.queried x) x).trans_eq ?_
        simp only [sum_touched_eq_sum_levels _ no_weight, Law.ex_const_mul, Law.ex_sum, ex_touched_level_sq]
    _ ≤ d * Ω.law.ex fun x => ∑ i ∈ t.queried x, EfronStein.influence Ω.marginal a i :=
        mul_le_mul_of_nonneg_left (Law.ex_mono _ fun x => touched_weight_le a _) d.cast_nonneg
    _ = d * ∑ i, Ω.law.pr (i ∈ t.queried ·) * EfronStein.influence Ω.marginal a i := by
        simp only [Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_sum]
        simp

/-- On a leaf where `a` vanishes, the touched components have to cancel all the others. -/
theorem norm_le_of_vanishes {t : QueryTree Ω β} {x : Ω} (vanishes : ∀ z ∈ t.leaf x, a z = 0) :
    (Ω.law.ex fun z => a z ^ 2) ≤ ∑ i ∈ t.queried x, EfronStein.influence Ω.marginal a i +
      condEx Ω.marginal (fun z => (a z - untouched a (t.queried x) z) ^ 2) (t.queried x) x := by
  have zero (y : Ω) : a ((t.queried x).piecewise x y) = 0 := vanishes _ fun i hi => piecewise_eq_of_mem _ _ _ hi
  have cancels : condEx Ω.marginal (fun z => (a z - untouched a (t.queried x) z) ^ 2) (t.queried x) x =
      ∑ S with Disjoint S (t.queried x), weight Ω.marginal a S := by
    rw [← condEx_part_sq a (fun S hS => (mem_filter.1 hS).2) x]
    simp only [condEx, zero, zero_sub, neg_sq, untouched]
  rw [cancels, ProductSpace.law, ← parseval, ← sum_filter_add_sum_filter_not univ (Disjoint · (t.queried x))]
  linarith [touched_weight_le a (t.queried x)]

/-- So if `a` vanishes identically on the leaves of the inputs in `Z`, then `Z` is rare or the tree reads influential
coordinates. -/
theorem pr_vanishing_le (degree : DegreeAtMost d a) {t : QueryTree Ω β} {Z : Ω → Prop}
    (vanishes : ∀ x, Z x → ∀ z ∈ t.leaf x, a z = 0) :
    Ω.law.pr Z * (Ω.law.ex fun x => a x ^ 2) ≤
      ∑ i, (Ω.law.pr (fun x => Z x ∧ i ∈ t.queried x) + d * Ω.law.pr (i ∈ t.queried ·)) *
        EfronStein.influence Ω.marginal a i := by
  classical
  have leafwise : Ω.law.pr Z * (Ω.law.ex fun x => a x ^ 2) ≤
      ∑ i, Ω.law.pr (fun x => Z x ∧ i ∈ t.queried x) * EfronStein.influence Ω.marginal a i +
        Ω.law.ex fun x => (a x - untouched a (t.queried x) x) ^ 2 := by
    rw [ex_eq_ex_leaves t fun Q x => (a x - untouched a Q x) ^ 2]
    simp only [Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_sum, ← Law.ex_add]
    refine Law.ex_mono _ fun x => ?_
    by_cases hx : Z x
    · simpa [hx] using norm_le_of_vanishes (vanishes x hx)
    · simpa [hx, condEx] using Law.ex_nonneg _ _ fun _ => sq_nonneg _
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith [revealment degree t]

end AaronsonAmbainis.Compatibility
