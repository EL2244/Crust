import LubyRackoffSix.Middle.Moving
import LubyRackoffSix.Middle.Patterns
import LubyRackoffSix.Middle.Swapping

/-!
# Imposing the equations one at a time (Section 6.2)

Fix `Y`. Suppose that the equations of the queries before `t` have been imposed on `X`, and that `t` collides at `Y` with an
earlier query `j`. Unless it fails, the switching matches the placements that break the new equation evenly with those that
satisfy it, and keeps their collision patterns. So the new equation changes the law of the pattern by at most the
probability of failure.

The paper first sets aside the `Y` whose ties have a cycle. Here a cycle is just one more way for the switching to fail.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

/-- A transcript of the four middle rounds, from `(a i, l i)` to `(r i, b i)`, under the hypotheses of Proposition 6.2. -/
structure Words (ι G H : Type) where
  (a : ι → G) (l : ι → H) (r : ι → G) (b : ι → H)
  inputs : Distinct a l
  outputs : Distinct r b
  apart : Distinct l r

/-- An event is at most as likely as another if it maps into it one to one, without a change of mass. -/
private theorem pr_le_of_matching {α : Type} [Finite α] (μ : Law α) {E F : α → Prop} (φ ψ : α → α)
    (h : ∀ x, E x → F (φ x) ∧ μ.mass (φ x) = μ.mass x ∧ ψ (φ x) = x) : μ.pr E ≤ μ.pr F := by
  classical
  have := Fintype.ofFinite α
  have h x (hx : x ∈ univ.filter E) := h x (mem_filter.1 hx).2
  calc μ.pr E = ∑ x ∈ univ.filter E, μ.mass (φ x) := (μ.pr_eq_sum E).trans (sum_congr rfl fun x hx => (h x hx).2.1.symm)
    _ = μ.pr (· ∈ (univ.filter E).image φ) := by
      rw [μ.pr_mem, sum_image fun x hx y hy e => by rw [← (h x hx).2.2, e, (h y hy).2.2]]
    _ ≤ μ.pr F := μ.pr_mono fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (h x hx).1

variable {G H ι : Type}

/-- The two queries of the new equation. -/
def anchor (t j : ι) : Bool → ι
  | false => t
  | true => j

variable [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

namespace Words
variable [Group G] (w : Words ι G H) (Y : ι → H) (t j : ι)

/-- Two balls are tied by a collision at `l`, or by an equation that has already been imposed. -/
def Tied (i i' : ι) : Prop := w.l i = w.l i' ∨ i < t ∧ i' < t ∧ Y i = Y i'

/-- A configuration is a placement of the balls that satisfies all these ties, equation (6.3). -/
def IsConfiguration (X : ι → G) : Prop := Equations w.a w.l univ X ∧ Equations w.r Y (Iio t) X

/-- The elements `g₀ = (r t)⁻¹ · X t` and `g₁ = (r j)⁻¹ · X j`. The new equation says that they are equal. -/
def offset (X : ι → G) (ε : Bool) : G := (w.r (anchor t j ε))⁻¹ * X (anchor t j ε)

/-- The switching succeeds: the swap that moves the ball `t` belongs to a saturated set of swaps that do not overlap and do
not touch the ball `j`. The paper's event `𝓕ₜ` is the negation. -/
def Switchable (X : ι → G) : Prop :=
  ∃ B, Saturated (w.Tied Y t) (w.offset t j X) X B ∧ w.r t ∈ B ∧ NoOverlap (w.offset t j X) B ∧
    ∀ ε, X j * (w.offset t j X ε)⁻¹ ∉ B

variable {w Y t j}

omit [Fintype ι] in
theorem equations_insert (lt : j < t) (collide : Y t = Y j) (X : ι → G) :
    Equations w.r Y (Iic t) X ↔ (w.r t)⁻¹ * X t = (w.r j)⁻¹ * X j ∧ Equations w.r Y (Iio t) X := by
  have hj := mem_Iio.2 lt
  simp only [Equations, ← Iio_insert, mem_insert]
  grind

/-- A successful switching keeps the old ties and the pattern, makes the new equation true, and can be undone. -/
theorem Switchable.switch_spec {X : ι → G} (h : w.Switchable Y t j X) (config : w.IsConfiguration Y t X) :
    let π := switch (w.Tied Y t) (w.offset t j X) (w.r t)
    w.IsConfiguration Y t (π X) ∧ pattern (π X) = pattern X ∧ (∀ ε, w.offset t j (π X) ε = w.offset t j X true) ∧
      π (π X) = X := by
  obtain ⟨B, saturated, start, noOverlap, stays⟩ := h
  have sub := saturated.forced_subset start
  have noOverlap : NoOverlap _ (forced (w.Tied Y t) (w.offset t j X) (w.r t) X) := fun x h₀ h₁ => noOverlap x (sub h₀) (sub h₁)
  refine ⟨⟨fun i hi i' hi' e => saturated_forced.swapBins_tie (.inl e) (config.1 i hi i' hi' e),
    fun i hi i' hi' e => saturated_forced.swapBins_tie (.inr ⟨mem_Iio.1 hi, mem_Iio.1 hi', e⟩) (config.2 i hi i' hi' e)⟩,
    Setoid.ext fun _ _ => noOverlap.involutive.injective.eq_iff, ?_, switch_switch noOverlap⟩
  rintro (_ | _)
  · have first : X t * (w.offset t j X false)⁻¹ = w.r t := by simp [offset, anchor]
    show (w.r t)⁻¹ * swapBins _ _ (X t) = _
    rw [swapBins, first, ite_eq_left start_mem_forced, ← mul_assoc (X t), first, inv_mul_cancel_left]
  · show (w.r j)⁻¹ * swapBins _ _ (X j) = (w.r j)⁻¹ * X j
    rw [swapBins, ite_eq_right fun h => stays _ (sub h), ite_eq_right fun h => stays _ (sub h), mul_one]

variable [Fintype G] [Fintype H] (w Y t j)

/-- The law of `X`, given the equations of the queries before `t`. -/
def placements : Law (ι → G) := (nextWords w.a w.l).cond (Equations w.r Y (Iio t))

/-- The probability that the switching fails. -/
def failure : ℝ := (w.placements Y t).pr fun X => w.IsConfiguration Y t X ∧ ¬w.Switchable Y t j X

/-- The sum of these probabilities over the equations of the queries in `P`. Over all queries it bounds the paper's `Λ(Y)`,
which takes only one `j` for each `t`. -/
def totalFailure (P : Finset ι) : ℝ := ∑ t ∈ P, ∑ j, 𝟙[j < t ∧ Y t = Y j] * w.failure Y t j

variable {w Y t j}

/-- A union of clusters can be moved. -/
theorem movable_placements {R : ι → Prop} (closed : ∀ i i', w.Tied Y t i i' → (R i ↔ R i')) : Movable (w.placements Y t) R :=
  (movable_nextWords w.a fun i i' e => (closed i i' (.inl e)).1).cond fun δ X =>
    forall₅_congr fun i hi i' hi' e => move_tie (closed i i' (.inr ⟨mem_Iio.1 hi, mem_Iio.1 hi', e⟩)) _ _ δ X

/-- For each value of `g₀`, the switching maps the configurations where it succeeds one to one into those with `g₀ = g₁`. -/
theorem pr_switchable_le (lt : j < t) (collide : Y t = Y j) (E : Setoid ι → Prop) :
    ((nextWords w.a w.l).pr fun X => w.IsConfiguration Y t X ∧ w.Switchable Y t j X ∧ E (pattern X)) ≤
      Fintype.card G * (nextWords w.a w.l).pr fun X => Equations w.r Y (Iic t) X ∧ E (pattern X) := by
  rw [Law.pr_eq_sum_fiber _ _ fun X => w.offset t j X false, ← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun g₀ _ => ?_
  refine pr_le_of_matching _ (fun X => switch (w.Tied Y t) (w.offset t j X) (w.r t) X)
    (fun X => switch (w.Tied Y t) (fun ε => bif ε then w.offset t j X true else g₀) (w.r t) X) ?_
  rintro X ⟨rfl, config, switchable, hE⟩
  obtain ⟨config', samePattern, equation, undo⟩ := switchable.switch_spec config
  refine ⟨⟨(equations_insert lt collide _).2 ⟨(equation false).trans (equation true).symm, config'.2⟩, samePattern ▸ hE⟩, ?_, ?_⟩
  · simp only [mass_nextWords, fit, config.1, config'.1]
  · have : (fun ε => bif ε then w.offset t j X true else w.offset t j X false) = w.offset t j X := by ext (_ | _) <;> rfl
    simpa only [equation, this] using undo

private theorem equations_of_mem_support {X : ι → G} (h : X ∈ (nextWords w.a w.l).support) : Equations w.a w.l univ X := by
  obtain ⟨f, rfl⟩ := mem_support_law.1 h
  exact fun i _ i' _ e => by simp [e]

/-- If the switching can succeed at all, then `t` and `j` lie in different clusters, and the new equation costs a factor
`|G|`. -/
theorem pr_equations_insert (lt : j < t) (collide : Y t = Y j) (pos : 0 < (nextWords w.a w.l).pr (Equations w.r Y (Iio t)))
    (hope : w.failure Y t j < 1) :
    (nextWords w.a w.l).pr (Equations w.r Y (Iic t)) =
      (nextWords w.a w.l).pr (Equations w.r Y (Iio t)) / Fintype.card G := by
  obtain ⟨X, hX, success⟩ := Law.exists_not_of_pr_lt_one _ hope
  obtain ⟨hX, old⟩ := (Law.mem_support_cond pos).1 hX
  obtain ⟨B, saturated, start, -, stays⟩ := not_and_not_right.1 success ⟨equations_of_mem_support hX, old⟩
  have uniform := (movable_placements (saturated false)).pr_equation_and (E := fun _ => True) (i := t) (j := j)
    (fun _ _ => .rfl) (by simpa [offset, anchor] using start) (stays false) (w.r t * (w.r j)⁻¹)
  rw [Law.pr_true] at uniform
  rw [← mul_one_div, ← uniform, placements, Law.pr_mul_pr_cond]
  exact Law.pr_congr _ fun X => by rw [equations_insert lt collide, inv_mul_eq_iff_eq_mul, mul_assoc, and_true, and_comm]

/-- **Lemma 6.4.** One more equation changes the law of the collision pattern by at most the probability that the switching
fails. -/
theorem one_more_equation (lt : j < t) (collide : Y t = Y j) (pos : 0 < (nextWords w.a w.l).pr (Equations w.r Y (Iio t))) :
    Close (w.failure Y t j) (((nextWords w.a w.l).cond (Equations w.r Y (Iio t))).map pattern)
      (((nextWords w.a w.l).cond (Equations w.r Y (Iic t))).map pattern) := by
  obtain hopeless | hope := le_or_gt 1 (w.failure Y t j)
  · exact (close_one _ _).mono hopeless
  have cost := pr_equations_insert lt collide pos hope
  refine close_of_pr_le fun E => ?_
  calc (w.placements Y t).pr (fun X => E (pattern X))
      ≤ (w.placements Y t).pr (fun X => w.IsConfiguration Y t X ∧ w.Switchable Y t j X ∧ E (pattern X)) + w.failure Y t j := by
        refine (Law.pr_mono_support _ fun X hX hE => ?_).trans (Law.pr_or_le _ _ _)
        have config : w.IsConfiguration Y t X := ((Law.mem_support_cond pos).1 hX).imp_left equations_of_mem_support
        exact (em _).imp (⟨config, ·, hE⟩) (⟨config, ·⟩)
    _ ≤ _ := by
        refine add_le_add ((Law.pr_cond_le pos _).trans ?_) le_rfl
        rw [Law.pr_map, Law.pr_cond (cost ▸ div_pos pos (Nat.cast_pos.2 Fintype.card_pos)), cost, div_div_eq_mul_div, mul_comm]
        exact div_le_div_of_nonneg_right (pr_switchable_le lt collide E) pos.le

/-- After the equations of an initial segment of the queries, each has cost a factor `|G|`, and the pattern has hardly
changed. -/
theorem impose_equations (P : Finset ι) (initial : IsLowerSet (P : Set ι)) (hope : w.totalFailure Y P < 1) :
    Fintype.card G ^ repeats Y P * (nextWords w.a w.l).pr (Equations w.r Y P) = 1 ∧
      Close (w.totalFailure Y P) ((nextWords w.a w.l).map pattern)
        (((nextWords w.a w.l).cond (Equations w.r Y P)).map pattern) := by
  classical
  induction P using Finset.induction_on_max with
  | empty =>
    have : Equations w.r Y ∅ = fun _ => True := by ext; simp [Equations]
    simpa [this, repeats, totalFailure] using Close.refl _
  | insert t P below ih =>
    obtain rfl : P = Iio t := Subset.antisymm (fun i hi => mem_Iio.2 (below i hi)) fun i hi =>
      (mem_insert.1 (initial (mem_Iio.1 hi).le (mem_insert_self t P))).resolve_left (mem_Iio.1 hi).ne
    rw [Iio_insert] at hope ⊢
    have nonneg j (_ : j ∈ univ) : 0 ≤ 𝟙[j < t ∧ Y t = Y j] * w.failure Y t j := mul_nonneg (ind_nonneg _) (Law.pr_nonneg _ _)
    have total : w.totalFailure Y (Iic t) = ∑ j, 𝟙[j < t ∧ Y t = Y j] * w.failure Y t j + w.totalFailure Y (Iio t) :=
      Iio_insert t ▸ sum_insert notMem_Iio_self
    obtain ⟨cost, close⟩ := ih (coe_Iio t ▸ isLowerSet_Iio t) (by linarith [sum_nonneg nonneg])
    by_cases collides : ∃ j < t, Y t = Y j
    · have count : repeats Y (Iic t) = repeats Y (Iio t) + 1 := by simp [repeats, ← Iio_insert, filter_insert, collides]
      obtain ⟨j, lt, collide⟩ := collides
      have pos : 0 < (nextWords w.a w.l).pr (Equations w.r Y (Iio t)) :=
        (Law.pr_nonneg _ _).lt_of_ne' (right_ne_zero_of_mul_eq_one cost)
      have term := single_le_sum nonneg (mem_univ j)
      rw [ind_pos ⟨lt, collide⟩, one_mul] at term
      refine ⟨?_, (close.trans (one_more_equation lt collide pos)).mono (by linarith)⟩
      rwa [pr_equations_insert lt collide pos (by linarith [close.nonneg]), count, pow_succ, mul_assoc,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    · have count : repeats Y (Iic t) = repeats Y (Iio t) := by
        simp only [repeats, ← Iio_insert, filter_insert, ite_eq_right collides]
      have same : Equations w.r Y (Iic t) = Equations w.r Y (Iio t) := by
        ext X
        simp only [Equations, ← Iio_insert, mem_insert, mem_Iio]
        clear * - collides
        grind
      rw [count, same]
      exact ⟨cost, close.mono (by linarith [sum_nonneg nonneg])⟩

/-- **The equations carry almost no information about which queries collide:** inequality (6.4). -/
theorem losesAtMost (w : Words ι G H) (Y : ι → H) :
    LosesAtMost (nextWords w.a w.l) pattern (fit w.r Y) (w.totalFailure Y univ) := by
  obtain hopeless | hope := le_or_gt 1 (w.totalFailure Y univ)
  · exact .of_one_le (fit_nonneg _ _) hopeless
  obtain ⟨cost, close⟩ := impose_equations univ (by simpa using isLowerSet_univ) hope
  refine fun E => (sub_le_iff_le_add.2 (close.pr_le E)).trans_eq ?_
  simp only [fit, mul_comm 𝟙[E _], mul_assoc, ← ind_and, Law.ex_const_mul, ex_ind]
  rw [← Law.pr_mul_pr_cond, ← mul_assoc, cost, one_mul, Law.pr_map]

end Words
end LubyRackoffSix
