import Shared.LinearAlgebra.Compactness

/-!
# Averages over long, thin boxes

The average of a sequence of functions on `ℤ²` is the limit, along an ultrafilter, of their means over boxes with
`(n + 1)²` columns and `n + 1` rows. For bounded functions it exists and is invariant under translations.
-/

noncomputable section

namespace ThresholdCircuits.Geometry

open Filter Topology Finset
open scoped BigOperators

/-- The two unit vectors generate `ℤ²`. -/
theorem grid_induction {motive : ℤ × ℤ → Prop} (fst : motive (1, 0)) (snd : motive (0, 1))
    (sub : ∀ g g', motive g → motive g' → motive (g - g')) (g : ℤ × ℤ) : motive g := by
  have zero : motive (0, 0) := sub _ _ fst fst
  have row (i : ℤ) : motive (i, 0) ∧ motive (0, i) := by
    induction i using Int.induction_on with
    | zero => exact ⟨zero, zero⟩
    | succ i ih =>
      exact ⟨by simpa using sub _ _ ih.1 (sub _ _ zero fst), by simpa using sub _ _ ih.2 (sub _ _ zero snd)⟩
    | pred i ih => exact ⟨by simpa using sub _ _ ih.1 fst, by simpa using sub _ _ ih.2 snd⟩
  simpa using sub _ _ (row g.1).1 (row (-g.2)).2

/-- The number of columns of the `n`-th box. -/
def columns (n : ℕ) : ℕ := (n + 1) * (n + 1)

theorem columns_cast (n : ℕ) : (columns n : ℝ) = (n + 1) * (n + 1) := by simp [columns]

theorem columns_pos (n : ℕ) : (0 : ℝ) < columns n := by rw [columns_cast]; positivity

/-- The `n`-th box, a long, thin strip. -/
def strip (n : ℕ) : Finset (ℕ × ℕ) := range (columns n) ×ˢ range (n + 1)

theorem strip_nonempty (n : ℕ) : (strip n).Nonempty := by simp [strip, columns]

/-- The mean of `f n` over the `n`-th box tends to `a`. -/
def HasAverage (f : ℕ → ℤ × ℤ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun n => 𝔼 P ∈ strip n, f n (P.1, P.2)) (hyperfilter ℕ) (𝓝 a)

/-- The functions have a common bound. -/
def UniformlyBounded (f : ℕ → ℤ × ℤ → ℝ) : Prop := ∃ M, ∀ n P, |f n P| ≤ M

variable {f f' : ℕ → ℤ × ℤ → ℝ} {a a' : ℝ}

theorem UniformlyBounded.shift (h : UniformlyBounded f) (g : ℤ × ℤ) : UniformlyBounded fun n P => f n (P + g) :=
  h.imp fun _ h _ _ => h _ _

theorem UniformlyBounded.sq (h : UniformlyBounded f) : UniformlyBounded fun n P => f n P ^ 2 :=
  let ⟨M, h⟩ := h
  ⟨M ^ 2, fun n P => (abs_pow ..).trans_le (pow_le_pow_left₀ (abs_nonneg _) (h n P) 2)⟩

theorem abs_sum_le_card_mul {ι : Type} {s : Finset ι} {f : ι → ℝ} {M : ℝ} (h : ∀ i ∈ s, |f i| ≤ M) :
    |∑ i ∈ s, f i| ≤ #s * M :=
  (abs_sum_le_sum_abs ..).trans (by simpa using sum_le_sum h)

theorem UniformlyBounded.exists_average (h : UniformlyBounded f) : ∃ a, HasAverage f a := by
  obtain ⟨M, h⟩ := h
  exact ((isCompact_Icc (a := -M) (b := M)).exists_tendsto_ultrafilter _ <| .of_forall fun n =>
    abs_le.1 ((abs_expect_le ..).trans (expect_le (strip_nonempty n) fun _ _ => h _ _))).imp fun _ => And.right

/-- The root mean square exists. -/
theorem UniformlyBounded.exists_rootMeanSquare (h : UniformlyBounded f) :
    ∃ a, 0 ≤ a ∧ HasAverage (fun n P => f n P ^ 2) (a ^ 2) := by
  obtain ⟨a, ha⟩ := h.sq.exists_average
  exact ⟨√a, a.sqrt_nonneg, by rwa [Real.sq_sqrt (ge_of_tendsto' ha fun n => expect_nonneg fun _ _ => sq_nonneg _)]⟩

/-- It is enough that the sum over the box is right up to the contribution of a few rows. -/
theorem hasAverage_of_sum (M : ℝ)
    (h : ∀ n, |∑ i ∈ range (columns n), ∑ k ∈ range (n + 1), (f n (i, k) - a)| ≤ columns n * M) :
    HasAverage f a := by
  refine Tendsto.mono_left (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat M).comp (tendsto_add_atTop_nat 1)))) Nat.hyperfilter_le_atTop
  have pos : (0 : ℝ) < columns n * (n + 1) := mul_pos (columns_pos n) n.cast_add_one_pos
  have card : (#(strip n) : ℝ) = columns n * (n + 1) := by simp [strip]
  rw [Real.dist_eq, expect_eq_sum_div_card, card, div_sub' pos.ne', abs_div, abs_of_pos pos, Function.comp,
    Nat.cast_succ, ← mul_div_mul_left M _ (columns_pos n).ne', strip, sum_product]
  exact div_le_div_of_nonneg_right (by simpa [sum_sub_distrib, mul_assoc] using h n) pos.le

namespace HasAverage

theorem add (h : HasAverage f a) (h' : HasAverage f' a') : HasAverage (fun n P => f n P + f' n P) (a + a') := by
  simpa only [HasAverage, expect_add_distrib] using Tendsto.add h h'

theorem const_mul (h : HasAverage f a) (c : ℝ) : HasAverage (fun n P => c * f n P) (c * a) := by
  simpa only [HasAverage, mul_expect] using Tendsto.const_mul c h

theorem le (h : HasAverage f a) (h' : HasAverage f' a')
    (le : ∀ᶠ n in atTop, ∀ i < columns n, ∀ k : ℕ, f n (i, k) ≤ f' n (i, k)) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| (le.filter_mono Nat.hyperfilter_le_atTop).mono fun _ le =>
    expect_le_expect fun P hP => le _ (mem_range.1 (mem_product.1 hP).1) P.2

theorem unique (h : HasAverage f a) (h' : HasAverage f' a') (eq : ∀ n P, f n P = f' n P) : a = a' :=
  (h.le h' (.of_forall fun _ _ _ _ => (eq _ _).le)).antisymm (h'.le h (.of_forall fun _ _ _ _ => (eq _ _).ge))

theorem shift (h : HasAverage f a) (bounded : UniformlyBounded f) (g : ℤ × ℤ) :
    HasAverage (fun n P => f n (P + g)) a := by
  suffices HasAverage (fun n P => f n (P + g) - f n P) 0 by simpa using this.add h
  clear h
  have telescope (u : ℕ → ℝ) {M : ℝ} (h : ∀ i, |u i| ≤ M) (m : ℕ) : |∑ i ∈ range m, (u (i + 1) - u i)| ≤ M + M := by
    rw [sum_range_sub]
    exact (abs_sub _ _).trans (add_le_add (h _) (h _))
  induction g using grid_induction generalizing f with
  | fst =>
    obtain ⟨M, h⟩ := bounded
    refine hasAverage_of_sum (M + M) fun n => ?_
    rw [sum_comm]
    refine (abs_sum_le_card_mul (M := M + M) fun k _ => ?_).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · simpa only [Prod.mk_add_mk, add_zero, sub_zero, Nat.cast_succ] using
        telescope (fun i => f n (i, k)) (fun _ => h _ _) _
    · exact Nat.cast_le.2 ((card_range _).trans_le (Nat.le_mul_self _))
    · linarith [(abs_nonneg _).trans (h 0 0)]
  | snd =>
    obtain ⟨M, h⟩ := bounded
    refine hasAverage_of_sum (M + M) fun n => (abs_sum_le_card_mul (M := M + M) fun i _ => ?_).trans (by simp)
    simpa only [Prod.mk_add_mk, add_zero, sub_zero, Nat.cast_succ] using
      telescope (fun k => f n (i, k)) (fun _ => h _ _) _
  | sub g g' hg hg' =>
    simpa [add_add_sub_cancel] using (hg bounded).add ((hg' (bounded.shift (g - g'))).const_mul (-1))

end HasAverage

end ThresholdCircuits.Geometry
