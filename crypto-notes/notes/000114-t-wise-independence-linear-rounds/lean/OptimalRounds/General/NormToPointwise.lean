import OptimalRounds.General.Transition

/-!
# From norms to pointwise closeness (Lemma 7.4)

The difference `Pr[E x = y] - p₀` is one entry of the bias of the outputs, so it is at most the norm of `E`. If the
cipher begins and ends with a key, each of those keys spreads a single tuple over `N` of them, which gains a factor `N`.
-/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence
open scoped RealInnerProductSpace

variable {V : Type} [Fintype V] {n t r : ℕ} {c s : ℝ} {x y : Fin t → V}

omit [Fintype V] in
theorem pointMass_distinct (hx : Injective x) (y : Fin t → V) (hy : ¬Injective y) : pointMass x y = 0 := by
  classical rw [pointMass_apply, ite_eq_right (by rintro rfl; exact hy hx)]

theorem two_rpow_le_p₀ (card : Fintype.card V = 2 ^ n) (ht : t ≤ Fintype.card V) :
    (2 : ℝ) ^ (-(n * t) : ℝ) ≤ p₀ V t := by
  refine le_trans (le_of_eq ?_) (inv_pow_le_p₀ ht)
  rw [card, Real.rpow_neg zero_le_two, ← Nat.cast_mul, Real.rpow_natCast, pow_mul, one_div, Nat.cast_pow,
    Nat.cast_ofNat]

theorem abs_sends_sub_le {E : Law (V → V)} (hE : IsRandomPerm E) (shrinks : ShrinksBias E t c) (hc : 0 ≤ c)
    (hx : Injective x) (hy : Injective y) : |sends E x y - p₀ V t| ≤ c := by
  classical
  have ht := le_card_of_injective hx
  set f := bias (pointMass x)
  have uniform (z : Fin t → V) : uniformTuple V t z * sends E z y = p₀ V t * sends E z y := by
    by_cases hz : Injective z
    · rw [uniformTuple_apply, ite_eq_left hz]
    · rw [hE.sends_eq_zero (by tauto), mul_zero, mul_zero]
  have entry : transition E (fun z => f z) y = sends E x y - p₀ V t := by
    simp [f, bias, transition, sub_mul, sum_sub_distrib, uniform, ← mul_sum, hE.sum_sends_left, pointMass_apply]
  calc |sends E x y - p₀ V t|
    _ ≤ √(∑ y, transition E (fun z => f z) y ^ 2) :=
      entry ▸ Real.abs_le_sqrt (single_le_sum (fun y _ => sq_nonneg (transition E (fun z => f z) y)) (mem_univ y))
    _ ≤ c * √(∑ z, f z ^ 2) := shrinks _ (bias_mem ht (pointMass_distinct hx))
    _ ≤ c := by
      rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg f)]
      exact mul_le_of_le_one_right hc ((norm_bias_le ht (pointMass_distinct hx)).trans_eq (norm_pointMass x))

/-- **Lemma 7.4(a).** Norm `2 ^ (-(n t + s))` gives relative error `2 ^ (-s)`. -/
theorem pointwise_of_norm {E : Law (V → V)} (hE : IsRandomPerm E) (card : Fintype.card V = 2 ^ n)
    (shrinks : ShrinksBias E t c) (hc : 0 ≤ c) (small : c ≤ 2 ^ (-(n * t + s))) : PointwiseClose E t (2 ^ (-s)) := by
  refine pointwiseClose_iff.2 fun x y hx hy => ((abs_sends_sub_le hE shrinks hc hx hy).trans small).trans ?_
  rw [neg_add_rev, Real.rpow_add two_pos]
  gcongr
  exact two_rpow_le_p₀ card (le_card_of_injective hx)

theorem shrinksBias_mono {E : Law (V → V)} {c' : ℝ} (h : ShrinksBias E t c) (le : c ≤ c') : ShrinksBias E t c' :=
  fun f hf => (h f hf).trans (by gcongr)

variable [AddCommGroup V] {R : Perm V}

/-- A key spreads one tuple evenly over its `N` translates. -/
theorem sq_norm_keyAverage_pointMass (ht : 0 < t) (x : Fin t → V) :
    ‖keyAverage V t (pointMass x)‖ ^ 2 = 1 / Fintype.card V := by
  classical
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [← (OrthRep.isProjection _ _).inner_self, inner_pointMass, keyAverage_apply, ex_unif]
  simp [tuples_apply, pointMass_apply, funext_iff, Equiv.symm_apply_eq, filter_eq']

theorem abs_sends_iterated_sub_le (ht : 0 < t) (shrinks : ShrinksBias (iterated R r) t c) (hc : 0 ≤ c)
    (hx : Injective x) (hy : Injective y) : |sends (iterated R r) x y - p₀ V t| ≤ c / Fintype.card V := by
  classical
  have few := le_card_of_injective hx
  have distinct := cipherOp_distinct R 0 (pointMass_distinct hx)
  have length (z : Fin t → V) : ‖keyAverage V t (pointMass z)‖ = √(1 / Fintype.card V) := by
    rw [← sq_norm_keyAverage_pointMass ht z, Real.sqrt_sq (norm_nonneg _)]
  have entry : sends (iterated R r) x y - p₀ V t =
      ⟪keyAverage V t (pointMass y), cipherOp t R r (bias (keyAverage V t (pointMass x)))⟫ := by
    rw [(OrthRep.isProjection _ _).isSymmetric, keyAverage_cipherOp, inner_pointMass, cipherOp_bias,
      cipherOp_keyAverage, bias, sum_cipherOp, sum_pointMass, sends_iterated]
    simp [uniformTuple_apply, hy]
  calc |sends (iterated R r) x y - p₀ V t|
    _ ≤ ‖keyAverage V t (pointMass y)‖ * ‖cipherOp t R r (bias (keyAverage V t (pointMass x)))‖ :=
      entry ▸ abs_real_inner_le_norm _ _
    _ ≤ ‖keyAverage V t (pointMass y)‖ * (c * ‖keyAverage V t (pointMass x)‖) := by
      gcongr
      exact ((shrinksBias_iterated_iff R r).1 shrinks _ (bias_mem few distinct)).trans
        (mul_le_mul_of_nonneg_left (norm_bias_le few distinct) hc)
    _ = c / Fintype.card V := by
      rw [length, length, mul_left_comm, Real.mul_self_sqrt (by positivity), mul_one_div]

/-- **Lemma 7.4(b).** With a key at each end, norm `2 ^ (-(n (t - 1) + s))` is enough. -/
theorem pointwise_of_norm_iterated (card : Fintype.card V = 2 ^ n) (ht : 0 < t)
    (shrinks : ShrinksBias (iterated R r) t c) (hc : 0 ≤ c) (small : c ≤ 2 ^ (-(n * (t - 1) + s))) :
    PointwiseClose (iterated R r) t (2 ^ (-s)) := by
  refine pointwiseClose_iff.2 fun x y hx hy => (abs_sends_iterated_sub_le ht shrinks hc hx hy).trans ?_
  calc c / Fintype.card V
    _ ≤ 2 ^ (-(n * (t - 1) + s)) / 2 ^ (n : ℝ) := by
      rw [card, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      gcongr
    _ = 2 ^ (-s) * 2 ^ (-(n * t) : ℝ) := by
      rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
      ring_nf
    _ ≤ 2 ^ (-s) * p₀ V t := by
      gcongr
      exact two_rpow_le_p₀ card (le_card_of_injective hx)

/-- Norms multiply: if `block` rounds have norm `c`, then `k` times as many have norm `c ^ k`. -/
theorem shrinksBias_repeat {block k : ℕ} (shrinks : ShrinksBias (iterated R block) t c) (hc : 0 ≤ c)
    (enough : block * k ≤ r) : ShrinksBias (iterated R r) t (c ^ k) := by
  rw [shrinksBias_iterated_iff] at shrinks ⊢
  refine fun f hf => (norm_cipherOp_anti R enough f).trans ?_
  clear enough
  induction k with
  | zero => simpa using norm_cipherOp_le R 0 f
  | succ k ih =>
    rw [Nat.mul_succ, cipherOp_add, pow_succ', mul_assoc]
    exact (shrinks _ (cipherOp_mem_biases _ _ hf)).trans (by gcongr)

end OptimalRounds
