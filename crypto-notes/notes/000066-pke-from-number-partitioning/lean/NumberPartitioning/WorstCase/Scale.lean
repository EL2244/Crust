import NumberPartitioning.WorstCase.Seminorms
import Shared.LinearAlgebra.VectorNorm
import Shared.Probability.LeftoverHash

/-!
# Step 1: a scale of slow growth

Let `ν t` be the distribution of a sum of `t` differences of random entries of the list, and `P t` the probability that this
sum is zero, so that `1 / P t` stands for the number of likely sums. It cannot exceed the size of the group, so it cannot
grow fast at every scale.

The paper's seminorm, with `‖y‖² = 2 (1 - ν t y / P t)`, is the Euclidean distance by which a shift by `y` moves the
distribution of a sum of `t` entries. Seen this way it needs no Fourier transform, and a second use of the pigeonhole
principle takes the place of log-convexity.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset Matrix

variable {G ι : Type} [AddCommGroup G] [Finite ι] [Nonempty ι]

/-- A sequence that loses a factor of at most `θ ^ n` in `n` steps loses at most `θ` in one of them. -/
theorem exists_slow_step (f : ℕ → ℝ) {θ : ℝ} {n : ℕ} (hθ : 0 < θ) (hn : 0 < n) (total : θ ^ n * f 0 ≤ f n) :
    ∃ i < n, θ * f i ≤ f (i + 1) := by
  by_contra! fast
  exact total.not_gt (lt_geom hθ.le hn fast)

/-! ## Sums of differences -/

/-- The distribution of the difference of two independent draws. -/
def difference (σ : Law G) : Law G := σ.bind fun x => σ.map fun x' => x - x'

theorem mass_difference (σ : Law G) (y : G) : (difference σ).mass y = σ.ex fun x => σ.mass (x - y) :=
  σ.ex_congr fun x => σ.pr_congr fun x' =>
    ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h]; exact sub_sub_cancel _ _⟩

theorem mass_difference_zero (σ : Law G) : (difference σ).mass 0 = σ.collision := by
  simp only [mass_difference, sub_zero]; rfl

/-- The sum of `u` differences `A i - A i'`, whose indices are listed in `I`. -/
def signedSum (A : ι → G) {u : ℕ} (I : Fin u ⊕ Fin u → ι) : G := ∑ j, A (I (.inl j)) - ∑ j, A (I (.inr j))

/-- The distribution `ν u` of such a sum with uniform indices. -/
def signedSums (A : ι → G) (u : ℕ) : Law G := law (signedSum A (u := u))

/-- The distribution of a sum of `u` uniform entries. -/
def plainSums (A : ι → G) (u : ℕ) : Law G := law fun I : Fin u → ι => ∑ j, A (I j)

theorem signedSums_eq (A : ι → G) (u : ℕ) : signedSums A u = difference (plainSums A u) := by
  rw [signedSums, law, unif_fun, Law.iid, Law.pi_sumElim, plainSums, law, unif_fun]
  rfl

theorem plainSums_add (A : ι → G) (u t : ℕ) :
    plainSums A (u + t) = (plainSums A u).bind fun b => (plainSums A t).map (b + ·) := by
  have split : Function.Bijective fun I : (Fin u → ι) × (Fin t → ι) => Fin.append I.1 I.2 :=
    (Fin.appendEquiv u t).bijective
  rw [plainSums, ← law_comp (law_bijective split), law_prod]
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rfl

theorem signedSums_add (A : ι → G) (u t : ℕ) :
    (signedSums A (u + t)).mass 0 = (signedSums A u).ex (signedSums A t).mass := by
  simp only [signedSums_eq, plainSums_add, difference, Law.mass_bind, Law.mass_map, Law.ex_bind, Law.ex_map, Law.pr_bind,
    Law.pr_map]
  rw [Law.ex_comm (plainSums A u) (plainSums A u)]
  refine Law.ex_congr _ fun b => (Law.ex_comm ..).trans (Law.ex_congr _ fun b' => Law.ex_congr _ fun x =>
    Law.pr_congr _ fun x' => ?_)
  rw [← sub_eq_zero (a := x - x'), show b + x - (b' + x') = x - x' - (b' - b) by abel]

/-! ## The seminorm -/

variable [Fintype G]

theorem one_le_card_mul_collision (σ : Law G) : 1 ≤ Fintype.card G * σ.collision := by
  linarith [statDist_unif_sq_le_collision σ, sq_nonneg (2 * statDist σ (unif G))]

theorem collision_pos (σ : Law G) : 0 < σ.collision :=
  pos_of_mul_pos_right (one_pos.trans_le (one_le_card_mul_collision σ)) (Nat.cast_nonneg _)

/-- How far a shift by `y` moves the vector of the probabilities of `σ`, relative to the length of this vector. -/
def shiftSeminorm (σ : Law G) : AddGroupSeminorm G where
  toFun y := l2Norm (fun x => σ.mass (x - y) - σ.mass x) / √σ.collision
  map_zero' := by simp [Pi.zero_def]
  add_le' y z := by
    rw [← add_div, ← l2Norm_comp_equiv (fun x => σ.mass (x - z) - σ.mass x) (Equiv.subRight y)]
    refine div_le_div_of_nonneg_right (le_of_eq_of_le (congrArg l2Norm (funext fun x => ?_)) (l2Norm_add_le _ _))
      (Real.sqrt_nonneg _)
    simp [sub_sub]
  neg' y := by
    rw [← l2Norm_comp_equiv _ (Equiv.subRight y), ← l2Norm_neg]
    exact congrArg (l2Norm · / _) (funext fun x => by simp)

theorem shiftSeminorm_sq (σ : Law G) (y : G) :
    shiftSeminorm σ y ^ 2 = 2 * (1 - (difference σ).mass y / (difference σ).mass 0) := by
  have shifted : ∑ x, σ.mass (x - y) ^ 2 = ∑ x, σ.mass x ^ 2 := (Equiv.subRight y).sum_comp fun x => σ.mass x ^ 2
  have expand : ∑ x, (σ.mass (x - y) - σ.mass x) ^ 2 =
      ∑ x, σ.mass (x - y) ^ 2 + ∑ x, σ.mass x ^ 2 - 2 * ∑ x, σ.mass x * σ.mass (x - y) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have pos := collision_pos σ
  change (l2Norm (fun x => σ.mass (x - y) - σ.mass x) / √σ.collision) ^ 2 = _
  rw [div_pow, Real.sq_sqrt pos.le, l2Norm_sq_real, expand, shifted, ← σ.collision_eq_sum, ← σ.ex_eq_sum_mass,
    ← mass_difference, mass_difference_zero]
  field_simp
  ring

theorem mass_difference_le (σ : Law G) (y : G) : (difference σ).mass y ≤ (difference σ).mass 0 :=
  (div_le_one (mass_difference_zero σ ▸ collision_pos σ)).1
    (by linarith [shiftSeminorm_sq σ y, sq_nonneg (shiftSeminorm σ y)])

/-- Every point of the unit ball is at least half as likely as zero, so there are few of them. -/
theorem card_unitBall_mul_le (σ : Law G) : #(unitBall (shiftSeminorm σ)) * (difference σ).mass 0 ≤ 2 := by
  have likely : ∀ y ∈ unitBall (shiftSeminorm σ), 1 / 2 * (difference σ).mass 0 ≤ (difference σ).mass y := fun y hy => by
    have : shiftSeminorm σ y ^ 2 ≤ 1 := pow_le_one₀ (apply_nonneg _ y) ((mem_unitBall _).1 hy)
    exact (le_div_iff₀ (mass_difference_zero σ ▸ collision_pos σ)).1 (by linarith [shiftSeminorm_sq σ y])
  have total := (sum_le_sum likely).trans (((difference σ).pr_mem _).ge.trans (Law.pr_le_one _ _))
  rw [sum_const, nsmul_eq_mul] at total
  linarith

/-! ## The scale -/

/-- A draw from `ν` behaves like a point near the centre of a box: for some seminorm its mean square is at most `ε`, and yet
the unit ball has at most `2 Γ` times as many points as `ν` has likely values. -/
def GrowsSlowly (ν : Law G) (Γ ε : ℝ) : Prop :=
  ∃ ℓ : AddGroupSeminorm G, #(unitBall ℓ) * ν.collision ≤ 2 * Γ ∧ (ν.ex fun b => ℓ b ^ 2) ≤ ε

/-- **Step 1.** At one of the scales `u = E ^ i`, with `i < s`, going from `u` to `E u` summands multiplies the number of
likely sums by at most `Γ = 2 ^ (m / s)`. -/
theorem exists_scale_of_slow_growth (A : ι → G) {m s E : ℕ} {Γ : ℝ} (hs : 0 < s) (hE : 0 < E) (hΓ : 0 < Γ)
    (card : Fintype.card G ≤ 2 ^ m) (growth : 2 ^ m ≤ Γ ^ s) :
    ∃ i < s, GrowsSlowly (signedSums A (E ^ i)) Γ (2 * m / E) := by
  let P (t : ℕ) : ℝ := (signedSums A t).mass 0
  have pos (t : ℕ) : 0 < P t := by simpa only [P, signedSums_eq, mass_difference_zero] using collision_pos _
  have peak (t : ℕ) (y : G) : (signedSums A t).mass y ≤ P t := by simpa only [P, signedSums_eq] using mass_difference_le _ y
  have falls {t t' : ℕ} (le : t ≤ t') : P t' ≤ P t := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' le
    exact (signedSums_add A u t).trans_le (Law.ex_le_const _ (peak t))
  -- All values of `P` lie between `2 ^ (-m)` and 1.
  have range {c : ℝ} (hc : 2 ^ m ≤ c) (t t' : ℕ) : c⁻¹ * P t ≤ P t' := by
    have least : 1 ≤ Fintype.card G * P t' := by
      simpa only [P, signedSums_eq, mass_difference_zero] using one_le_card_mul_collision _
    exact (inv_mul_le_iff₀ (lt_of_lt_of_le (by positivity) hc)).2 ((Law.mass_le_one _ _).trans
      (least.trans (mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast card) hc) (pos t').le)))
  obtain ⟨i, hi, slow⟩ := exists_slow_step (fun i => P (E ^ i)) (inv_pos.2 hΓ) hs (by rw [inv_pow]; exact range growth _ _)
  -- Among the `E` multiples `t` of `u`, there is one at which `u` more summands change almost nothing.
  obtain ⟨j, hj, steady⟩ := exists_slow_step (fun j => P (j * E ^ i)) (Real.exp_pos (-(m / E))) hE (by
    rw [← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hE.ne'), Real.exp_neg, ← Real.exp_one_pow]
    exact range (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) m) _ _)
  refine ⟨i, hi, shiftSeminorm (plainSums A (j * E ^ i)), ?_, ?_⟩
  · have ball := card_unitBall_mul_le (plainSums A (j * E ^ i))
    rw [← signedSums_eq] at ball
    have collision : (signedSums A (E ^ i)).collision ≤ Γ * P (j * E ^ i) :=
      (Law.collision_le _ (peak _)).trans ((inv_mul_le_iff₀ hΓ).1
        (slow.trans (falls (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hj.le))))
    calc _ ≤ _ * (Γ * P (j * E ^ i)) := mul_le_mul_of_nonneg_left collision (Nat.cast_nonneg _)
      _ ≤ 2 * Γ := by rw [mul_left_comm, mul_comm 2]; exact mul_le_mul_of_nonneg_left ball hΓ.le
  · have ratio : Real.exp (-(m / E)) ≤ P (E ^ i + j * E ^ i) / P (j * E ^ i) :=
      (le_div_iff₀ (pos _)).2 (by rwa [add_comm, ← Nat.succ_mul])
    simp only [shiftSeminorm_sq, ← signedSums_eq]
    rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const, Law.ex_div_const, ← signedSums_add, mul_div_assoc]
    linarith [Real.one_sub_le_exp_neg (m / E)]

end NumberPartitioning.WorstCase
