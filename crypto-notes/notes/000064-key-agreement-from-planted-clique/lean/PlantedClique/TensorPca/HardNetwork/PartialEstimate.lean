import PlantedClique.TensorPca.HardNetwork.Average
import PlantedClique.TensorPca.HardNetwork.Closing
import PlantedClique.TensorPca.HardNetwork.Estimate

/-!
# Estimating the partial contractions (Step 2 of Lemma 14.10)

If no network is hard, then small tests estimate the average of all partial contractions. Such a test draws one open
network at random, closes it, and calls the estimator of the closed network. So it has only one gate more than that
estimator, however many networks there are.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Complexity Filter Finset OpenNetwork

variable {h m Z : ℕ}

/-- The signs on the new node are independent of those on the old ones. -/
theorem signs_adjoin (t μ : Triple m → ℝ) :
    signs (adjoin t fun _ : Node h => μ) = (onNodes h μ).bind fun z => (signs t).map (adjoin · z) := by
  let place (q : Fin (2 * h + 2) × Triple m) : Node h × Triple m ⊕ Triple m :=
    (label h q.1).elim (.inr q.2) fun u => .inl (u, q.2)
  have distinct : Function.Injective place := fun q q' same => by
    rw [Prod.ext_iff, ← (label h).injective.eq_iff]
    cases first : label h q.1 <;> cases second : label h q'.1 <;> simp_all [place]
  have read {α : Type} (t : Triple m → α) (z : Node h → Triple m → α) :
      adjoin t z = fun q => Sum.elim (fun p => z p.1 p.2) t (place q) :=
    funext fun q => by simp only [adjoin, place]; cases label h q.1 <;> rfl
  simp only [read]
  rw [← signs_map_comp _ distinct, signs, Law.pi_sumElim, Law.pi_uncurry]
  rfl

theorem sgn_adjoin (y : Triple m → Bool) (z : Node h → Triple m → Bool) :
    (fun q => sgn (adjoin y z q)) = adjoin (fun c => sgn (y c)) fun u c => sgn (z u c) :=
  funext fun q => by unfold adjoin; cases label h q.1 <;> rfl

theorem abs_sum_passOn_mul_le (x : Fin m) (y : Triple m → Bool) : |∑ c, passOn x c * sgn (y c)| ≤ (m : ℝ) ^ 3 :=
  (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_card_nsmul _ _ 1 fun c _ => by unfold passOn; split_ifs <;> simp).trans (by simp)

variable (g : OpenNetwork h → (Fin (2 * h + 2) × Triple m → Bool) → ℝ)

/-- The test for the coordinate `x`. Choose a network at random, close it, and call its estimator `g` with uniform signs
on the new node. Weight the result by the inner product of these signs with `passOn x`. -/
def partialTest (x : Fin m) (z : Node h → Triple m → Bool) : ℝ :=
  (unif (OpenNetwork h)).ex fun H => (unif (Triple m → Bool)).ex fun y =>
    (∑ c, passOn x c * sgn (y c)) / m ^ 3 * g H (adjoin y z)

/-- The choices are only coins, and the weight costs one gate. -/
theorem tossable_partialTest (small : ∀ H, Tossable Z (g H)) (x : Fin m) : Tossable (Z + 1) (partialTest g x) := by
  refine .mix _ fun H => .mix _ fun y => ((small H).rewire (wires := adjoin y) (.pi fun q => ?_)).const_mul ?_
  · unfold adjoin
    cases label h q.1 <;> simp only [Option.elim] <;> fun_prop
  · rw [abs_div, abs_pow, Nat.abs_cast]
    exact div_le_one_of_le₀ (abs_sum_passOn_mul_le x y) (by positivity)

/-- The error of `c g` as an estimate of the contraction, on average over the closed networks. -/
def closedError (c : ℝ) (z : Fin (2 * h + 2) × Triple m → Bool) : ℝ :=
  (unif (OpenNetwork h)).ex fun H => |c * g H z - H.close.contraction fun q => sgn (z q)|

/-- The new test inherits the accuracy of the estimators, up to a factor `m³`. -/
theorem abs_partialTest_sub_le (c : ℝ) (x : Fin m) (z : Node h → Triple m → Bool) :
    |c * m ^ 3 * partialTest g x z - average z x / threshold m ^ (2 * h + 2)|
      ≤ m ^ 3 * (unif (Triple m → Bool)).ex fun y => closedError g c (adjoin y z) := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 x.pos
  simp only [partialTest, average, closedError, ← Law.ex_const_mul, ← Law.ex_div_const, sgn_adjoin]
  rw [(unif (Triple m → Bool)).ex_comm]
  refine Law.abs_ex_sub_le _ fun H => ?_
  rw [← contraction_passOn, ← ex_mul_contraction_adjoin]
  refine Law.abs_ex_sub_le _ fun y =>
    le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (abs_sum_passOn_mul_le x y) (abs_nonneg _))
  rw [← abs_mul]
  exact congrArg _ (by field_simp)

/-- The error of `c f` as an estimate of the normalized average, summed over the coordinates. -/
def averageError (f : Fin m → (Node h → Triple m → Bool) → ℝ) (c : ℝ) (z : Node h → Triple m → Bool) : ℝ :=
  ∑ x, |c * f x z - (threshold m ^ (2 * h + 1))⁻¹ * average z x|

/-- Normalizing and summing over the coordinates costs another factor `m²`. -/
theorem averageError_partialTest_le [NeZero m] (c : ℝ) (z : Node h → Triple m → Bool) :
    averageError (partialTest g) (threshold m * (c * m ^ 3)) z
      ≤ m ^ 5 * (unif (Triple m → Bool)).ex fun y => closedError g c (adjoin y z) := by
  have pos := threshold_pos m
  calc _ = ∑ x, threshold m * |c * m ^ 3 * partialTest g x z - average z x / threshold m ^ (2 * h + 2)| :=
        sum_congr rfl fun x _ => by
          rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, pow_succ _ (2 * h + 1)]
          exact congrArg _ (by field_simp)
    _ ≤ _ := sum_le_sum fun x _ =>
        mul_le_mul (threshold_le m) (abs_partialTest_sub_le g c x z) (abs_nonneg _) m.cast_nonneg
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The strength `τ` on the old nodes, and no spike on the new one. -/
def onOldNodes (h : ℕ) (τ : ℝ) (u : Fin (2 * h + 2)) : ℝ := (label h u).elim 0 fun _ => τ

/-- So the new tests are accurate on spiked tensors, if every estimator is accurate on them with uniform signs on the
new node. -/
theorem flatMeanLE_averageError [NeZero m] {c τ ε : ℝ} (accurate : ∀ H,
    ((spikedSigns m (onOldNodes h τ)).ex fun z => |c * g H z - H.close.contraction fun q => sgn (z q)|) ≤ ε) :
    FlatMeanLE (m ^ 5 * ε) fun v =>
      (onNodes h (spike τ v)).ex (averageError (partialTest g) (threshold m * (c * m ^ 3))) := by
  have means (v : Fin m → ℝ) : nodeSpikes (onOldNodes h τ) v = adjoin (fun _ => 0) fun _ : Node h => spike τ v :=
    funext fun q => by simp only [nodeSpikes, adjoin, onOldNodes]; cases label h q.1 <;> simp [spike]
  have closed : (spikedSigns m (onOldNodes h τ)).ex (closedError g c) ≤ ε :=
    (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ accurate)
  refine (flatMeanLE_spikedSigns (onOldNodes h τ) (φ := fun z => m ^ 5 * closedError g c z) fun _ =>
    mul_nonneg (by positivity) (Law.ex_nonneg _ _ fun _ => abs_nonneg _)).mono (fun v _ => ?_)
      (by rw [Law.ex_const_mul]; gcongr)
  rw [means, signs_adjoin, signs_zero]
  exact Law.ex_mono _ fun z => (averageError_partialTest_le g _ z).trans_eq (Law.ex_const_mul _ _ _).symm

/-- **Step 2.** If no network is hard, then small tests estimate the average of all partial contractions. -/
theorem exists_average_estimator (odd : HardAtOddOrders) (h C : ℕ) : ∀ᶠ m : ℕ in atTop,
    (∀ H : Network (2 * h + 2), ¬H.HardOnSigns m (m ^ C)) → ∀ τ : ℝ, |τ| ≤ threshold m →
    ∃ (f : Fin m → (Node h → Triple m → Bool) → ℝ) (c : ℝ), (∀ x, Tossable (m ^ (C + 1) + 1) (f x)) ∧
      0 ≤ c ∧ c ≤ m ^ (C + 6) ∧ FlatMeanLE (1 / m) fun v => (onNodes h (spike τ v)).ex (averageError f c) := by
  filter_upwards [eventually_all.2 fun H : OpenNetwork h => exists_contraction_estimator odd H.close C 6,
    eventually_gt_atTop 0] with m estimators large easy τ weak
  have : NeZero m := ⟨large.ne'⟩
  have pos := threshold_pos m
  have weaker (u) : |onOldNodes h τ u| ≤ threshold m := by
    unfold onOldNodes
    cases label h u
    exacts [abs_zero.trans_le pos.le, weak]
  -- By Step 1, each closed network has an estimator whose error is `1 / m⁶`.
  choose g small accurate using fun H => estimators H (easy _)
  exact ⟨partialTest g, threshold m * (m ^ (C + 2) * m ^ 3), tossable_partialTest g small, by positivity,
    (mul_le_mul_of_nonneg_right (threshold_le m) (by positivity)).trans_eq (by ring),
    (flatMeanLE_averageError g fun H => accurate H _ weaker).mono (fun _ _ => le_rfl) (le_of_eq (by field_simp))⟩

end PlantedClique.Pca.HardNetwork
