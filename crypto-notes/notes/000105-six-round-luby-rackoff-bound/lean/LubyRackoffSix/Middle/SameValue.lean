import LubyRackoffSix.Middle.CountingChains

/-!
# Chains whose ties add up to the new equation (Section 6.4, case (d))

These are the chains to worry about, since they reach the cluster of `j` without any further luck. The value of a chain is
the value of one of its `l`-collisions, multiplied on both sides by elements that depend only on the others. So the values
of chains are as well spread as the values of `l`-collisions, and by the rearrangement inequality two chains agree no more often
than two `l`-collisions do.
-/

noncomputable section
namespace LubyRackoffSix.Words
open Finset

variable {G H ι : Type} [Fintype ι] [Group G] (w : Words ι G H)

/-- The sum of `ψ` over the values of all `l`-collisions. -/
def overCollisions (ψ : G → ℝ) : ℝ := ∑ i, ∑ v, 𝟙[w.l i = w.l v] * ψ (w.a v * (w.a i)⁻¹ * w.r i)

/-- The number of pairs of `l`-collisions with the same value whose first entries are `t` and `j`. -/
def coincidences (t j : ι) : ℝ := w.overClass (fun y => w.overClass (fun y' => 𝟙[y.2 = y'.2]) (j, w.r j)) (t, w.r t)

/-- The paper's `‖μ‖²`: the number of all such pairs. -/
def energy : ℝ := ∑ t, ∑ j, w.coincidences t j

theorem forcedCollisions_eq : forcedCollisions w.a w.l w.r = ∑ t, ∑ j, 𝟙[w.r t ≠ w.r j] * w.coincidences t j := by
  simp only [forcedCollisions, coincidences, overClass, slide, mul_sum, ind_and]
  refine sum_congr rfl fun t _ => sum_comm.trans ?_
  congr! 3
  ring

/-- Distinct `l`-collisions with the same first entry have distinct values. -/
theorem coincidences_le (t j : ι) : w.coincidences t j ≤ classSize w.l t := by
  refine sum_le_sum fun v _ => mul_le_of_le_one_right (ind_nonneg _) ?_
  simp only [overClass, ← ind_and]
  exact sum_ind_le_one fun u u' h h' => w.inputs.eq (by simpa [slide] using h.2.symm.trans h'.2) (h.1.symm.trans h'.1)

/-- `‖μ‖² ≤ zN + W + C`. -/
theorem energy_le : w.energy ≤ ∑ i, classSize w.l i + relatedness w.l w.r + forcedCollisions w.a w.l w.r := by
  rw [forcedCollisions_eq, ← sum_congr rfl fun t _ => sum_ind_eq_mul' t (classSize w.l)]
  simp only [relatedness, ← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun j _ => ?_
  by_cases same : t = j
  · simpa [same] using w.coincidences_le j j
  by_cases related : w.r t = w.r j
  · simpa [same, related] using (w.coincidences_le t j).trans ((le_self_pow₀ (one_le_classSize _ _) two_ne_zero).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := 2) (one_le_classSize w.l j))))
  · simp [same, related]

variable [Fintype G]

/-- Translating the values of one of the two `l`-collisions cannot make them agree more often. -/
theorem overCollisions_translate_le (c c' : G) :
    (w.overCollisions fun x => w.overCollisions fun y => 𝟙[c * x * c' = y]) ≤ w.energy := by
  let μ x := w.overCollisions fun y => 𝟙[x = y]
  have byValue ψ : w.overCollisions ψ = ∑ x, μ x * ψ x := by
    simp only [μ, overCollisions, sum_mul, sum_comm (γ := G), mul_assoc, ← mul_sum, sum_ind_eq_mul]
  have energy : w.energy = ∑ x, μ x * μ x := by
    rw [← byValue]
    simp only [energy, coincidences, μ, overCollisions, overClass, slide, mul_sum]
    exact sum_congr rfl fun t _ => sum_comm
  rw [byValue fun x => μ (c * x * c'), energy]
  exact (monovary_self μ).sum_mul_comp_perm_le_sum_mul (σ := (Equiv.mulLeft c).trans (Equiv.mulRight c'))

variable (N : ℕ) (K : Finset StepType) in
/-- The weighted sum of `ψ` over the values of the chains from `t`. -/
def overValues (t : ι) (ψ : G → ℝ) : ℝ := w.overChains N K (t, w.r t) (w.overClass fun y => ψ y.2)

variable {w} {N : ℕ} {K K' : Finset StepType} {t j : ι} {ψ : G → ℝ}

theorem overValues_const_mul (c : ℝ) : (w.overValues N K t fun x => c * ψ x) = c * w.overValues N K t ψ := by
  simp only [overValues, overChains, overClass, mul_sum, mul_left_comm]

theorem overValues_sum (ψ : ι → G → ℝ) : (w.overValues N K t fun x => ∑ i, ψ i x) = ∑ i, w.overValues N K t (ψ i) := by
  simp only [overValues, ← overChains_sum]
  exact congrArg _ (funext fun y => by simp only [overClass, mul_sum]; exact sum_comm)

variable (sparse : 3 * w.density N < 1)
include sparse

/-- **Values of chains are as well spread as values of collisions.** A last step of type `Y` multiplies by the value of a
fresh collision, and a last jump only translates the value. -/
theorem sum_overValues_le (nonneg : ∀ x, 0 ≤ ψ x) {B : ℝ} (spread : ∀ c c', (w.overCollisions fun x => ψ (c * x * c')) ≤ B) :
    ∑ t, w.overValues N K t ψ ≤ w.gain N K * B := by
  -- It is enough to bound the largest left translate of `ψ`, for which splitting off the last step gives a closed inequality.
  let total c := ∑ t, w.overValues N K t fun x => ψ (c * x)
  obtain ⟨c, -, worst⟩ := exists_max_image univ total univ_nonempty
  refine le_trans (by simpa [total] using worst 1 (mem_univ _)) (?_ : total c ≤ _)
  obtain done | large := le_total (total c) (w.gain N K * B)
  · exact done
  have B0 : 0 ≤ B := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (nonneg _)).trans (spread 1 1)
  let φ := w.overClass fun y => ψ (c * y.2)
  have lastStep σ : ∑ t, w.overChains N K (t, w.r t) (w.overClass fun y => ∑ i, φ (w.arrive y i σ)) ≤
      (∑ i, classSize w.l i) * total c := by
    cases σ with
    | none =>
      have tie y : ∑ i, φ (w.arrive y i none) ≤ B := by
        simpa [φ, overClass, overCollisions, slide, arrive, mul_assoc] using spread c ((w.r y.1)⁻¹ * y.2)
      calc _ ≤ ∑ t, w.overChains N K (t, w.r t) fun y => classSize w.l y.1 * B :=
            sum_le_sum fun t _ => overChains_mono fun y =>
              (sum_le_sum fun _ _ => ind_mul_le_ind_mul fun _ => tie _).trans (sum_mul _ _ _).ge
        _ ≤ w.gain N K * ∑ i, classSize w.l i * B :=
            sum_overChains_query_le sparse fun i => mul_nonneg (classSize_nonneg w.l i) B0
        _ ≤ _ := by
            rw [← sum_mul, mul_left_comm]
            exact mul_le_mul_of_nonneg_left large (sum_nonneg fun _ _ => classSize_nonneg _ _)
    | some ε =>
      calc _ = ∑ t, w.overValues N K t fun x => ∑ i, ∑ v, 𝟙[w.l i = w.l v] * ψ (c * (w.a v * (w.a i)⁻¹) * x) := by
            simp [overValues, φ, overClass.eq_1, slide, arrive, mul_assoc]
        _ = ∑ i, ∑ v, 𝟙[w.l i = w.l v] * total (c * (w.a v * (w.a i)⁻¹)) := by
            simp only [overValues_sum, overValues_const_mul, total, mul_sum]
            exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
        _ ≤ _ := by
            simp only [classSize, sum_mul]
            exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => ind_mul_le_ind_mul fun _ => worst _ (mem_univ _)
  refine le_gain_mul K sparse ((sum_le_sum fun t _ => overChains_le (φ := φ) fun _ =>
    sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (nonneg _)).trans ?_)
  rw [sum_add_distrib, ← sum_div, sum_comm]
  refine add_le_add (by simpa [φ, overClass, overCollisions, slide] using spread c 1)
    ((div_le_div_of_nonneg_right (sum_le_sum fun σ _ => lastStep σ) (Nat.cast_nonneg _)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, density]
  ring

/-- The weight of the pairs of chains with equal values. -/
theorem sum_equal_values_le :
    ∑ t, ∑ j, (w.overValues N K t fun x => w.overValues N K' j fun y => 𝟙[x = y]) ≤ w.gain N K * (w.gain N K' * w.energy) := by
  simp only [← overValues_sum]
  refine sum_overValues_le sparse (fun x => by unfold overValues overChains overClass; positivity) fun c c' => ?_
  calc _ = ∑ j, w.overValues N K' j fun y => w.overCollisions fun x => 𝟙[c * x * c' = y] := by
        simp only [overCollisions, overValues_sum, overValues_const_mul]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun v _ => mul_sum _ _ _
    _ ≤ _ := by
        refine sum_overValues_le sparse (fun _ => by unfold overCollisions; positivity) fun d d' => ?_
        have solve x y : c * x * c' = d * y * d' ↔ c⁻¹ * d * y * (d' * c'⁻¹) = x := by
          rw [← eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq, eq_comm]
          simp only [mul_assoc]
        simpa only [overCollisions, solve] using w.overCollisions_translate_le (c⁻¹ * d) (d' * c'⁻¹)

/-- **Case (d).** Since `r t ≠ r j`, the witnesses without steps are counted by `C`. -/
theorem sum_weight_sameValue_le :
    ∑ t, ∑ j, 𝟙[w.r t ≠ w.r j] * weight N (w.paths t j .sameValue) ≤
      forcedCollisions w.a w.l w.r + (w.gain N (allowedTypes false) * w.gain N (allowedTypes true) - 1) * w.energy := by
  let all t j := w.overValues N (allowedTypes false) t fun x => w.overValues N (allowedTypes true) j fun y => 𝟙[x = y]
  have upper t j : weight N (w.paths t j .sameValue) ≤ all t j := by
    simp only [all, overValues, paths, twoChains]
    exact weight_reaching_le fun x => weight_reaching_le fun y => (weight_no_steps (x.2 = y.2)).le
  have noSteps {K t} {ψ : G → ℝ} (nonneg : ∀ x, 0 ≤ ψ x) :
      0 ≤ w.overClass (fun y => ψ y.2) (t, w.r t) ∧ w.overClass (fun y => ψ y.2) (t, w.r t) ≤ w.overValues N K t ψ :=
    have h y : 0 ≤ w.overClass (fun y => ψ y.2) y := sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (nonneg _)
    ⟨h _, le_overChains h⟩
  have lower t j : w.coincidences t j ≤ all t j :=
    have inner x := noSteps (K := allowedTypes true) (t := j) fun y => ind_nonneg (x = y)
    (sum_le_sum fun _ _ => ind_mul_le_ind_mul fun _ => (inner _).2).trans (noSteps fun x => (inner x).1.trans (inner x).2).2
  calc _ ≤ ∑ t, ∑ j, (𝟙[w.r t ≠ w.r j] * w.coincidences t j + (all t j - w.coincidences t j)) :=
        sum_le_sum fun t _ => sum_le_sum fun j _ => by by_cases h : w.r t = w.r j <;> simp [h, upper, lower]
    _ = forcedCollisions w.a w.l w.r + (∑ t, ∑ j, all t j - w.energy) := by
        simp only [sum_add_distrib, sum_sub_distrib, forcedCollisions_eq, energy]
    _ ≤ _ := by linarith [show ∑ t, ∑ j, all t j ≤ _ from sum_equal_values_le sparse]

end LubyRackoffSix.Words
