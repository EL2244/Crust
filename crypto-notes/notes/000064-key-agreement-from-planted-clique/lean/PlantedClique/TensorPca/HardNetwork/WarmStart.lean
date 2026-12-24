import PlantedClique.TensorPca.HardNetwork.PartialEstimate
import Shared.LinearAlgebra.Binomial

/-!
# A warm start (the end of Step 3 of Lemma 14.10)

An estimate of the average partial contraction has correlation about `γ ^ (2h + 1) √R / m ^ (1/4)` with the secret. Here
`γ` is the ratio of the spike to the threshold, and `R` is the number of networks. Step 4 can start from this estimate
if `γ ^ (2h + 2) √R` is a large constant. Splitting the instance among the nodes makes `γ` as small as `ε / √h`, but
there are so many networks that the product still tends to infinity with `h`.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open CliqueToHypergraph Filter Finset Matrix

variable {h m S : ℕ} {s γ τ : ℝ} {v w : Fin m → ℝ}

/-! ## Warm vectors -/

/-- Contracting a spiked tensor with `w` leaves a matrix with a spike of norm `|τ ⟨v, w⟩|`, and with noise whose norm is
seldom above `20 √m |w|`. The vector `w` is warm if the spike is a hundred times larger than that, and cold if not. -/
def Warm (τ : ℝ) (v w : Fin m → ℝ) : Prop := 2000 * √m * l2Norm w < |τ * v ⬝ᵥ w|

theorem Warm.of_smul {c : ℝ} (warm : Warm τ v (c • w)) : Warm τ v w := by
  rw [Warm, l2Norm_real_smul, dotProduct_smul, smul_eq_mul, mul_left_comm _ |c|, mul_left_comm τ, abs_mul c] at warm
  exact lt_of_mul_lt_mul_left warm (abs_nonneg c)

/-- Let `w` estimate a vector `a` whose component along the secret should be `b`. This adds up the three things that can
go wrong: the estimate is inaccurate, or that component is far from `b`, or `a` is long. -/
def penalty (s b : ℝ) (v a w : Fin m → ℝ) : ℝ := 2001 * l2Norm (w - a) + |v ⬝ᵥ a - b| + 2000 / s * l2Norm a

/-- A cold vector has a large penalty. -/
theorem Subcritical.le_penalty (below : Subcritical s (γ * s ^ 3) v) (pos : 0 < γ) (weak : γ ≤ 1)
    (cold : ¬Warm (γ * s ^ 3) v w) (a : Fin m → ℝ) (b : ℝ) : γ * b ≤ penalty s b v a w := by
  have s₀ := below.pos
  -- A cold vector has a small component along the secret.
  have small : γ * |v ⬝ᵥ w| ≤ 2000 / s * l2Norm w := by
    rw [Warm, not_lt, below.side, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s), abs_mul,
      abs_of_pos (by positivity)] at cold
    field_simp at cold ⊢
    linarith
  -- But that component is `b`, up to the first two terms of the penalty.
  have large : b ≤ |v ⬝ᵥ w| + (l2Norm (w - a) + |v ⬝ᵥ a - b|) := by
    have along := abs_dotProduct_le v (w - a)
    rw [l2Norm_eq_one_iff.2 below.unit, dotProduct_sub] at along
    grind
  calc γ * b ≤ 2000 / s * l2Norm w + (l2Norm (w - a) + |v ⬝ᵥ a - b|) := by
        nth_grw 1 [large]
        grw [mul_add, small, weak, one_mul]
    _ ≤ 2000 / s * l2Norm (w - a) + 2000 / s * l2Norm a + (l2Norm (w - a) + |v ⬝ᵥ a - b|) := by
        grw [← mul_add, ← l2Norm_add_le, sub_add_cancel]
    _ ≤ penalty s b v a w := by
        nth_grw 1 [div_le_self (by norm_num) below.one_le]
        rw [penalty]
        linarith

section

variable {estimate : (Node h → Triple m → Bool) → Law (Fin m → ℝ)} {η : ℝ} (below : Subcritical s (γ * s ^ 3) v)
  (accurate : ((onNodes h (spike (γ * s ^ 3) v)).ex fun z =>
    (estimate z).ex fun w => l2Norm (w - ((s ^ 3) ^ (2 * h + 1))⁻¹ • average z)) ≤ η)

include below accurate

/-- An estimate of the normalized average, with mean error `η`, has a small mean penalty. -/
theorem Subcritical.ex_penalty_le : ((onNodes h (spike (γ * s ^ 3) v)).ex fun z =>
    (estimate z).ex fun w => penalty s (γ ^ (2 * h + 1)) v (((s ^ 3) ^ (2 * h + 1))⁻¹ • average z) w)
      ≤ 2001 * (η + (2 ^ (2 * h + 1) / s + 1 / √(Fintype.card (OpenNetwork h)))) := by
  have s₀ := below.pos
  have signal := below.ex_abs_dotProduct_average_sub_le (h := h)
  have noise := below.ex_l2Norm_average_le (h := h)
  have R₀ : 0 < √(Fintype.card (OpenNetwork h)) := by positivity
  have N₀ : 0 < (s ^ 3) ^ (2 * h + 1) := by positivity
  rw [mul_pow] at signal
  generalize (s ^ 3) ^ (2 * h + 1) = N at *
  generalize √(Fintype.card (OpenNetwork h)) = root at *
  have scaled (a : Fin m → ℝ) : v ⬝ᵥ N⁻¹ • a - γ ^ (2 * h + 1) = N⁻¹ * (v ⬝ᵥ a - γ ^ (2 * h + 1) * N) := by
    rw [dotProduct_smul, smul_eq_mul]; field_simp
  simp only [penalty, scaled, abs_mul, l2Norm_real_smul, abs_of_pos (inv_pos.2 N₀), Law.ex_add, Law.ex_const_mul,
    Law.ex_const]
  -- Its three parts are bounded by `accurate`, `signal` and `noise`.
  calc _ ≤ 2001 * η + N⁻¹ * (2 ^ (2 * h + 1) * (N / s)) + 2000 / s * (N⁻¹ * (N * (s / root + 2 ^ (2 * h + 1)))) := by
        gcongr
    _ = 2001 * (η + (2 ^ (2 * h + 1) / s + 1 / root)) - 1 / root := by field_simp; ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- So by Markov's inequality it is rarely cold. -/
theorem Subcritical.pr_not_warm_le (pos : 0 < γ) (weak : γ ≤ 1) :
    ((onNodes h (spike (γ * s ^ 3) v)).bind estimate).pr (¬Warm (γ * s ^ 3) v ·)
      ≤ 2001 / γ ^ (2 * h + 2) * (η + (2 ^ (2 * h + 1) / s + 1 / √(Fintype.card (OpenNetwork h)))) := by
  have s₀ := below.pos
  have markov (z : Node h → Triple m → Bool) (a : Fin m → ℝ) : (estimate z).pr (¬Warm (γ * s ^ 3) v ·)
      ≤ ((estimate z).ex fun w => penalty s (γ ^ (2 * h + 1)) v a w) / γ ^ (2 * h + 2) := by
    rw [pow_succ' γ (2 * h + 1)]
    exact (Law.pr_mono _ fun w cold => below.le_penalty pos weak cold a _).trans
      (Law.pr_ge_le _ (fun w => by unfold penalty; positivity) (by positivity))
  refine (Law.ex_mono _ fun z => markov z (((s ^ 3) ^ (2 * h + 1))⁻¹ • average z)).trans ?_
  grw [Law.ex_div_const, below.ex_penalty_le accurate, div_mul_eq_mul_div 2001]

end

/-! ## Sampling the estimate -/

/-- The sums of `S` signs for each coordinate. -/
def tally (tosses : Fin m → Fin S → Bool) (x : Fin m) : ℝ := ∑ j, sgn (tosses x j)

/-- Toss `S` signs of mean `g x` for each coordinate `x`. -/
def tossAll (S : ℕ) (g : Fin m → ℝ) : Law (Fin m → Fin S → Bool) := Law.pi fun x => signs fun _ => g x

/-- Sampling adds little to the error of an estimate. -/
theorem ex_l2Norm_tally_sub_le (pos : 0 < S) {g : Fin m → ℝ} (bounded : ∀ x, |g x| ≤ 1) {c : ℝ} (nonneg : 0 ≤ c)
    (a : Fin m → ℝ) : ((tossAll (S ^ 2) g).ex fun tosses => l2Norm ((c / S ^ 2) • tally tosses - a))
      ≤ m * (c / S) + ∑ x, |c * g x - a x| := by
  have one (x : Fin m) : ((tossAll (S ^ 2) g).ex fun tosses => |sampleMean (tosses x) - g x|) ≤ 1 / S := by
    rw [tossAll, Law.ex_pi_apply (fun x => signs fun _ : Fin (S ^ 2) => g x) x fun y => |sampleMean y - g x|]
    refine le_of_sq_le_sq ((Law.ex_sq_le _ _).trans ?_) (by positivity)
    simpa using ex_sampleMean_sub_sq_le (Nat.pow_pos (n := 2) pos) (bounded x)
  calc _ ≤ (tossAll (S ^ 2) g).ex fun tosses => ∑ x, (c * |sampleMean (tosses x) - g x| + |c * g x - a x|) :=
        Law.ex_mono _ fun tosses => (l2Norm_le_sum_norm _).trans <| sum_le_sum fun x _ => by
          have entry : ((c / S ^ 2) • tally tosses - a) x = c * sampleMean (tosses x) - a x := by
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tally, sampleMean, Nat.cast_pow]; ring
          simpa only [entry, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg nonneg] using
            abs_sub_le (c * sampleMean (tosses x)) (c * g x) (a x)
    _ ≤ ∑ x, (c * (1 / S) + |c * g x - a x|) := by
        simp only [Law.ex_sum, Law.ex_add, Law.ex_const_mul, Law.ex_const]
        gcongr with x
        exact one x
    _ = _ := by simp [sum_add_distrib, div_eq_mul_inv]

/-- A way to make a start: from the signs on the nodes, toss `S` signs for each coordinate. The start is their tally. -/
abbrev Starter (h m S : ℕ) := (Node h → Triple m → Bool) → Law (Fin m → Fin S → Bool)

/-- The probability that the start is cold, if every node has a spike of strength `τ`. -/
def coldChance (start : Starter h m S) (τ : ℝ) (v : Fin m → ℝ) : ℝ :=
  ((onNodes h (spike τ v)).bind start).pr fun tosses => ¬Warm τ v (tally tosses)

/-- Tossing good estimates of the average gives a warm start. -/
theorem Flat.coldChance_le [NeZero m] (flat : Flat v) (pos : 0 < γ) (weak : γ ≤ 1) (samples : 0 < S) {c : ℝ}
    (nonneg : 0 ≤ c) {f : Fin m → (Node h → Triple m → Bool) → ℝ} (bounded : ∀ x z, |f x z| ≤ 1) :
    coldChance (fun z => tossAll (S ^ 2) (f · z)) (γ * threshold m) v
      ≤ 2001 / γ ^ (2 * h + 2) * ((onNodes h (spike (γ * threshold m) v)).ex (averageError f c)
        + (m * (c / S) + (2 ^ (2 * h + 1) / √(√m) + 1 / √(Fintype.card (OpenNetwork h))))) := by
  have below := flat.subcritical (abs_mul_threshold_le pos weak)
  rw [threshold_eq] at below
  have rarely := below.pr_not_warm_le
    (estimate := fun z => (tossAll (S ^ 2) (f · z)).map fun tosses => (c / S ^ 2) • tally tosses)
    (Law.ex_mono _ fun z => ex_l2Norm_tally_sub_le samples (bounded · z) nonneg _) pos weak
  rw [← threshold_eq, Law.ex_add, Law.ex_const, add_comm (m * (c / S)), add_assoc] at rarely
  exact (Law.pr_mono _ fun tosses => mt (Warm.of_smul (c := c / S ^ 2) (w := tally tosses))).trans rarely

/-- **Steps 1 to 3.** If no network is hard and there are enough of them, then a small circuit samples a start that is
nearly always warm. -/
theorem exists_warm_start (odd : HardAtOddOrders) (C : ℕ) (pos : 0 < γ) (weak : γ ≤ 1)
    (many : 250000 ≤ √(Fintype.card (OpenNetwork h)) * γ ^ (2 * h + 2)) :
    ∀ᶠ m : ℕ in atTop, (∀ H : Network (2 * h + 2), ¬H.HardOnSigns m (m ^ C)) →
      ∃ start : Starter h m ((m ^ (C + 8)) ^ 2),
        RandomCirc (m ^ (C + 1) + 1) start ∧ FlatMeanLE 0.01 (coldChance start (γ * threshold m)) := by
  have vanishes (a : ℕ) {b : ℝ} (pos : 0 < b) :
      ∀ᶠ m : ℕ in atTop, 2 * (1 / m) + a / √(√m) ≤ b / 10 ^ 7 := by growth
  have signal : 0 < γ ^ (2 * h + 2) := pow_pos pos _
  have noise : 1 / √(Fintype.card (OpenNetwork h)) ≤ γ ^ (2 * h + 2) / 250000 :=
    (div_le_iff₀ (by positivity)).2 (by linarith)
  filter_upwards [exists_average_estimator odd h C, vanishes (2 ^ (2 * h + 1)) signal, eventually_gt_atTop 0]
    with m estimator small large easy
  have : NeZero m := ⟨large.ne'⟩
  obtain ⟨f, c, tests, nonneg, scale, accurate⟩ := estimator easy _ (abs_mul_threshold_le pos weak)
  have sampling : m * (c / (m ^ (C + 8) : ℕ)) ≤ 1 / m :=
    calc _ ≤ (m : ℝ) * (m ^ (C + 6) / (m ^ (C + 8) : ℕ)) := by gcongr
      _ = _ := by push_cast; field
  -- Toss the tests of Step 2. Of the four terms in the chance of a cold start, all but `1 / √R` tend to 0.
  refine ⟨fun z => tossAll _ (f · z), .pi fun x => .signs fun _ => (tests x).toss,
    (accurate.affine ?_ ?_).mono
      (fun v flat => flat.coldChance_le pos weak (Nat.pow_pos large) nonneg fun x => (tests x).bounded) ?_⟩
  · positivity
  · positivity
  · push_cast at small
    rw [div_mul_eq_mul_div, div_le_iff₀ signal]
    linarith

/-- **There are enough networks.** Up to an exponential factor their number is `h ^ (3h)`, which outweighs the loss from
splitting the instance. -/
theorem eventually_many_networks {ε : ℝ} (pos : 0 < ε) (A : ℕ) :
    ∀ᶠ h : ℕ in atTop, A ≤ √(Fintype.card (OpenNetwork h)) * (ε / √(2 * h + 2 : ℕ)) ^ (2 * h + 2) := by
  obtain ⟨b, base⟩ := exists_nat_ge (Real.exp 1 / ε ^ 2)
  have factorial : ∀ᶠ h : ℕ in atTop, A ^ 2 * ((2 * h + 2) * (2 * h + 1)) * (b + 2) ^ (2 * h + 2) ≤ h.factorial := by
    growth
  filter_upwards [factorial, eventually_gt_atTop 0] with h factorial large
  -- With `k = 2 h + 2`, the loss is `(k / ε²) ^ k`. It is at most `k!` times an exponential, and `R` is larger.
  have count : A ^ 2 * (b + 2) ^ (2 * h + 2) * (2 * h + 2).factorial ≤ Fintype.card (OpenNetwork h) :=
    calc _ = (2 * h).factorial * (A ^ 2 * ((2 * h + 2) * (2 * h + 1)) * (b + 2) ^ (2 * h + 2)) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      _ ≤ _ := by grw [factorial, OpenNetwork.factorial_le_card large]
  have nodes : (0 : ℝ) < (2 * h + 2 : ℕ) := by positivity
  generalize 2 * h + 2 = k at *
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, pow_right_comm, div_pow ε, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt nodes.le]
  calc (A : ℝ) ^ 2 = A ^ 2 * (Real.exp 1 / ε ^ 2 * (k / Real.exp 1) * (ε ^ 2 / k)) ^ k := by
        rw [show Real.exp 1 / ε ^ 2 * (k / Real.exp 1) * (ε ^ 2 / k) = 1 by field_simp, one_pow, mul_one]
    _ ≤ A ^ 2 * (b + 2) ^ k * k.factorial * (ε ^ 2 / k) ^ k := by
        simp only [mul_pow, ← mul_assoc]
        gcongr
        exacts [by linarith, Nat.div_exp_one_pow_le_factorial k]
    _ ≤ _ := by gcongr ?_ * _; exact_mod_cast count

end PlantedClique.Pca.HardNetwork
