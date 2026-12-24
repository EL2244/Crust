import PlantedClique.TensorPca.OneRun

/-!
# Section 14.7. Correctness

We follow the plan of `OneRun.lean`, and use its terms. The last numbers `α` and `β` depend only on the cores. So
Alice's signal reaches them only through the weight, of which parity and the filter leave `ω` times the product of the
numbers `g ⟨c, ξ⟩`. The overlaps `g = √M ⟨φ, ψ⟩` multiply to Bob's sign on average. At each node, the tilt of his reply
gives `⟨c, ξ⟩` a correlation of order `θ` with the sign of `α β`. Hence the correlation of the two outputs has the order
of `ω θ ^ k`, which is that of `κ`. No assumption is used.

The paper finds the constant `√(2 / π)` at each node. We only place it between 1/2 and 1.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {k n t : ℕ} {s : ℝ}

/-! ## One node -/

/-- The number `⟨c, ξ⟩`, times the signs of the two last numbers. -/
def Core.signedReading (ω : Core n t) : ℝ := ω.c ⬝ᵥ ω.ξ * (sgn (0 ≤ ω.α) * sgn (0 ≤ ω.β))

@[fun_prop] theorem Core.measurable_signedReading : Measurable (signedReading : Core n t → ℝ) := by
  unfold signedReading; fun_prop

theorem integrable_signedReading [NeZero n] : Integrable Core.signedReading (core n t s).toMeasure := by
  have length : (core n t s).MeanLE (fun ω => l2Norm ω.ξ ^ 2) _ := meanLE_core reply_length
  have square := (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).2 length.integrable
  refine (square.integrable one_le_two).mono' Core.measurable_signedReading.aestronglyMeasurable ?_
  filter_upwards [ae_regular] with ω regular
  simpa [Core.signedReading, regular.alice] using abs_dotProduct_le ω.c ω.ξ

/-- Whatever happens in the turns, the two signs multiply to that of `⟨Fᵀ d, c⟩`. -/
private theorem ex_talk_signedReading [NeZero n] (ξ : Vec n (t + 1)) {d : Vec n t} {X : Wide n t}
    (hd : l2Norm d = 1) (hF : polar X * (polar X)ᵀ = 1) :
    ((talk (polar X) d).ex fun (Us, c) => Core.signedReading ⟨ξ, d, X, c, Us⟩)
      = (sphere _).ex fun c => c ⬝ᵥ ξ * sgn (0 ≤ ((polar X)ᵀ *ᵥ d) ⬝ᵥ c) := by
  rw [← talk_map_direction (polar X) d, Random.ex_map _]
  exact Random.ex_congr_ae <| (ae_talk hF hd).mono fun q ⟨_, _, nonzero, product⟩ =>
    congrArg _ ((sgn_mul_sgn (product.trans_ne nonzero)).trans (by rw [product]))

/-- A uniform unit vector, multiplied by the sign of its coordinate along `v`, has the mean `a v / √dimension` for some
`a` between 1/2 and 1. -/
private theorem ex_sphere_signed (I : Type) [Fintype I] [Nonempty I] : ∃ a ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ v ξ : I → ℝ,
    l2Norm v = 1 → ((sphere I).ex fun c => c ⬝ᵥ ξ * sgn (0 ≤ v ⬝ᵥ c)) = a / √(Fintype.card I) * v ⬝ᵥ ξ := by
  classical
  have pos : 0 < √(Fintype.card I) := Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  obtain ⟨a, large, mean⟩ := ex_sphere_mul_sgn I
  refine ⟨a * √(Fintype.card I), ⟨large, ?_⟩, by rwa [mul_div_cancel_right₀ _ pos.ne']⟩
  -- For the upper bound, take `ξ = v`.
  obtain ⟨v, unit⟩ : ∃ v : I → ℝ, l2Norm v = 1 := ⟨Pi.single (Classical.arbitrary I) 1, by simp⟩
  calc a * √(Fintype.card I) = (sphere I).ex fun c => c ⬝ᵥ v * sgn (0 ≤ v ⬝ᵥ c) * √(Fintype.card I) := by
        rw [Random.ex_mul_const, mean v v unit, dotProduct_self_of_unit unit, mul_one]
    _ ≤ 1 := le_of_abs_le <| Random.MeanLE.abs_ex_le <| (sphere_coordinate_le unit).abs.of_le <|
        ae_of_all _ fun c => by simp [abs_mul, dotProduct_comm c, mul_comm]

/-- The correlation of `⟨c, ξ⟩` with the signs of the two last numbers, at one node of a null run. -/
def nodeCorrelation (k n : ℕ) : ℝ := (oneCore k n).ex Core.signedReading

/-- It lies between `θ / 2` and `θ`, because averaging over Alice's direction turns `⟨c, ξ⟩` into a multiple of the
tilt `⟨Fᵀ d, ξ⟩`. -/
theorem nodeCorrelation_eq (k n : ℕ) [NeZero k] [NeZero n] :
    ∃ a ∈ Set.Icc (1 / 2 : ℝ) 1, nodeCorrelation k n = a * bobGain k n := by
  obtain ⟨a, between, mean⟩ := ex_sphere_signed (Fin (n ^ (turnCount k + 1)))
  rw [Fintype.card_fin, Nat.cast_pow, sqrt_rows] at mean
  refine ⟨a, between, ?_⟩
  calc nodeCorrelation k n = (reply n (turnCount k) (bobStrength k n / 3)).ex fun p => a / sqrtM k n * tilt p := by
        refine (Random.ex_bind _ integrable_signedReading).trans (Random.ex_congr_ae ?_)
        filter_upwards [ae_reply] with (ξ, d, X) ⟨hd, hF⟩
        have unit : l2Norm ((polar X)ᵀ *ᵥ d) = 1 := (l2Norm_isometry_mulVec (V := (polar X)ᵀ) hF d).trans hd
        refine ((Random.ex_map _).trans (ex_talk_signedReading ξ hd hF)).trans ?_
        rw [mean _ ξ unit, adjoint_dotProduct]
        rfl
    _ = a * bobGain k n := by rw [Random.ex_const_mul, bobGain]; ring

/-- So it is of the order of Bob's strength. -/
theorem nodeCorrelation_order (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    bobStrength k n / 12 ≤ nodeCorrelation k n ∧ nodeCorrelation k n ≤ bobStrength k n := by
  filter_upwards [reply_tilts k, eventually_neZero] with n tilts _
  obtain ⟨a, ⟨low, high⟩, value⟩ := nodeCorrelation_eq k n
  constructor
  · linarith [tilts.low, mul_le_mul_of_nonneg_right low tilts.nonneg]
  · linarith [tilts.high, mul_le_mul_of_nonneg_right high tilts.nonneg]

/-! ## All nodes -/

/-- The product of the two outputs, apart from the parties' own signs `a` and `b`. -/
def agreement (o : Outcomes k n) : ℝ := ∏ u, sgn (0 ≤ (o u).α) * sgn (0 ≤ (o u).β)

@[fun_prop] theorem measurable_agreement : Measurable (agreement : Outcomes k n → ℝ) := by unfold agreement; fun_prop

theorem abs_agreement_le (o : Outcomes k n) : |agreement o| ≤ 1 := by simp [agreement, abs_prod, abs_mul]

/-- What parity and the filter leave of the weight times the agreement. -/
private def agreementTerm (ψ : Tensors k n) : Cores k n × Tensors k n → ℝ :=
  fun (ω, φ) => (∏ u, (ω u).signedReading) * ∏ u, sqrtM k n * φ u ⬝ᵥ ψ u

/-- In a null run, Alice's signal and the cores of the nodes are all independent. -/
private theorem ex_agreementTerm [NeZero n] {H : Network k} {b : ℝ} {ψ : Tensors k n} (bob : IsSignal H b ψ) :
    (nullRun H n).ex (agreementTerm ψ) = b * nodeCorrelation k n ^ k := by
  have signals : ((signal H _).ex fun φ => ∏ u, sqrtM k n * φ u ⬝ᵥ ψ u) = b := bob.ex_prod_overlaps
  have nodes : ((cores k n).ex fun ω => ∏ u, (ω u).signedReading) = nodeCorrelation k n ^ k :=
    (integral_fintype_prod_eq_prod fun _ => Core.signedReading).trans (Fin.prod_const _ _)
  rw [mul_comm, ← signals, ← nodes]
  exact integral_prod_mul (μ := (cores k n).toMeasure) (ν := (signal H _).toMeasure)
    (fun ω => ∏ u, (ω u).signedReading) fun φ => ∏ u, sqrtM k n * φ u ⬝ᵥ ψ u

/-- Given Bob's signal, the correlation of the agreement with Alice's sign is nearly his sign, times the gain of the
filter, times a factor for each node. -/
theorem aliceCorrelation_agreement (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, ∀ {H : Network k} {b} {ψ : Tensors k n},
    IsSignal H b ψ →
      |aliceCorrelation H ψ agreement - aliceGain k n * (b * nodeCorrelation k n ^ k)| ≤ 1 / (side k n : ℝ) ^ 5 := by
  filter_upwards [weight_truncation k, eventually_neZero] with n truncation _ H b ψ bob
  let agree (ω : Cores k n) : ℝ := ∏ u, sgn (0 ≤ (ω u).α) * sgn (0 ≤ (ω u).β)
  -- The agreement is a function of the cores, so only the weight needs to be truncated.
  have of_cores (ω G) : agreement (outcomes ω ψ G) = agree ω := rfl
  have close (r) (weak : Weak n r) (σ) : (nullRun H n).MeanLE
      (fun p => weighted ψ agreement r σ p - truncatedWeight ψ r σ p * agree p.1) (1 / (side k n : ℝ) ^ 5) := by
    simp only [weighted, of_cores, Random.ex_const, ← sub_mul, agree]
    exact (truncation bob r weak σ).abs.of_le (ae_of_all _ fun p => by simp [abs_mul, abs_prod])
  -- Parity and the filter leave one term of the truncation.
  have left (p) :
      (filteredMean n fun r σ => truncatedWeight ψ r σ p * agree p.1) = aliceGain k n * agreementTerm ψ p := by
    simp only [filteredMean_mul_const, truncatedWeight, evidence_eq, energy_eq, filteredMean_low_terms]
    simp only [agreementTerm, Core.signedReading, agree, readings, prod_mul_distrib]
    ring
  rw [← ex_agreementTerm bob]
  exact (aliceCorrelation_near measurable_agreement abs_agreement_le bob close left).2

/-- The product `A B` of the two outputs, if the parties' own signs are `a` and `b`. -/
abbrev outputProduct (o : Outcomes k n) (a b : ℝ) : ℝ :=
  (a * productOfSigns fun u => (o u).α) * (b * productOfSigns fun u => (o u).β)

/-- Bob multiplies by his sign once more. So `E[A B]` is nearly the gain of the filter times a factor for each node. -/
theorem ex_outputProduct (k : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop, ∀ H : Network k,
    |runMean H n outputProduct - aliceGain k n * nodeCorrelation k n ^ k| ≤ 1 / (side k n : ℝ) ^ 5 := by
  filter_upwards [aliceCorrelation_agreement k, eventually_neZero] with n given _ H
  have regroup : outputProduct = fun (o : Outcomes k n) a b => b * (a * agreement o) :=
    funext₃ fun o a b => by simp only [outputProduct, agreement, productOfSigns, prod_mul_distrib]; ring
  rw [regroup, ← bobMean_const (n := n) H (aliceGain k n * _)]
  refine runMean_near H measurable_agreement abs_agreement_le (fun b => b) fun b ψ bob => ?_
  obtain ⟨low, high⟩ := abs_le.1 (given bob)
  obtain rfl | rfl := (abs_eq zero_le_one).1 bob.abs_sign <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The error `m⁻⁵` is `o(κ)`. -/
private theorem error_le (k : ℕ) [NeZero k] {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 / (side k n : ℝ) ^ 5 ≤ ε * kappa k n := by
  have small : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) ≤ ε := by growth
  filter_upwards [small, eventually_neZero] with n small _
  calc 1 / (side k n : ℝ) ^ 5 = 1 / (n : ℝ) ^ (150 * k ^ 2) := by rw [cast_side]; ring
    _ ≤ 1 / (n : ℝ) ^ (4 * k * (k + 1) + 1) := inverse_pow_le n (by nlinarith only [NeZero.pos k])
    _ = 1 / n * kappa k n := by rw [kappa]; ring
    _ ≤ ε * kappa k n := by gcongr

/-- **Proposition 14.13.** For every network, the correlation `E[A B]` of the two outputs of a run is of the order
of `κ`. -/
theorem outputs_correlate (hk : 4 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ H : Network k,
    c * kappa k n ≤ runMean H n outputProduct ∧ runMean H n outputProduct ≤ 2 * kappa k n := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨c, pos, gains⟩ := kappa_le_gains k
  have half : 0 < c / 12 ^ k / 2 := by positivity
  refine ⟨_, half, ?_⟩
  filter_upwards [ex_outputProduct k, nodeCorrelation_order k, error_le k half, error_le k one_pos,
    eventually_neZero] with n near ⟨low, high⟩ below_half below_kappa _ H
  have node : 0 ≤ nodeCorrelation k n := low.trans' (by positivity)
  -- The main term lies between a constant times `κ` and `κ`, and the error is at most half its lower bound.
  have lower := calc
    c / 12 ^ k * kappa k n ≤ aliceGain k n * bobStrength k n ^ k / 12 ^ k := by grw [div_mul_eq_mul_div, gains n]
    _ ≤ aliceGain k n * nodeCorrelation k n ^ k := by rw [mul_div_assoc, ← div_pow]; gcongr
  have upper : aliceGain k n * nodeCorrelation k n ^ k ≤ kappa k n := by grw [high, gains_le_kappa]
  obtain ⟨above, below⟩ := abs_le.1 (near H)
  exact ⟨by linarith, by linarith⟩

end PlantedClique.Pca
