import PlantedClique.TensorPca.Security.Eavesdropper
import PlantedClique.TensorPca.Security.Redrawing

/-!
# The terms of high degree in Alice's strength are small

Fix the cores. Eve's test is then a test of Alice's spikes in fresh noise, and its mean `Φ` is a power series in her
strength. So is the weight `W`. This file shows that the terms of the product `W Φ` from the cutoff of her filter on are
small on average.

In both series the term of degree `i` is `O(1 / n ^ i)` on average. For `W` the reason is that the overlaps are of order
1. For `Φ` it is Lemma 14.9, because the directions of the spikes can be redrawn. The paper truncates the two factors
one after the other, whereas we truncate their product at a total degree.
-/

noncomputable section

namespace PlantedClique.Pca

open CliqueToHypergraph Filter Finset Matrix MeasureTheory

variable {I : Type} [Fintype I] {k n C : ℕ} {f : Outcomes k n → ℝ}

/-! ## The product of two power series -/

/-- The terms of degree below `D` in the product of `shiftDensity r x v` and the mean of `F (r S + G)`. Shifting `G` by
`r S` has a likelihood ratio of the same form, and in the product of two such ratios the arguments add up. -/
def lowTerms (F : (I → ℝ) → ℝ) (D : ℕ) (r x v : ℝ) (S : I → ℝ) : ℝ :=
  (gaussian I).ex fun G => truncatedDensity D r (x + S ⬝ᵥ G) (v + S ⬝ᵥ S) * F G

/-- In a truncated product, the term of degree `i` of one factor meets the terms below `D - i` of the other. -/
theorem truncatedDensity_add (D : ℕ) (r x v y w : ℝ) : truncatedDensity D r (x + y) (v + w)
    = ∑ i ∈ range D, r ^ i * hermite i x v * truncatedDensity (D - i) r y w := by
  simp only [truncatedDensity, hermite_add, mul_sum, ← sum_range_diag_flip]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i mem => ?_
  rw [← pow_mul_pow_sub r (mem_range_succ_iff.1 mem), mul_mul_mul_comm]

section

variable {F : (I → ℝ) → ℝ} (hF : Measurable F) (bounded : ∀ G, |F G| ≤ 1) (D : ℕ) (r x v : ℝ) (S : I → ℝ)
include hF bounded

theorem integrable_lowTerms :
    Integrable (fun G => truncatedDensity D r (x + S ⬝ᵥ G) (v + S ⬝ᵥ S) * F G) (gaussian I).toMeasure := by
  simp only [truncatedDensity_add]
  exact (integrable_finsetSum _ fun i _ => (integrable_truncatedDensity _ _ _ S).const_mul _).mul_bounded hF bounded

/-- The low terms miss the high terms of the weight, and with each low term of the weight some high terms of the
test. -/
theorem sub_lowTerms : shiftDensity r x v * ((gaussian I).ex fun G => F (r • S + G)) - lowTerms F D r x v S
    = ((gaussian I).ex fun G => F (r • S + G)) * (shiftDensity r x v - truncatedDensity D r x v)
      + ∑ i ∈ range D, r ^ i * hermite i x v * taylorRemainder F (D - i) r S := by
  have terms : lowTerms F D r x v S = ∑ i ∈ range D, r ^ i * hermite i x v
      * (gaussian I).ex fun G => truncatedDensity (D - i) r (S ⬝ᵥ G) (S ⬝ᵥ S) * F G := by
    simp only [lowTerms, truncatedDensity_add, sum_mul, mul_assoc (_ * _), ← Random.ex_const_mul]
    exact integral_finsetSum _ fun i _ => ((integrable_truncatedDensity _ _ _ S).mul_bounded hF bounded).const_mul _
  simp only [terms, ex_truncatedDensity_mul hF bounded, mul_sub, sum_sub_distrib, ← sum_mul]
  rw [truncatedDensity]
  ring

end

/-! ## The high terms of Eve's test -/

/-- Given the cores and Bob's signal, Eve's test is a test of the rest of Alice's first messages. -/
theorem RunTest.given_cores (h : RunTest C f) (ω : Cores k n) (ψ : Tensors k n) :
    RealTest (side k n) C fun G => f (outcomes ω ψ G) :=
  (h.efficient (fun u => (ω u).bases) (fun u => (ω u).α) fun u => (ω u).β).comp
    (g := fun G => (fun u => slice G u + vecMulVec ((ω u).ξ - slice G u *ᵥ ψ u) (ψ u), fun u => (ω u).X))
    (by unfold slice; fun_prop)

/-- The terms of degree `d` or more in the mean of this test, for the cores and the spikes of the null run `p`. -/
def aliceRemainder (ψ : Tensors k n) (f : Outcomes k n → ℝ) (d : ℕ) (r : ℝ) (σ : Fin k → Bool)
    (p : Cores k n × Tensors k n) : ℝ :=
  taylorRemainder (fun G => f (outcomes p.1 ψ G)) d r (aliceSpikes σ p)

@[fun_prop] theorem measurable_aliceRemainder (hf : Measurable f) (ψ d r σ) :
    Measurable (aliceRemainder ψ f d r σ) := by
  unfold aliceRemainder taylorRemainder taylorCoeff; fun_prop

/-- They are polynomially bounded. This serves in the rare cases in which nothing better holds. -/
theorem abs_aliceRemainder_le (k C d : ℕ) : ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ {f : Outcomes k n → ℝ} {r}, RunTest C f →
    Weak n r → ∀ ψ σ (p : Cores k n × Tensors k n), (∀ u, l2Norm (p.1 u).c = 1) → (∀ u, l2Norm (p.2 u) = 1) →
      |aliceRemainder ψ f d r σ p| ≤ (n : ℝ) ^ A := by
  obtain ⟨K, crude⟩ := abs_remainder_spikes_le k d
  refine ⟨45 * k ^ 2 * d + 1, (eventually_gt_atTop K).mono fun n large f r test weak ψ σ p hc hφ => ?_⟩
  have : NeZero n := ⟨by omega⟩
  calc _ ≤ K * |sqrtM k n| ^ d := crude (test.given_cores p.1 ψ) weak.nonneg weak.le_one σ _ hc hφ
    _ ≤ n * |sqrtM k n| ^ d := by gcongr
    _ = _ := by rw [abs_of_pos (sqrtM_pos k n), sqrtM_eq]; ring

/-- A bound `B` for the second of two draws may fail after a rare first draw, if a crude bound `K` always holds. -/
private theorem meanLE_bind_of_rare {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Random α}
    {ν : α → Random β} {φ : β → ℝ} {bad : α → Prop} {B K δ : ℝ} (rare : μ.pr bad ≤ δ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (each : ∀ᵐ a ∂μ.toMeasure, (ν a).MeanLE φ K ∧ (¬bad a → (ν a).MeanLE φ B)) (hbad : Measurable bad := by fun_prop)
    (hν : Measurable ν := by fun_prop) (hφ : Measurable φ := by fun_prop) : (μ.bind ν).MeanLE φ (B + K * δ) := by
  classical
  refine ((Random.MeanLE.const hB).add ((Random.MeanLE.indicator rare hbad).const_mul hK)).bind
    (each.mono fun a ⟨crude, fine⟩ => ?_) hν hφ
  split_ifs with happens
  · exact crude.mono (by linarith)
  · exact (fine happens).mono (by linarith)

/-- On average, the terms of degree `d` or more of Eve's test are `O(1 / n ^ d)`. -/
theorem meanLE_aliceRemainder (odd : HardAtOddOrders) (k C : ℕ) [NeZero k] {d : ℕ} (hd : 1 ≤ d) : ∀ᶠ n : ℕ in atTop,
    ∀ (H : Network k) {f r}, RunTest C f → Weak n r → ∀ ψ σ,
      (nullRun H n).MeanLE (aliceRemainder ψ f d r σ) (3 / (n : ℝ) ^ d) := by
  obtain ⟨A, crude⟩ := abs_aliceRemainder_le k C d
  filter_upwards [spikes_remainder odd k (turnCount k + 1) C d hd, crude, cores_hide k (A + d), eventually_neZero]
    with n tame crude rarely_exposed _ H f r test weak ψ σ
  have one := one_le_cast n
  have hf := test.measurable
  -- Fix the cores, and redraw Alice's directions. The crude bound holds in any case.
  have always {ω : Cores k n} (regular : ∀ u, (ω u).Regular) :
      (redrawnRun H ω).MeanLE (aliceRemainder ψ f d r σ) ((n : ℝ) ^ A) := by
    refine .map (.of_bounded ?_)
    filter_upwards [ae_unknowns (fun u => (regular u).orthonormal) fun u => (regular u).alice] with (c, φ) ⟨hc, hφ, _⟩
    exact crude test weak ψ σ (redirect ω c, φ) hc hφ
  -- If the subspaces hide her directions, Lemma 14.9 gives a much better one.
  have usually {ω : Cores k n} (regular : ∀ u, (ω u).Regular) (hides : ∀ u, Hides (ω u).subspaces (ω u).c) :
      (redrawnRun H ω).MeanLE (aliceRemainder ψ f d r σ) (2 / (n : ℝ) ^ d) := by
    have small := tame H hides (fun u => (regular u).alice) (test.given_cores ω ψ) weak σ
    have decay : (n ^ 2 * r) ^ d + 1 / (n : ℝ) ^ d ≤ 2 / (n : ℝ) ^ d := by
      linear_combination weak.pow_le (sq_nonneg _) le_rfl d
    refine .map ((small.mono decay).congr ((ae_outcomes_redirect H regular ψ).mono fun (c, φ) same => ?_))
    simp only [aliceRemainder, same, amplitude_square]
    rfl
  -- The other case is so rare that it adds only `1 / n ^ d`.
  rw [nullRun_redraw]
  refine (meanLE_bind_of_rare rarely_exposed (by positivity) (by positivity) <| ae_cores.mono fun ω regular =>
    ⟨always regular, fun hidden => usually regular (not_exists_not.1 hidden)⟩).mono (le_of_eq ?_)
  field_simp
  ring

/-! ## The high terms of the product -/

/-- Let a coefficient `T` be at most `L ^ i`, and a remainder `R` at most `n ^ A`. If `L ≤ n`, then `r ^ i T` is at most
`1 / n ^ i`. Otherwise we may multiply the crude bounds by any power of `L / n`. -/
private theorem abs_term_mul_le [NeZero n] {r L T R : ℝ} {i A : ℕ} (weak : Weak n r) (nonneg : 0 ≤ L)
    (hT : |T| ≤ L ^ i) (hR : |R| ≤ (n : ℝ) ^ A) (j : ℕ) :
    |r ^ i * T * R| ≤ 1 / (n : ℝ) ^ i * |R| + 1 / (n : ℝ) ^ j * L ^ (i + A + j) := by
  have one := one_le_cast n
  have low := weak.nonneg
  have high := weak.le_one
  have term : |r ^ i * T * R| ≤ (L * r) ^ i * |R| := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg low, mul_comm L, mul_pow]
    gcongr
  obtain small | large := le_total L n
  · grw [term, weak.pow_le nonneg (small.trans (le_self_pow₀ one two_ne_zero))]
    exact le_add_of_nonneg_right (by positivity)
  · calc _ ≤ (L * r) ^ i * |R| := term
      _ ≤ (L * 1) ^ i * (n : ℝ) ^ A := by gcongr
      _ ≤ (L * 1) ^ i * (n : ℝ) ^ A * (L / n) ^ (A + j) :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ ((one_le_div (by positivity)).2 large))
      _ = 1 / (n : ℝ) ^ j * L ^ (i + A + j) := by rw [div_pow]; field_simp; ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The term of degree `i` of the weight, times the terms of degree `d` or more of the test, is `O(1 / n ^ (i + d))` on
average. -/
theorem meanLE_term_mul_remainder (odd : HardAtOddOrders) (k C i : ℕ) [NeZero k] {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ {H : Network k} {f b ψ r}, RunTest C f → IsSignal H b ψ → Weak n r → ∀ σ,
      (nullRun H n).MeanLE (fun p => r ^ i * hermite i (evidence ψ σ p) (energy ψ σ p) * aliceRemainder ψ f d r σ p)
        (4 / (n : ℝ) ^ (i + d)) := by
  obtain ⟨A, crude⟩ := abs_aliceRemainder_le k C d
  obtain ⟨c, moment⟩ := weightGrowth_moment k (i + A + (i + d + 1))
  filter_upwards [meanLE_aliceRemainder odd k C hd, crude, eventually_ge_atTop c, eventually_neZero]
    with n remainder crude large _ H f b ψ r test bob weak σ
  have one := one_le_cast n
  have hf := test.measurable
  -- Average the two bounds of `abs_term_mul_le`, where `L` is the growth of the weight.
  have usual := (remainder H test weak ψ σ).abs.const_mul (c := 1 / (n : ℝ) ^ i) (by positivity)
  have rare := (moment bob σ).const_mul (c := 1 / (n : ℝ) ^ (i + d + 1)) (by positivity)
  refine ((usual.add rare).of_le ?_).mono ?_
  · filter_upwards [ae_nullRun H] with p ⟨regular, unit⟩
    exact abs_term_mul_le weak (weightGrowth_nonneg ψ σ p) (abs_hermite_le_weightGrowth ψ σ p i)
      (crude test weak ψ σ p (fun u => (regular u).alice) unit) _
  · calc _ ≤ 1 / (n : ℝ) ^ i * (3 / n ^ d) + 1 / n ^ (i + d + 1) * n := by gcongr
      _ = _ := by field_simp; ring

/-- The terms of `weighted ψ f` whose degree in Alice's strength `r` is below the cutoff of her filter. -/
abbrev alicePolynomial (ψ : Tensors k n) (f : Outcomes k n → ℝ) (r : ℝ) (σ : Fin k → Bool)
    (p : Cores k n × Tensors k n) : ℝ :=
  lowTerms (fun G => f (outcomes p.1 ψ G)) (cutoff k) r (evidence ψ σ p) (energy ψ σ p) (aliceSpikes σ p)

/-- Only these terms matter: on average, the others add up to `O(m⁻⁵)`. -/
theorem weighted_is_polynomial (odd : HardAtOddOrders) (k C : ℕ) [NeZero k] : ∀ᶠ n : ℕ in atTop,
    ∀ {H : Network k} {f b ψ}, RunTest C f → IsSignal H b ψ → ∀ r, Weak n r → ∀ σ,
      (nullRun H n).MeanLE (fun p => weighted ψ f r σ p - alicePolynomial ψ f r σ p) (2 / (side k n : ℝ) ^ 5) := by
  have terms (i) (mem : i ∈ range (cutoff k)) :=
    meanLE_term_mul_remainder odd k C i (Nat.sub_pos_of_lt (mem_range.1 mem))
  filter_upwards [weight_truncation k, (eventually_all_finset _).2 terms, beyond_cutoff_le k (cutoff k * 4)]
    with n truncation terms small H f b ψ test bob r weak σ
  have hf := test.measurable
  -- The high terms of the weight are multiplied by a mean of the test, which is at most 1.
  have of_weight := (truncation bob r weak σ).bounded_mul fun p =>
    (gaussian _).abs_ex_le_const fun G => test.bounded (outcomes p.1 ψ (r • aliceSpikes σ p + G))
  -- In each of the other products, the two degrees add up to the cutoff.
  have of_test := Random.MeanLE.sum _ fun i mem => terms i mem test bob weak σ
  have total : ∑ i ∈ range (cutoff k), 4 / (n : ℝ) ^ (i + (cutoff k - i)) ≤ 1 / (side k n : ℝ) ^ 5 := by
    rw [sum_congr rfl fun i mem => by rw [Nat.add_sub_cancel' (mem_range.1 mem).le]]
    simpa [mul_div_assoc] using small
  simp only [weighted, fun ω => sub_lowTerms (test.given_cores ω ψ).measurable fun _ => test.bounded _]
  exact (of_weight.add (of_test.mono total)).mono (le_of_eq (by ring))

end PlantedClique.Pca
