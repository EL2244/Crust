import Toolkit.ErrorDistributions.SmallPlusSparse.OneBitAtATime
import Toolkit.ErrorDistributions.ErrorFreeSamples.ChangesOfBasis
import Toolkit.ErrorDistributions.OtherLaw.TwoQuestions
import Toolkit.ErrorDistributions.OtherLaw.Divergence
import Toolkit.ErrorDistributions.CheapSampler.NegativeWeights
import Toolkit.ErrorDistributions.CheapSampler.NumericalCase
import Toolkit.ErrorDistributions.CheapSampler.Tails
/-!
# Section 6: other error distributions

A reduction can always add independent errors of its own. The three theorems here make changes that addition alone does
not achieve. The first bases one problem on LWE and on binary LPN at once.

The other two let an implementation depart from the error distribution of its assumption. Both begin by making a few
error-free samples, at the cost of one unknown each. Two such samples measure the square of the solver's gap, in which
nothing cancels. More of them let the reduction use a mixture with negative weights.
-/
namespace Toolkit
noncomputable section
open Classical Cryptography Law Matrix

/-!
## One problem that is hard if either LWE or LPN is

Each label has a small error in its low-order part, and a sparse error in each of the `k` bits above it. From LWE, the
reduction adds the sparse part. From LPN, it makes the bits of the error uniform one at a time, starting from the top,
so that every carry falls into a part that is already uniform.
-/
namespace SmallPlusSparse
variable {B : Operations} {n m q w k c : ℕ} [NeZero q] [NeZero w] {a : ℤ} {τ : ℝ}

/-- A reduction can add an independent error to the labels. -/
theorem add_error [Arith B (ZMod q)] (χ : Law (Fin m → ZMod q)) {ν : Law (Fin m → ZMod q)} (draw : Draws B ν c) :
    Reduces B (Plain _ n m χ).adv (Plain _ n m (conv χ ν)).adv (steps := c + 2 * m + 1) (bound := fun ε => ε) := by
  refine .of_maps (f := fun x => ν >>= fun e => pure (x.1, x.2 + e)) (by prog; cost) ?_ ?_ <;> refine Law.ext' fun F => ?_
  · simp only [decision_def, conv, ex_bind', ex_pure', add_assoc]
  · simp only [decision_def, ex_bind', ex_pure']
    refine ex_congr _ fun A => ?_
    rw [ex_comm]
    simp only [ex_unif_add_right _ fun b => F (A, b), ex_const]

/-- Part (a): add the sparse bits to the labels, one place after another. -/
theorem add_sparse_part [Arith B (ZMod q)] (read : ReadsBits B q) (bit : Draws B (lpnError (ZMod 2) τ) c) (k : ℕ) :
    Reduces B (LWE n m q (interval a w)).adv (Plain _ n m (lowError q m a w τ k)).adv
      (steps := k * (m + 1) * (c + 8)) (bound := fun ε => ε) := by
  induction k with
  | zero => rw [lowError_zero]; exact (Reduces.of_maps Program.id (bind_pure _) (bind_pure _)).cost (by omega)
  | succ j lower => rw [lowError_succ]; exact (lower.then (add_error _ (inPlace_steps read bit _))).cost (by cost)

variable (n m q w a τ) in
/-- The hybrid `H j`. Its error has the small part, the lowest `j` sparse bits, and a uniform part above them. -/
def hybrid (j : ℕ) := (Plain (ZMod q) n m (uniformAbove (lowError q m a w τ j) (2 ^ j * w))).decision.real

/-- `H 0` is the random instance, since the small error is uniform modulo `w`. -/
theorem first_hybrid (divides : w ∣ q) (χ) : hybrid n m q w a τ 0 = (Plain _ n m χ).decision.random := by
  have error : uniformAbove (lowError q m a w τ 0) (2 ^ 0 * w) = unif _ := Law.ext' fun F => by
    simp only [lowError_zero, uniformAbove, conv, inRing, iid, pi_map, ex_bind', ex_map, ex_pure', pow_zero, one_mul]
    exact ex_entrywise (fun (u : ℤ) (v : ZMod q) => u + w * v) m (ex_add_multiple divides (g := id) (interval_uniform a)) F
  rw [hybrid, error]
  exact (random_eq_real _ _ _).symm

/-- `H k` is the real instance of the target, since its uniform part is a multiple of `q`. -/
theorem last_hybrid (hq : q = 2 ^ k * w) :
    hybrid n m q w a τ k = (LWE n m q (smallPlusSparseError a w k τ)).decision.real := by
  have zero : (2 ^ k * w : ZMod q) = 0 := by exact_mod_cast (congrArg Nat.cast hq.symm).trans (ZMod.natCast_self q)
  have error (ν : Law (Fin m → ZMod q)) : uniformAbove ν 0 = ν := Law.ext' fun F => by simp [uniformAbove, conv]
  rw [hybrid, zero, error]

/-- Part (b): the `j`th program puts the LPN instance in the place of the sparse bit `j`. A real instance gives `H (j + 1)`,
and a random one gives `H j`. -/
theorem one_bit_at_a_time [Arith B (ZMod q)] (even : 2 ∣ q) (read : ReadsBits B q)
    (small : Draws B (inRing (ZMod q) (interval a w)) 1) (bit : Draws B (lpnError (ZMod 2) τ) c) :
    Reduces B (LPN (ZMod 2) n m τ).adv (Decision.mk (hybrid n m q w a τ k) (hybrid n m q w a τ 0)).adv
      (programs := k) (steps := (m + 1) * (10 * n + k * (c + 8) + 22)) (bound := fun ε => k * ε) := by
  refine .hybrid (H := hybrid n m q w a τ) (f := fun j => plantBit (lowError q m a w τ j) (2 ^ j.val * w))
    (fun ⟨j, lower⟩ => ?_) (fun j => ?_) fun j => plantBit_random even _ _ _
  · obtain ⟨higher, rfl⟩ := Nat.exists_eq_add_of_lt lower
    exact (plantBit_steps read (lowError_steps read small bit j) _).le (by cost)
  · rw [hybrid, lowError_succ, pow_succ', mul_assoc]
    exact plantBit_real even _ _ _

end SmallPlusSparse

open SmallPlusSparse in
/-- **Theorem 6.1.** -/
theorem small_plus_sparse : SmallPlusSparse := by
  intro B n m q w k c _ _ _ a τ hq pos read small bit target
  have even : 2 ∣ q := hq ▸ (dvd_pow_self 2 (by omega)).mul_right w
  have hybrids := one_bit_at_a_time (n := n) (m := m) (k := k) even read small bit
  rw [last_hybrid hq, first_hybrid (Dvd.intro_left _ hq.symm) target.error] at hybrids
  exact ⟨add_sparse_part read bit k, hybrids⟩

/-- The numerical case. -/
theorem small_plus_sparse_sized : SmallPlusSparse.Sized := fun B _ read small bit =>
  have both := small_plus_sparse B (2 ^ 15) (2 ^ 16) (2 ^ 16) 16 12 16 (-8) (1 / 256) rfl (by decide) read small bit
  ⟨both.1.cost (by decide), both.2.le le_rfl (by decide) fun _ => by norm_num⟩

/-!
## Error-free samples

The reduction invents `J` unknowns, and appends `J` samples that state their values. A random change of basis `M` makes these
look like any other samples, provided that the first `J` rows of `M` are nearly uniform.
-/

open ErrorFreeSamples in
/-- **Lemma 6.2.** For (a), `M` is a uniform invertible matrix. For (b), it is a product of two random shears. -/
theorem error_free_samples : ErrorFreeSamples := by
  intro B R _ _ _ n m J χ target
  refine ⟨fun ρ c res draw => ?_, fun few => ?_⟩
  · let ι : Fin J ⊕ Fin n ≃ Fin (n + J) := (Equiv.sumComm _ _).trans finSumFinEquiv
    have invertible : ∀ M ∈ (uniformGL R (Fin (n + J))).support, IsUnit M.det :=
      fun _ drawn => ((mem_support_cond invertibleFraction_pos).1 drawn).2
    exact (reduces_of_basis ι (M := fun M => M) invertible (uniformGL_nearlyUniform ι res) χ
      draw (invent_steps ι) (bot_mulVec_steps ι)).cost (by cost)
  · have sheared := reduces_of_basis (B := B) (.refl _) (M := fun c : _ × _ => shears c.1 c.2)
      (fun c _ => shears_unit c.1 c.2) (shears_nearlyUniform few) χ shears_draw_steps invent_shears_steps bot_shears_steps
    exact (sheared.then (.rename_plain (n' := Fin (n + J)) _ (by simp [add_comm]))).cost (by cost)

/-!
## Any nearby distribution, with two calls

The advantage of a distinguisher is the absolute value of the mean of its gap. The gap may be positive on the errors
that an implementation keeps and negative on those it discards, and then the two cancel in the source. So the reduction
measures the mean of its square.
-/

open MeanSquareGap in
/-- **Lemma 6.3.** The program accepts a random instance with probability `1/2`. On a real one, it gains half the mean square
of the solver's `score`, which is its chance of answering one question rightly less its chance of answering wrongly. The
mean of the score over the matrix is the gap, and Jensen's inequality finishes the proof. -/
theorem mean_square_gap : MeanSquareGap := by
  intro B R _ _ _ n m c coin
  refine ⟨twoQuestions, twoQuestions_calls coin, fun σ χ D => ?_⟩
  refine le_of_le_of_eq (le_trans ?_ (le_abs_self _)) (ErrorFreeSamples.adv_eq_given σ χ _).symm
  rw [acc_real, ex_congr _ (acc_random D), ex_const, add_sub_cancel_left, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (ex_mono _ fun s => ex_mono _ fun e => ?_) (by norm_num)
  rw [← ex_score]
  exact ex_sq_le _ _

/-- By the Cauchy-Schwarz inequality, the square of the advantage under `σ'` and `χ'` is at most `K L` times the mean
square of the gap under `σ` and `χ`. -/
theorem OtherLaw.change_of_distribution {R : Type} [CommRing R] [Finite R] {n m : ℕ} {χ χ' : Law (Fin m → R)}
    {σ σ' : Law (Fin n → R)} {K L : ℝ} (errors : Renyi₂ χ' χ K) (secrets : Renyi₂ σ' σ L)
    (D : Samples R (Fin m) (Fin n) → Law Bool) :
    NoisyEquations.adv ⟨unif _, σ', χ'⟩ D ^ 2 ≤ K * L * σ.ex fun s => χ.ex fun e => gap D s e ^ 2 :=
  calc NoisyEquations.adv ⟨unif _, σ', χ'⟩ D ^ 2
    _ = (σ'.ex fun s => χ'.ex fun e => gap D s e) ^ 2 := by
      simp only [Decision.adv, decision_def, gap, pr_bind', ex_bind', ex_pure', ex_sub, ex_const, ex_unif_pair, sq_abs,
        ex_comm (unif _) σ', ex_comm (unif _) χ']
    _ ≤ L * σ.ex fun s => (χ'.ex fun e => gap D s e) ^ 2 := secrets.sq_ex_le _
    _ ≤ L * σ.ex fun s => K * χ.ex fun e => gap D s e ^ 2 :=
      mul_le_mul_of_nonneg_left (ex_mono _ fun s => errors.sq_ex_le _) (zero_le_one.trans secrets.one_le)
    _ = _ := by rw [ex_const_mul]; ring

/-- **Theorem 6.4.** Make two error-free samples, and use them to measure the mean square of the gap. -/
theorem other_law : OtherLaw := by
  intro B R _ _ _ ρ n m c c' χ χ' σ K L res errors secrets coin basis
  have errorFree := ((error_free_samples B R n m 2 χ).1 ρ c' res basis).decision
  obtain ⟨W, program, measures⟩ := mean_square_gap B R (n + 2) m c coin
  have twoCalls : Reduces B (Plain R (n + 2) (m + 2) (withZeros χ 2)).adv (NoisyEquations.adv ⟨unif _, σ, χ'⟩) 1 2 _
      fun ε => √(2 * K * L * ε) := .one program fun D ε small => Real.le_sqrt_of_sq_le <|
    calc _ ≤ _ := OtherLaw.change_of_distribution errors secrets D
      _ ≤ K * L * (ε * 2) := mul_le_mul_of_nonneg_left ((div_le_iff₀ two_pos).1 ((measures _ χ D).trans small))
        (mul_nonneg (zero_le_one.trans errors.one_le) (zero_le_one.trans secrets.one_le))
      _ = 2 * K * L * ε := by ring
  exact (errorFree.trans twoCalls).cost (by cost)

/-- Conditioning on an event of probability `1 / K` has divergence `K`. -/
theorem other_law_conditioned : OtherLaw.Conditioned := fun B R _ _ _ ρ n m c c' χ _ K res pos likely coin basis =>
  (other_law B R ρ n m c c' χ _ _ K 1 res (.cond pos likely) (.self _) coin basis).le le_rfl le_rfl fun _ => by rw [mul_one]

/-- The numerical case: `K = 2`. -/
theorem other_law_sized : OtherLaw.Sized := by
  intro B _ E source likely coin basis
  refine (other_law_conditioned B _ 2 1022 2048 _ _ source.error E 2 (residue_zmod Nat.prime_two 15 rfl) two_pos likely
    coin basis).le le_rfl (by decide) fun ε => ?_
  rw [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self zero_le_two]

/-!
## Simple samplers, with one call

A cut Gaussian is a Gaussian minus its tails. So the reduction now and then plants a sample with an error from the tails,
and reverses the solver's answer. Whatever the solver does on large errors then cancels. The general case is the same.
Before its absolute value is taken, the advantage is a linear function of the error distribution. So the reduction may
use a mixture with negative weights. It draws a term with probability proportional to the absolute value of its weight,
and reverses the solver's answer if the weight is negative.
-/
namespace CheapSampler
variable {B : Operations} {R : Type} [CommRing R] [Fintype R] (ψ ψ' : Law R) (μ : R → ℝ) {β L θ : ℝ} {n m J c : ℕ}

/-- The shift by `t` has the weight `μ t`, and the point masses make up the remainder. -/
def weight : Term R → ℝ
  | (false, t) => μ t
  | (true, x) => ψ'.mass x - ∑ t, μ t * ψ.mass (x - t)

/-- With these weights, `ψ'` is a linear combination of shifts of `ψ` and point masses. -/
theorem shifts_and_point_masses (x : R) : ψ'.mass x = ∑ t, weight ψ ψ' μ t * (termLaw ψ t).mass x := by
  have shift (t : R) : (termLaw ψ (false, t)).mass x = ψ.mass (x - t) := by
    rw [termLaw, mass_map, mass_def]; exact pr_congr _ fun e => eq_sub_iff_add_eq.symm
  have point (y : R) : termLaw ψ (true, y) = pure y := Law.ext' fun F => by simp [termLaw]
  simp [Fintype.sum_prod_type, weight, shift, point, mass_pure]

/-- The reduction rarely runs out of error-free samples, by Markov's inequality for `θ` to the number of point masses. -/
theorem rarely_runs_out {ω : Law (Bool × Term R)} {ℓ : ℝ} (nonneg : 0 ≤ ℓ) (total : ℓ ≤ L)
    (points : ℓ * ω.pr (·.2.1) ≤ β) (hθ : 1 ≤ θ) :
    (ℓ ^ m * (ω.iid (Fin m)).pr fun τ => ¬ Enough J τ) ≤ (L + β * (θ - 1)) ^ m / θ ^ (J + 1) := by
  have markov := pr_many_le (ι := Fin m) ω (·.2.1) le_rfl hθ (J + 1)
  have := pr_nonneg ω (·.2.1)
  have excess : 0 ≤ θ - 1 := by linarith
  refine (mul_le_mul_of_nonneg_left ((pr_mono _ fun τ many => ?_).trans markov) (pow_nonneg nonneg _)).trans ?_
  · rw [Enough, count_all] at many
    exact not_le.1 many
  · rw [Fintype.card_fin, ← mul_div_assoc, ← mul_pow]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (pow_nonneg (by linarith) _)
    linarith [mul_le_mul_of_nonneg_right points excess]

variable {ψ ψ' μ} (remainder : ∑ x, |ψ'.mass x - ∑ t, μ t * ψ.mass (x - t)| ≤ β) (total : ∑ t, |μ t| + β ≤ L) (hθ : 1 ≤ θ)
include remainder total hθ

/-- Expanding the product `ψ' ^ m` shows that a mean under it is `ℓ ^ m` times a signed mean over the terms, where `ℓ` is
the sum of the absolute weights. The reduction sees all of that signed mean, except where it runs out of error-free
samples. -/
theorem mean_le {G : (Fin m → R) → ℝ} (bounded : ∀ e, |G e| ≤ 1) {ε : ℝ}
    (seen : |signedMean J (bySize (weight ψ ψ' μ)) ψ G| ≤ ε) :
    |(ψ'.iid (Fin m)).ex G| ≤ L ^ m * ε + (L + β * (θ - 1)) ^ m / θ ^ (J + 1) := by
  have nonneg : 0 ≤ ∑ t, |weight ψ ψ' μ t| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have le_L : ∑ t, |weight ψ ψ' μ t| ≤ L := by simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight]; linarith
  have points : (∑ t, |weight ψ ψ' μ t|) * (bySize (weight ψ ψ' μ)).pr (·.2.1) ≤ β := by
    rw [pr, ex_bySize]; simpa [Fintype.sum_prod_type, weight] using remainder
  rw [ex_iid_combination _ (shifts_and_point_masses ψ ψ' μ), abs_mul, abs_of_nonneg (pow_nonneg nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_le_signedMean J _ ψ bounded) (pow_nonneg nonneg _)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul (pow_le_pow_left₀ nonneg le_L _) seen (abs_nonneg _) (pow_nonneg (nonneg.trans le_L) _))
    (rarely_runs_out nonneg le_L points hθ)

/-- The reduction from an instance with `J` further error-free samples. For decision, `G` is the gap at a given error, and
for search it is the probability of success. -/
theorem negative_weights [Arith B R] (coins : ∀ p, Draws B (coin p) c) :
    ReducesBoth B (Plain R n (m + J) (withZeros (ψ.iid _) J)) (Plain R n m (ψ'.iid _))
      (steps := m * (2 * Fintype.card R * (c + 14)) + (m + J + 1) * (4 * n + 52))
      (bound := fun ε => L ^ m * ε + (L + β * (θ - 1)) ^ m / θ ^ (J + 1)) := by
  have draw : Draws B (bySize (weight ψ ψ' μ)) (2 * Fintype.card R * (c + 14)) := (bySize_steps _ coins).le (by cost)
  constructor
  · refine .one (distinguish_calls draw) fun D ε small => le_of_eq_of_le ?_
      (mean_le remainder total hθ (abs_gapAtError_le D) ((advantage_distinguish _ ψ D).symm.trans_le small))
    exact decision_adv_eq _ D
  · refine .one (find_calls draw) fun S ε small => le_trans ?_
      (mean_le remainder total hθ (abs_successAt_le S) ((advantage_find _ ψ S).trans small))
    exact (search_adv _ S).trans_le (le_abs_self _)

end CheapSampler

/-- **Theorem 6.5.** Make `J` error-free samples, and use them for the point masses. -/
theorem cheap_sampler : CheapSampler := fun B R _ _ _ n m J _ ψ _ _ _ _ _ remainder total few hθ coins =>
  have errorFree := (error_free_samples B R n m J (ψ.iid _)).2 few
  (errorFree.then (CheapSampler.negative_weights remainder total hθ coins)).cost (by cost)

open CheapSampler in
/-- The numerical case, with one shift for the cut Gaussian and three for the binomial distribution. -/
theorem cheap_sampler_sized : CheapSampler.Sized := by
  intro B _ ψ source coins
  have reduces {ψ' J factor} (suits : Suits ψ ψ' J factor) (few : J ≤ 106) :
      ReducesBoth B (Plain _ 1024 2048 (ψ.iid _)) (Plain _ (1024 + J) 2048 (ψ'.iid _)) (2 ^ 33)
        fun ε => factor * ε + 2⁻¹ ^ 128 := by
    obtain ⟨μ, β, L, θ, remainder, total, hθ, bound⟩ := suits
    refine (cheap_sampler B _ 1024 2048 J 1 ψ ψ' μ β L θ remainder total (by omega) hθ coins).round ?_ bound
    rw [ZMod.card]
    exact le_trans (b := 2 * 2048 * 2 ^ 16 * (1 + 17) + (2048 + 106 + 3) * (4 * 106 + 17) * (1024 + 106 + 7))
      (by gcongr) (by decide)
  exact ⟨reduces (cut_gaussian_suits source) (by decide), reduces (binomial_suits source) le_rfl⟩

/-- The two numbers that Section 2.2 starts from. -/
theorem gaussian_tails : GaussianTails := ⟨GaussianTails.standard_deviation, GaussianTails.some_error⟩

end
end Toolkit
