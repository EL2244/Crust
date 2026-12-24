import Forrelation.Background.Subcubes

/-!
# Biased bits (Lemma 6.1)

A biased sign is a mixture of a uniform sign and a fixed one. So the mean of `F` over independent signs with means `z` is the
average, over a random restriction, of its uniform mean on a subcube. Put `Ψ` in the place of that uniform mean. The result
is a polynomial in `z`, which the paper calls `F⁺`, and its derivatives are averages of the differences of `Ψ`.
-/

noncomputable section
namespace Forrelation
open Finset Function
open Complexity (Restriction)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## The multilinear extension -/

/-- The probability of `x`, if its signs are independent with means `z`. -/
def biasedMass (z : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, (1 + bitSign (x i) * z i) / 2

/-- The multilinear extension of `F`: its mean over independent signs with means `z`. -/
def multilinear (F : (ι → Bool) → ℝ) (z : ι → ℝ) : ℝ := ∑ x, biasedMass z x * F x

omit [DecidableEq ι] in
theorem biasedMass_nonneg {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) (x : ι → Bool) : 0 ≤ biasedMass z x :=
  prod_nonneg fun i _ => by
    obtain ⟨lower, upper⟩ := abs_le.1 (hz i)
    rcases bitSign_eq_or (x i) with e | e <;> rw [e] <;> linarith

theorem multilinear_chi (S : Finset ι) (z : ι → ℝ) : multilinear (Cube.chi S) z = ∏ i ∈ S, z i := by
  have overAll (f : ι → ℝ) : ∏ i ∈ S, f i = ∏ i, if i ∈ S then f i else 1 := by simp
  simp only [multilinear, biasedMass, Cube.chi, overAll, ← prod_mul_distrib]
  rw [← Fintype.prod_sum fun i (b : Bool) => (1 + bitSign b * z i) / 2 * if i ∈ S then bitSign b else 1]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, bitSign_true, bitSign_false]
  split_ifs <;> ring

theorem sum_biasedMass (z : ι → ℝ) : ∑ x, biasedMass z x = 1 := by
  simpa [multilinear] using multilinear_chi ∅ z

/-! ## Biased bits as a random restriction -/

/-- A sign with mean `a` is left free with probability `η`, and is otherwise fixed, with these probabilities. -/
def biasFactor (η a : ℝ) (s : Option Bool) : ℝ := (if s = none then η else (1 - η) / 2) + a * signFactor s

/-- The mean of `Ψ` over the random restriction that gives the signs the means `z`. -/
def biasedMean (η : ℝ) (Ψ : Restriction ι → ℝ) (z : ι → ℝ) : ℝ := restrictionSum (fun i => biasFactor η (z i)) Ψ

variable {η : ℝ} {z : ι → ℝ} {Ψ : Restriction ι → ℝ}

theorem biasFactor_nonneg {a : ℝ} (hη : 0 ≤ η) (ha : |a| ≤ 1 - η) (s : Option Bool) : 0 ≤ biasFactor η a s := by
  obtain ⟨lower, upper⟩ := abs_le.1 ha
  rcases s with _ | _ | _ <;> simp [biasFactor, signFactor] <;> linarith

theorem biasedMean_const (c : ℝ) : biasedMean η (fun _ => c) z = c := by
  have total (a : ℝ) : ∑ s, biasFactor η a s * 1 = 1 := by simp [biasFactor, signFactor]; ring
  have one := restrictionSum_prod (c := fun i => biasFactor η (z i)) fun _ _ => 1
  simp only [total, prod_const_one] at one
  simpa only [mul_one, one, biasedMean] using restrictionSum_const_mul (c := fun i => biasFactor η (z i)) (H := fun _ => 1) c

/-- Restricting at random, and then setting the free variables uniformly, gives independent signs with means `z`. -/
theorem biasedMean_meanOn (F : (ι → Bool) → ℝ) : biasedMean η (meanOn F) z = multilinear F z := by
  let bit (s : Option Bool) : Law Bool := law s.getD
  have mean : meanOn F = fun ρ => ∑ x, F x * ∏ i, (bit (ρ i)).mass (x i) := funext fun ρ => by
    have independent : law ρ.fill = Law.pi fun i => bit (ρ i) := law_pi_eq_pi fun i => (ρ i).getD
    simp only [meanOn, ← ex_law, independent]
    simp only [Law.ex_eq_sum_mass, Law.mass_pi, mul_comm]
  have oneBit (a : ℝ) (b : Bool) : ∑ s, biasFactor η a s * (bit s).mass b = (1 + bitSign b * a) / 2 := by
    simp only [sum_states, bit, Law.mass_def, pr_law]
    cases b <;> simp [Law.pr_eq, ex_unif_bool, biasFactor, signFactor] <;> ring
  rw [biasedMean, mean, restrictionSum_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [restrictionSum_const_mul, restrictionSum_prod fun i s => (bit s).mass (x i), mul_comm]
  simp only [oneBit, biasedMass]

/-- **Lemma 6.1, first claim.** If `Ψ` is close to the mean of `F` on every subcube, then `F⁺` is close to `F`. -/
theorem biasedMean_sub_multilinear (hη : 0 ≤ η) (hz : ∀ i, |z i| ≤ 1 - η) {F : (ι → Bool) → ℝ} {ε : ℝ}
    (close : ∀ ρ, Ψ ρ - meanOn F ρ ∈ Set.Icc 0 ε) : biasedMean η Ψ z - multilinear F z ∈ Set.Icc 0 ε := by
  have nonneg (i) := biasFactor_nonneg hη (hz i)
  rw [← biasedMean_meanOn (η := η), biasedMean, biasedMean, ← restrictionSum_sub]
  exact ⟨(biasedMean_const 0).ge.trans (restrictionSum_mono nonneg fun ρ => (close ρ).1),
    (restrictionSum_mono nonneg fun ρ => (close ρ).2).trans_eq (biasedMean_const ε)⟩

/-- The partial derivative of `F⁺` in `zᵢ` is the mean of the difference of `Ψ` in `i`, divided by `η`. -/
theorem hasDerivAt_biasedMean (hη : η ≠ 0) (Ψ : Restriction ι → ℝ) {z : ℝ → ι → ℝ} {z' : ι → ℝ} {t : ℝ}
    (hz : ∀ i, HasDerivAt (z · i) (z' i) t) :
    HasDerivAt (fun t => biasedMean η Ψ (z t)) (∑ i, z' i / η * biasedMean η (difference i Ψ) (z t)) t := by
  refine (hasDerivAt_restrictionSum (c := fun t i => biasFactor η (z t i))
    (fun i s => ((hz i).mul_const (signFactor s)).const_add _) Ψ).congr_deriv (sum_congr rfl fun i _ => ?_)
  rw [biasedMean, restrictionSum_difference, show biasFactor η (z t i) none = η by simp [biasFactor, signFactor],
    ← mul_assoc, div_mul_cancel₀ _ hη]
  simp only [restrictionSum, prod_update_factor, mul_sum, mul_assoc]

/-- **Lemma 6.1, second claim.** The left side is `η²` times the sum of the absolute values of the second derivatives of
`F⁺`. -/
theorem sum_abs_biasedMean_difference_le (hη : 0 ≤ η) (hz : ∀ i, |z i| ≤ 1 - η) {M : ℝ}
    (small : ∀ ρ, ∑ i, ∑ j, |difference i (difference j Ψ) ρ| ≤ M) :
    ∑ i, ∑ j, |biasedMean η (difference i (difference j Ψ)) z| ≤ M :=
  have nonneg (i) := biasFactor_nonneg hη (hz i)
  calc _ ≤ ∑ i, ∑ j, biasedMean η (fun ρ => |difference i (difference j Ψ) ρ|) z :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => abs_restrictionSum_le nonneg fun _ => le_rfl
    _ = biasedMean η (fun ρ => ∑ i, ∑ j, |difference i (difference j Ψ) ρ|) z := by
        simp only [biasedMean, restrictionSum_sum]
    _ ≤ M := (restrictionSum_mono nonneg small).trans_eq (biasedMean_const M)

end Forrelation
