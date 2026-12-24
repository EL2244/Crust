import SparseSearchToDecision.Estimator.Assignments
import SparseSearchToDecision.Statistic.Immunity
import SparseSearchToDecision.Vote

/-!
# Likelihood ratios (Section 7.1)

The planted distribution `μ_x` has density `1 + φ` with respect to the null distribution `ν`. The product `ρ_S` of these
densities over the written samples turns a mean over planted samples into a mean over null samples, in which the samples
come first and the key second. If the written samples contain no cover, then `ρ_S` has mean 1 over the keys. It is then
the density of the posterior distribution of the key.
-/

noncomputable section
namespace SparseSearchToDecision.Statistic
open Complexity Cryptography Finset Function

variable {ι : Type} {n k t : ℕ}

/-! ## Functions of few samples -/

theorem dependsOn_comp {Z : Type} {S : Set ι} {f : (ι → Z) → ℝ} (op : ℝ → ℝ) (hf : DependsOn f S) :
    DependsOn (fun z => op (f z)) S :=
  fun _ _ same => congrArg op (hf same)

theorem dependsOn_mul {Z : Type} {S : Set ι} {f g : (ι → Z) → ℝ} (hf : DependsOn f S) (hg : DependsOn g S) :
    DependsOn (fun z => f z * g z) S :=
  fun _ _ same => congrArg₂ (· * ·) (hf same) (hg same)

theorem dependsOn_coverFree (t : ℕ) (S : Finset ι) (a : Tuple n k) :
    DependsOn (fun z => ind (CoverFree t S a z)) S :=
  fun _ _ same => congrArg ind (propext (coverFree_congr fun i hi => congrArg Prod.fst (same i hi)))

/-! ## One sample -/

section OneSample
variable (P : Predicate k)

/-- The paper's `C_P`: one over the probability of the rarer label. -/
def rarity : ℝ := max ((nullLabel P).mass 0)⁻¹ ((nullLabel P).mass 1)⁻¹

theorem inv_mass_le_rarity (y : F2) : ((nullLabel P).mass y)⁻¹ ≤ rarity P := by
  obtain rfl | rfl := F2.eq_zero_or_one y
  exacts [le_max_left _ _, le_max_right _ _]

theorem rarity_nonneg : 0 ≤ rarity P := (inv_nonneg.2 (Law.mass_nonneg _ _)).trans (inv_mass_le_rarity P 0)

/-- The paper's `φ(x, z)`. The sample `z` is `1 + φ` times as likely under the key `x` as under the null
distribution. -/
def deviation (z : Sample n k) (x : Str n) : ℝ := -bitSign z.2 / (nullLabel P).mass z.2 * excess P (x ∘ z.1)

theorem abs_deviation_le (z : Sample n k) (x : Str n) : |deviation P z x| ≤ rarity P := by
  have nonneg := (nullLabel P).mass_nonneg z.2
  rw [deviation, abs_mul, abs_div, abs_neg, abs_bitSign, abs_of_nonneg nonneg, one_div]
  exact (mul_le_of_le_one_right (inv_nonneg.2 nonneg) (abs_excess_le P _)).trans (inv_mass_le_rarity P _)

theorem mass_label (z : Sample n k) (x : Str n) :
    (P (x ∘ z.1)).mass z.2 = (nullLabel P).mass z.2 * (1 + deviation P z x) := by
  by_cases possible : z.2 ∈ (nullLabel P).support
  · rw [deviation, mul_add, ← mul_assoc, mul_div_cancel₀ _ (Law.mem_support.1 possible), Law.mass_def, Law.mass_def,
      pr_eq_of_meanSign _ z.2, pr_eq_of_meanSign _ z.2, meanSign_eq, meanSign_eq, excess]
    ring
  · rw [Law.mass_eq_zero possible, zero_mul]
    exact Law.mass_eq_zero fun occurs => possible (Law.mem_support_bind.2 ⟨_, mem_support_unif _, occurs⟩)

theorem one_add_deviation_nonneg (z : Sample n k) (x : Str n) : 0 ≤ 1 + deviation P z x := by
  obtain zero | pos := ((nullLabel P).mass_nonneg z.2).eq_or_lt
  · simp [deviation, ← zero]
  · exact nonneg_of_mul_nonneg_right (mass_label P z x ▸ Law.mass_nonneg _ _) pos

theorem mass_sample [NeZero n] (model : Positions) (x : Str n) (z : Sample n k) :
    (model.sample P x).mass z = (model.nullSample P n).mass z * (1 + deviation P z x) := by
  rw [Positions.nullSample, Law.mass_prod, mul_assoc, ← mass_label, Positions.sample, Law.mass_bind, Law.ex_eq_sum_mass,
    Fintype.sum_eq_single z.1]
  · exact congrArg _ (Law.mass_map_of_injective _ (fun _ _ same => congrArg Prod.snd same) z.2)
  · intro a other
    rw [Law.mass_map, Law.pr_eq_zero _ fun y same => other (congrArg Prod.fst same), mul_zero]

end OneSample

/-! ## Several samples -/

section SeveralSamples
variable (P : Predicate k) (S : Finset ι) (z : ι → Sample n k) (x : Str n)

/-- The paper's `φ_S`. -/
def jointDeviation : ℝ := ∏ i ∈ S, deviation P (z i) x

/-- The paper's `ρ_S`: the likelihood ratio of the samples in `S`. -/
def likelihood : ℝ := ∏ i ∈ S, (1 + deviation P (z i) x)

theorem likelihood_eq_sum : likelihood P S z x = ∑ J ∈ S.powerset, jointDeviation P J z x := prod_one_add S

theorem likelihood_nonneg : 0 ≤ likelihood P S z x := prod_nonneg fun i _ => one_add_deviation_nonneg P (z i) x

theorem abs_jointDeviation_le : |jointDeviation P S z x| ≤ rarity P ^ #S := by
  rw [jointDeviation, abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_deviation_le P (z i) x

/-- As a function of the key, `φ_S` is a multiple of the product of the `P(x_a) - p`. -/
theorem jointDeviation_eq_mul : ∃ c, ∀ x, jointDeviation P S z x = c * ∏ i ∈ S, excess P (x ∘ (z i).1) :=
  ⟨∏ i ∈ S, -bitSign (z i).2 / (nullLabel P).mass (z i).2, fun _ => prod_mul_distrib⟩

theorem dependsOn_jointDeviation : DependsOn (jointDeviation P S · x) S :=
  fun _ _ same => prod_congr rfl fun i hi => by rw [same i hi]

theorem dependsOn_likelihood : DependsOn (likelihood P S · x) S :=
  fun _ _ same => prod_congr rfl fun i hi => by rw [same i hi]

private theorem deviation_few_bits {i : ι} (hi : i ∈ S) :
    DependsOn (deviation P (z i)) (positions (Prod.fst ∘ z) S) := by
  intro x y same
  have same_bits : x ∘ (z i).1 = y ∘ (z i).1 := funext fun e => same _ (mem_positions.2 ⟨i, hi, e, rfl⟩)
  rw [deviation, deviation, same_bits]

theorem jointDeviation_few_bits : DependsOn (jointDeviation P S z) (positions (Prod.fst ∘ z) S) :=
  fun _ _ same => prod_congr rfl fun _ hi => deviation_few_bits P S z hi same

theorem likelihood_few_bits : DependsOn (likelihood P S z) (positions (Prod.fst ∘ z) S) :=
  fun _ _ same => prod_congr rfl fun _ hi => by rw [deviation_few_bits P S z hi same]

end SeveralSamples

/-- The paper's `⟨ρ_S g⟩`. If the samples in `S` contain no cover, this is the mean of `g` over the keys, given those
samples. -/
def posteriorMean (P : Predicate k) (S : Finset ι) (g : Str n → (ι → Sample n k) → ℝ) (z : ι → Sample n k) : ℝ :=
  (unif (Str n)).ex fun x => likelihood P S z x * g x z

theorem dependsOn_posteriorMean {P : Predicate k} {S U : Finset ι} {g : Str n → (ι → Sample n k) → ℝ} (sub : U ⊆ S)
    (few : ∀ x, DependsOn (g x) S) : DependsOn (posteriorMean P U g) S :=
  fun _ _ same => Law.ex_congr _ fun x => dependsOn_mul ((dependsOn_likelihood P U x).mono sub) (few x) same

/-! ## Written samples without a cover -/

section Posterior
variable {P : Predicate k} {S : Finset ι} {a : Tuple n k} {z : ι → Sample n k}

/-- Equation (7.3). Written samples without a cover are as likely for a uniform key as under the null distribution. -/
theorem ex_likelihood (immune : CorrelationImmune (t - 1) P) (free : CoverFree t S a z) :
    (unif (Str n)).ex (likelihood P S z) = 1 := by
  have vanishes (J : Finset ι) (hJ : J ∈ S.powerset) (nonempty : J ≠ ∅) :
      (unif (Str n)).ex (jointDeviation P J z) = 0 := by
    have within : J.map Embedding.some ⊆ insertNone S := fun _ mem =>
      let ⟨_, hi, eq⟩ := mem_map.1 mem
      eq ▸ some_mem_insertNone.2 (mem_powerset.1 hJ hi)
    have no_cover : ¬IsCover t (fun i => (z i).1) J := fun cover => free _ within ((isCover_map _).2 cover)
    obtain ⟨c, multiple⟩ := jointDeviation_eq_mul P J z
    rw [Law.ex_congr _ multiple, Law.ex_const_mul, immune.ex_prod_eq_zero (nonempty_iff_ne_empty.2 nonempty) no_cover,
      mul_zero]
  rw [Law.ex_congr _ (likelihood_eq_sum P S z), Law.ex_sum, sum_eq_single_of_mem ∅ (empty_mem_powerset S) vanishes]
  exact Law.ex_one _

/-- Without a cover, the written samples carry no information about the label of the target. -/
theorem ex_excess_mul_likelihood (immune : CorrelationImmune (t - 1) P) (free : CoverFree t S a z) :
    ((unif (Str n)).ex fun x => excess P (x ∘ a) * likelihood P S z x) = 0 := by
  simp only [likelihood_eq_sum, mul_sum, Law.ex_sum]
  refine sum_eq_zero fun J hJ => ?_
  have uncorrelated := immune.ex_prod_eq_zero insertNone_nonempty (free _ (insertNone.monotone (mem_powerset.1 hJ)))
  simp only [prod_insertNone, withTarget_none, withTarget_some] at uncorrelated
  obtain ⟨c, multiple⟩ := jointDeviation_eq_mul P J z
  simp only [multiple, mul_left_comm _ c, Law.ex_const_mul, uncorrelated, mul_zero]

variable (immune : CorrelationImmune (t - 1) P) (free : CoverFree t S a z)

/-- The law of the key, given written samples that contain no cover. -/
def posterior : Law (Str n) :=
  (unif (Str n)).tilt (likelihood P S z) (likelihood_nonneg P S z) (ex_likelihood immune free)

theorem posteriorMean_eq (g : Str n → (ι → Sample n k) → ℝ) :
    posteriorMean P S g z = (posterior immune free).ex fun x => g x z :=
  (Law.ex_tilt _ _ _ _ _).symm

/-- Its density depends only on the bits of the key in the written tuples. -/
theorem posterior_few_bits : DependsOn (posterior immune free).mass (positions (Prod.fst ∘ z) S) := by
  intro x y same
  simp only [posterior, Law.mass_tilt, mass_unif, likelihood_few_bits P S z same]

end Posterior

/-! ## The change of measure -/

variable [Fintype ι] [NeZero n] (model : Positions) (P : Predicate k) {S : Finset ι}

/-- For a function that reads all the tuples but only the labels in `S`, the likelihood ratio is `ρ_S`. -/
theorem ex_planted_eq (x : Str n) {g : (ι → Sample n k) → ℝ}
    (few_labels : ∀ z z', (∀ i, (z i).1 = (z' i).1) → (∀ i ∈ S, z i = z' i) → g z = g z') :
    ((model.sample P x).iid ι).ex g = ((model.nullSample P n).iid ι).ex fun z => likelihood P S z x * g z := by
  classical
  let hybrid (i : ι) : Law (Sample n k) := if i ∈ S then model.sample P x else model.nullSample P n
  let forget (i : ι) (z : Sample n k) : Sample n k := if i ∈ S then z else (z.1, 0)
  have ignores (μ : ι → Law (Sample n k)) : (Law.pi μ).ex g = (Law.pi fun i => (μ i).map (forget i)).ex g := by
    rw [Law.pi_map, Law.ex_map]
    exact Law.ex_congr _ fun z =>
      few_labels _ _ (fun i => by by_cases hi : i ∈ S <;> simp [forget, hi]) fun i hi => (ite_eq_left hi).symm
  have alike (i : ι) : (model.sample P x).map (forget i) = (hybrid i).map (forget i) := by
    by_cases hi : i ∈ S
    · simp only [hybrid, ite_eq_left hi]
    · simp only [hybrid, forget, ite_eq_right hi]
      exact congrArg (·.map (·, (0 : F2))) ((model.sample_map_fst P x).trans (model.nullSample_map_fst P).symm)
  have density (z : ι → Sample n k) :
      (Law.pi hybrid).mass z = ((model.nullSample P n).iid ι).mass z * likelihood P S z x := by
    rw [Law.mass_pi, Law.mass_pi, likelihood, ← Fintype.prod_ite_mem S, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hybrid, hi, mass_sample]
  calc ((model.sample P x).iid ι).ex g = (Law.pi hybrid).ex g := by rw [ignores, ignores hybrid, funext alike]
    _ = _ := by simp only [Law.ex_eq_sum_mass, density, mul_assoc]

/-- The mean over a uniform key `x` and independent samples `z i` for that key. -/
def plantedMean (g : Str n → (ι → Sample n k) → ℝ) : ℝ :=
  (unif (Str n)).ex fun x => ((model.sample P x).iid ι).ex fun z => g x z

variable {model P} {g : Str n → (ι → Sample n k) → ℝ} {f : (ι → Sample n k) → ℝ}

/-- Equation (7.2), for a function of the key and of the samples in `S`. -/
theorem plantedMean_eq (few : ∀ x, DependsOn (g x) S) :
    plantedMean model P g = ((model.nullSample P n).iid ι).ex fun z => posteriorMean P S g z :=
  (Law.ex_congr _ fun x => ex_planted_eq model P x fun _ _ _ same => few x same).trans (Law.ex_comm _ _ _)

/-- Against a function of the samples in `S` alone, only the posterior mean matters. -/
theorem plantedMean_mul (few : ∀ x, DependsOn (g x) S) (few' : DependsOn f S) :
    (plantedMean model P fun x z => g x z * f z) =
      ((model.nullSample P n).iid ι).ex fun z => posteriorMean P S g z * f z := by
  rw [plantedMean_eq fun x => dependsOn_mul (few x) few']
  simp only [posteriorMean, ← mul_assoc, Law.ex_mul_const]

/-- Away from covers, a few planted samples are distributed like null samples. -/
theorem plantedMean_coverFree (immune : CorrelationImmune (t - 1) P) (a : Tuple n k) (few : DependsOn f S) :
    (plantedMean model P fun _ z => ind (CoverFree t S a z) * f z) =
      ((model.nullSample P n).iid ι).ex fun z => ind (CoverFree t S a z) * f z := by
  rw [plantedMean_eq fun _ => dependsOn_mul (dependsOn_coverFree t S a) few]
  refine Law.ex_congr _ fun z => ?_
  by_cases free : CoverFree t S a z
  · rw [posteriorMean_eq immune free, Law.ex_const]
  · simp [posteriorMean, free]

end SparseSearchToDecision.Statistic
