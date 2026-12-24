import Shared.Quantum.Entropy.Basic
import Shared.Probability.Concentration.Hoeffding

/-! # Many copies of a state, and the typical projector

Nearly all the weight of `N` copies of `ρ` lies on eigenvalues close to 2^(−N S(ρ)) (Schumacher). This is the law of large numbers
for the logarithm of a random eigenvalue. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Filter
open scoped ComplexOrder Topology

section Families
variable {α : Type} [Fintype α] [DecidableEq α] {ι : α → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {ρ U : ∀ a, Op (ι a)}

theorem isDiagonalization_tensorPi {d : ∀ a, ι a → ℝ} (h : ∀ a, (ρ a).IsDiagonalization (U a) (d a)) :
    (tensorPi ρ).IsDiagonalization (tensorPi U) fun x => ∏ a, d a (x a) := by
  refine ⟨isUnitary_iff_mem.1 (isIsometry_tensorPi fun a => (h a).conjTranspose_mul_self), ?_⟩
  have diag : (diagonal fun x : ∀ a, ι a => ((∏ a, d a (x a) : ℝ) : ℂ)) = tensorPi fun a => diagonal fun i => (d a i : ℂ) := by
    ext y x
    by_cases e : y = x
    · subst e; simp [tensorPi_apply]
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 e
      rw [diagonal_apply_ne _ e, tensorPi_apply, eq_comm]
      exact prod_eq_zero (mem_univ a) (ite_eq_right ha)
  rw [RCLike.ofReal_eq_complex_ofReal, diag, conjTranspose_tensorPi, tensorPi_mul, tensorPi_mul]
  exact congrArg tensorPi (funext fun a => (h a).eq)

/-- The distribution of a random eigenvector. -/
def IsDensity.spectrumLaw {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Op ι} (h : IsDensity ρ) : Law ι :=
  .ofFinset univ h.isHermitian.eigenvalues (fun i _ => h.eigenvalues_nonneg i) h.sum_eigenvalues

theorem IsDensity.mass_spectrumLaw {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Op ι} (h : IsDensity ρ) (i : ι) :
    h.spectrumLaw.mass i = h.isHermitian.eigenvalues i := (Law.mass_ofFinset ..).trans (ite_eq_left (mem_univ i))

/-- The spectrum of a product state is the product of the spectra. -/
theorem isDiagonalization_tensorPi_mass (h : ∀ a, IsDensity (ρ a)) :
    (tensorPi ρ).IsDiagonalization (tensorPi fun a => (h a).isHermitian.eigenvectors) (Law.pi fun a => (h a).spectrumLaw).mass :=
  (isDiagonalization_tensorPi fun a => (h a).isHermitian.isDiagonalization).congr fun x => by
    simp only [Law.mass_pi, IsDensity.mass_spectrumLaw]

theorem vonNeumannEntropy_tensorPi (h : ∀ a, IsDensity (ρ a)) : vonNeumannEntropy (tensorPi ρ) = ∑ a, vonNeumannEntropy (ρ a) := by
  rw [vonNeumannEntropy_eq_sum (isDiagonalization_tensorPi_mass h), ← Law.ex_eq_sum_mass,
    Law.ex_congr_support _ (ψ := fun x => ∑ a, Real.logb 2 ((h a).spectrumLaw.mass (x a))) fun x hx => by
      rw [Law.mass_pi, Real.logb_prod _ _ fun a _ => Law.mem_support.1 (Law.mem_support_pi.1 hx a)],
    Law.ex_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Law.ex_pi_apply (fun a => (h a).spectrumLaw) a fun i => Real.logb 2 ((h a).spectrumLaw.mass i), Law.ex_eq_sum_mass]
  simp only [IsDensity.mass_spectrumLaw, vonNeumannEntropy_eq_sum_eigenvalues (h a).isHermitian]

end Families

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Op ι} {l u : ℝ}

/-! ## The projector on the eigenvalues in an interval -/

/-- The spectral projector of `ρ` for the eigenvalues from `l` to `u`. -/
def spectralWindow (ρ : Op ι) (l u : ℝ) : Op ι := cfc (fun x => if l ≤ x ∧ x ≤ u then 1 else 0) ρ

theorem isProjection_spectralWindow (h : ρ.IsHermitian) (l u : ℝ) : IsStarProjection (spectralWindow ρ l u) :=
  ⟨(h.cfc_mul _ _).symm.trans (_root_.cfc_congr fun x _ => by split_ifs <;> simp), cfc_predicate _ _⟩

theorem spectralWindow_mul_comm (h : ρ.IsHermitian) (l u : ℝ) : spectralWindow ρ l u * ρ = ρ * spectralWindow ρ l u :=
  h.commute_cfc (Commute.refl ρ) _

theorem expectation_spectralWindow {U : Op ι} {d : ι → ℝ} (h : ρ.IsDiagonalization U d) (l u : ℝ) :
    expectation (spectralWindow ρ l u) ρ = ∑ i, (if l ≤ d i ∧ d i ≤ u then 1 else 0) * d i := by
  rw [expectation, spectralWindow, ← RCLike.re_to_complex, ((h.cfc _).mul h).re_trace_eq]

/-- Π ρ ≤ u Π. -/
theorem spectralWindow_mul_le (h : ρ.IsHermitian) (l u : ℝ) : (u • spectralWindow ρ l u - spectralWindow ρ l u * ρ).PosSemidef :=
  (((h.isDiagonalization_cfc _).smul u).sub ((h.isDiagonalization_cfc _).mul h.isDiagonalization)).posSemidef_iff.2 fun i => by
    split_ifs with e <;> simp_all

/-- l Π ≤ Π ρ. -/
theorem le_spectralWindow_mul (h : ρ.IsHermitian) (l u : ℝ) : (spectralWindow ρ l u * ρ - l • spectralWindow ρ l u).PosSemidef :=
  (((h.isDiagonalization_cfc _).mul h.isDiagonalization).sub ((h.isDiagonalization_cfc _).smul l)).posSemidef_iff.2 fun i => by
    split_ifs with e <;> simp_all

/-- The rank of Π is at most 1 / l. -/
theorem mul_trace_spectralWindow_le (h : IsDensity ρ) (l u : ℝ) : l * (spectralWindow ρ l u).trace.re ≤ 1 := by
  refine (congrArg (l * ·) (h.isHermitian.re_trace_cfc _)).trans_le ((mul_sum _ _ _).trans_le
    ((sum_le_sum fun i _ => ?_).trans h.sum_eigenvalues.le))
  split_ifs with e
  · simpa using e.1
  · simpa using h.eigenvalues_nonneg i

/-! ## The typical projector -/

/-- The projector on the eigenvalues of `N` copies of `ρ` that lie between 2^(−N (S(ρ) + δ)) and 2^(−N (S(ρ) − δ)). -/
def typicalProjector (ρ : Op ι) (δ : ℝ) (N : ℕ) : Op (Fin N → ι) :=
  spectralWindow (tensorPi fun _ : Fin N => ρ) (2 ^ (-(N * (vonNeumannEntropy ρ + δ)))) (2 ^ (-(N * (vonNeumannEntropy ρ - δ))))

/-- The weight outside the typical subspace is exponentially small. -/
theorem exists_le_expectation_typicalProjector (h : IsDensity ρ) {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∀ N : ℕ,
    1 - 2 * Real.exp (-(c * N)) ≤ expectation (typicalProjector ρ δ N) (tensorPi fun _ : Fin N => ρ) := by
  let X (i : ι) : ℝ := -Real.logb 2 (h.isHermitian.eigenvalues i)
  have mean : h.spectrumLaw.ex X = vonNeumannEntropy ρ := by
    simp only [Law.ex_eq_sum_mass, h.mass_spectrumLaw, X, mul_neg, sum_neg_distrib,
      vonNeumannEntropy_eq_sum_eigenvalues h.isHermitian]
  obtain ⟨B, pos, bounded⟩ : ∃ B > 0, ∀ i, -B ≤ X i ∧ X i ≤ B := ⟨∑ i, |X i| + 1,
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => abs_nonneg _) one_pos,
    fun i => abs_le.1 ((single_le_sum (fun j _ => abs_nonneg (X j)) (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))⟩
  refine ⟨2 * δ ^ 2 / (B + B) ^ 2, by positivity, fun N => ?_⟩
  have d := isDiagonalization_tensorPi_mass fun _ : Fin N => h
  have tail : ((Law.pi fun _ : Fin N => h.spectrumLaw).pr fun x => δ ≤ |(∑ i, X (x i)) / N - vonNeumannEntropy ρ|) ≤
      2 * Real.exp (-(2 * δ ^ 2 / (B + B) ^ 2 * N)) := by
    have := Law.hoeffding_mean (ι := Fin N) (μ := h.spectrumLaw) (X := X) bounded hδ.le
    rwa [mean, Fintype.card_fin, sub_neg_eq_add, mul_right_comm, mul_div_right_comm] at this
  have logs : ∀ x ∈ (Law.pi fun _ : Fin N => h.spectrumLaw).support,
      Real.logb 2 ((Law.pi fun _ : Fin N => h.spectrumLaw).mass x) = -(N * ((∑ i, X (x i)) / N)) := fun x hx => by
    rw [Law.mass_pi, Real.logb_prod _ _ fun a _ => Law.mem_support.1 (Law.mem_support_pi.1 hx a)]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]; simp [X, h.mass_spectrumLaw]
  generalize (Law.pi fun _ : Fin N => h.spectrumLaw) = μ at d tail logs
  refine (sub_le_sub_left tail 1).trans ?_
  rw [typicalProjector, expectation_spectralWindow d, ← Law.pr_not, Law.pr, Law.ex_eq_sum_mass]
  refine sum_le_sum fun x _ => ?_
  rcases (μ.mass_nonneg x).eq_or_lt with e | hx
  · simp [← e]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hx.le
  by_cases far : δ ≤ |(∑ i, X (x i)) / N - vonNeumannEntropy ρ|
  · rw [ite_eq_right (not_not.2 far)]; split_ifs <;> norm_num
  · obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 far)
    rw [ite_eq_left far, ite_eq_left]
    rw [← Real.le_logb_iff_rpow_le one_lt_two hx, ← Real.logb_le_iff_le_rpow one_lt_two hx, logs x (Law.mem_support.2 hx.ne')]
    constructor <;> exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) N.cast_nonneg)

theorem tendsto_expectation_typicalProjector (h : IsDensity ρ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N => expectation (typicalProjector ρ δ N) (tensorPi fun _ : Fin N => ρ)) atTop (𝓝 1) := by
  obtain ⟨c, hc, bound⟩ := exists_le_expectation_typicalProjector h hδ
  have limit : Tendsto (fun N : ℕ => 1 - 2 * Real.exp (-c) ^ N) atTop (𝓝 (1 - 2 * 0)) := tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc))))
  rw [mul_zero, sub_zero] at limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le limit tendsto_const_nhds (fun N => ?_) fun N => ?_
  · simpa only [← Real.exp_nat_mul, mul_neg, mul_comm c] using bound N
  · have d := isDiagonalization_tensorPi_mass fun _ : Fin N => h
    exact ((isEffect_of_isProjection (isProjection_spectralWindow d.isHermitian _ _)).expectation_le_trace
      (d.posSemidef_iff.2 (Law.mass_nonneg _))).trans (d.re_trace_eq.trans (Law.sum_mass _)).le

end Shared.Quantum
