import Shared.Quantum.Entropy.Concavity
import Shared.Quantum.Entropy.Pinsker
import Shared.Quantum.Mixed.Laws
import Shared.Probability.Basic

/-!
# The entropy of unnormalized states

These are the textbook facts behind the decoy lemma. Pinsker's inequality says that an ensemble with little Holevo
information is close to a product. And a channel that almost always applies the same operator adds little entropy.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Matrix Shared.Quantum
open scoped ComplexOrder
variable {Z Z' α : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] {ρ τ : Op Z}

/-- The von Neumann entropy, in nats, of the normalized state, times the trace of `ρ`. Summed over the branches of an
experiment, this is the entropy conditioned on the branch. -/
def entropy (ρ : Op Z) : ℝ := Real.log 2 * vonNeumannEntropy ρ + ρ.trace.re * Real.log ρ.trace.re

theorem entropy_smul (h : ρ.IsHermitian) (c : ℝ) : entropy (c • ρ) = c * entropy ρ := by
  rw [entropy, entropy, vonNeumannEntropy_smul h, show (c • ρ).trace.re = c * ρ.trace.re by simp,
    ← Real.logb_mul_log (x := c * ρ.trace.re) one_lt_two, ← Real.logb_mul_log (x := ρ.trace.re) one_lt_two]
  linear_combination Real.log 2 * mul_mul_logb_mul c ρ.trace.re

theorem entropy_nonneg (h : ρ.PosSemidef) : 0 ≤ entropy ρ := by
  rw [entropy, ← Real.logb_mul_log (x := ρ.trace.re) one_lt_two]
  linarith [mul_le_mul_of_nonneg_left (neg_trace_mul_logb_le h) (Real.log_nonneg one_le_two)]

theorem entropy_mul_conjTranspose (M : Matrix Z' Z ℂ) : entropy (M * Mᴴ) = entropy (Mᴴ * M) := by
  rw [entropy, entropy, vonNeumannEntropy_mul_conjTranspose, trace_mul_comm]

/-- A pure state has no entropy. -/
theorem entropy_ketbra (ψ : Ket Z) : entropy (ketbra ψ ψ) = 0 := by
  let M : Matrix Z Unit ℂ := of fun z _ => ψ z
  have outer : ketbra ψ ψ = M * Mᴴ := by ext; simp [M, ketbra_apply, Matrix.mul_apply]
  have inner : Mᴴ * M = diagonal fun _ => ((normSq ψ : ℝ) : ℂ) := by
    ext; simp [M, Matrix.mul_apply, ← braket_self, braket_def]
  rw [outer, entropy_mul_conjTranspose, inner, entropy, vonNeumannEntropy_diagonal]
  simp [← Real.logb_mul_log (x := normSq ψ) one_lt_two]
  ring

/-! ## Pinsker's inequality -/

/-- The state `ρ`, scaled to have trace one. -/
def normalized (ρ : Op Z) : Op Z := ρ.trace.re⁻¹ • ρ

omit [DecidableEq Z] in
theorem trace_smul_normalized (h : ρ.PosSemidef) : ρ.trace.re • normalized ρ = ρ := by
  classical
  by_cases zero : ρ.trace.re = 0
  · rw [zero, zero_smul, eq_zero_of_re_trace h zero]
  · exact smul_inv_smul₀ zero ρ

theorem entropy_eq_trace_mul (h : ρ.PosSemidef) (nonzero : ρ.trace.re ≠ 0) :
    entropy ρ = ρ.trace.re * (Real.log 2 * vonNeumannEntropy (normalized ρ)) := by
  have state : IsDensity (normalized ρ) := isDensity_normalize h nonzero
  conv_lhs => rw [← trace_smul_normalized h]
  rw [entropy_smul state.isHermitian, entropy, state.re_trace, Real.log_one, mul_zero, add_zero]

/-- Pinsker's inequality for one state: the cross entropy exceeds the entropy by twice the squared distance. -/
theorem entropy_add_sq_le (hρ : ρ.PosSemidef) (hτ : IsDensity τ) (supported : SupportedOn ρ τ) :
    entropy ρ + ρ.trace.re * (2 * traceDist (normalized ρ) τ ^ 2) ≤
      -Real.log 2 * expectation ρ (cfc (Real.logb 2) τ) := by
  by_cases zero : ρ.trace.re = 0
  · simp [eq_zero_of_re_trace hρ zero, entropy]
  have state : IsDensity (normalized ρ) := isDensity_normalize hρ zero
  have pinsker := two_mul_traceDist_sq_le state hτ fun v hv => by simp [normalized, smul_mulVec, supported v hv]
  rw [relativeEntropy_eq, ← expectation] at pinsker
  conv_rhs => rw [← trace_smul_normalized hρ, expectation_smul_left]
  linarith [entropy_eq_trace_mul hρ zero, mul_le_mul_of_nonneg_left pinsker (re_trace_nonneg hρ)]

/-- Entropy is strongly concave. -/
theorem sum_entropy_add_sq_le {s : Finset α} {p : α → ℝ} {ρ : α → Op Z} (hp : ∀ a ∈ s, 0 < p a)
    (hρ : ∀ a, (ρ a).PosSemidef) {σ : Op Z} (mixture : ∑ a ∈ s, p a • ρ a = σ) :
    ∑ a ∈ s, p a * (entropy (ρ a) + (ρ a).trace.re * (2 * traceDist (normalized (ρ a)) (normalized σ) ^ 2)) ≤
      entropy σ := by
  classical
  have hσ : σ.PosSemidef := mixture ▸ posSemidef_sum _ fun a ha => (hρ a).smul (hp a ha).le
  have supported (a : α) (ha : a ∈ s) : SupportedOn (ρ a) (normalized σ) := fun v hv => by
    have below : (σ.trace.re • normalized σ - p a • ρ a).PosSemidef := by
      rw [trace_smul_normalized hσ, ← mixture, ← add_sum_erase _ _ ha, add_sub_cancel_left]
      exact posSemidef_sum _ fun b hb => (hρ b).smul (hp b (mem_of_mem_erase hb)).le
    simpa [smul_mulVec, (hp a ha).ne'] using supportedOn_of_le ((hρ a).smul (hp a ha).le) below v hv
  by_cases zero : σ.trace.re = 0
  · refine (sum_eq_zero fun a ha => ?_).le.trans (entropy_nonneg hσ)
    have : ρ a = 0 := ext_ket fun i => (supported a ha _ (by simp [normalized, zero])).trans (zero_mulVec _).symm
    simp [this, entropy]
  have state : IsDensity (normalized σ) := isDensity_normalize hσ zero
  calc _ ≤ ∑ a ∈ s, p a * (-Real.log 2 * expectation (ρ a) (cfc (Real.logb 2) (normalized σ))) :=
        sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (entropy_add_sq_le (hρ a) state (supported a ha)) (hp a ha).le
    _ = -Real.log 2 * expectation (∑ a ∈ s, p a • ρ a) (cfc (Real.logb 2) (normalized σ)) := by
        simp only [expectation_sum_left, expectation_smul_left, mul_sum, mul_left_comm]
    _ = entropy σ := by
        rw [mixture.trans (trace_smul_normalized hσ).symm, expectation_smul_left, entropy_eq_trace_mul hσ zero,
          vonNeumannEntropy, expectation]
        ring

theorem sum_entropy_le {s : Finset α} {p : α → ℝ} {ρ : α → Op Z} (hp : ∀ a ∈ s, 0 < p a)
    (hρ : ∀ a, (ρ a).PosSemidef) : ∑ a ∈ s, p a * entropy (ρ a) ≤ entropy (∑ a ∈ s, p a • ρ a) :=
  (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (re_trace_nonneg (hρ a)) (by positivity))) (hp a ha).le).trans
    (sum_entropy_add_sq_le hp hρ rfl)

/-- The mutual information between a classical variable `a` and a register whose unnormalized state is `ρ a`. -/
def holevo (ν : Law α) (ρ : α → Op Z) : ℝ := entropy (averageState ν ρ) - ν.ex fun a => entropy (ρ a)

theorem holevo_nonneg (ν : Law α) {ρ : α → Op Z} (hρ : ∀ a, (ρ a).PosSemidef) : 0 ≤ holevo ν ρ := by
  rw [holevo, sub_nonneg, Law.ex_eq_sum_support]
  exact sum_entropy_le (fun _ => Law.mass_pos) hρ

/-- The information is the mean relative entropy of the states to their mixture, up to a term in the traces. -/
theorem holevo_eq (ν : Law α) (ρ : α → Op Z) : holevo ν ρ =
    Real.log 2 * (ν.ex fun a => relativeEntropy (ρ a) (averageState ν ρ)) +
      ((ν.ex fun a => (ρ a).trace.re) * Real.log (ν.ex fun a => (ρ a).trace.re) -
        ν.ex fun a => (ρ a).trace.re * Real.log (ρ a).trace.re) := by
  have trace : (averageState ν ρ).trace.re = ν.ex fun a => (ρ a).trace.re := by
    simpa using expectation_averageState 1 ν ρ
  have cross : (ν.ex fun a => (ρ a * cfc (Real.logb 2) (averageState ν ρ)).trace.re) =
      -vonNeumannEntropy (averageState ν ρ) := by
    have := expectation_averageState (cfc (Real.logb 2) (averageState ν ρ)) ν ρ
    simp only [expectation_comm (cfc _ _)] at this
    rw [vonNeumannEntropy, neg_neg]
    exact this.symm
  simp only [holevo, entropy, relativeEntropy_eq, trace, Law.ex_add, Law.ex_sub, Law.ex_neg, Law.ex_const_mul, cross]
  ring

/-- A channel does not raise the information. -/
theorem holevo_channel_le {Φ : Op Z → Op Z'} (hΦ : IsChannel Φ) (ν : Law α) {ρ : α → Op Z}
    (hρ : ∀ a, (ρ a).PosSemidef) : (holevo ν fun a => Φ (ρ a)) ≤ holevo ν ρ := by
  classical
  simp only [holevo_eq, hΦ.trace_eq, ← hΦ.hasKraus.map_averageState]
  refine add_le_add (mul_le_mul_of_nonneg_left (ν.ex_mono_support fun a ha => ?_) (Real.log_nonneg one_le_two)) le_rfl
  refine hΦ.relativeEntropy_le (hρ a) (posSemidef_sum _ fun a _ => (hρ a).smul (ν.mass_nonneg a)) fun v hv => ?_
  have below : ((1 : ℝ) • averageState ν ρ - ν.mass a • ρ a).PosSemidef := by
    rw [one_smul, averageState, ← add_sum_erase _ _ ha, add_sub_cancel_left]
    exact posSemidef_sum _ fun b _ => (hρ b).smul (ν.mass_nonneg b)
  simpa [smul_mulVec, (Law.mass_pos ha).ne'] using supportedOn_of_le ((hρ a).smul (ν.mass_nonneg a)) below v hv

/-- An observable with outcomes in [-1, 1] changes by at most twice the trace distance. -/
theorem expectation_sub_le {M : Op Z} (bounded : ∀ ψ, |expectation M (ketbra ψ ψ)| ≤ normSq ψ) (hρ : ρ.IsHermitian)
    (hτ : τ.IsHermitian) : expectation M ρ - expectation M τ ≤ 2 * traceDist ρ τ := by
  have h := hρ.sub hτ
  rw [← expectation_sub_right, traceDist, mul_div_cancel₀ _ two_ne_zero, h.traceNorm_eq_sum_abs]
  conv_lhs => rw [eq_sum_eigenvectors h, expectation_sum_right]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [expectation_smul_right, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((bounded _).trans_eq (isState_eigenvector h i))

/-- **Pinsker's inequality.** If the information is small, then `a` may be replaced by an independent sample from its
marginal distribution `ν'`. -/
theorem pinsker {ν ν' : Law α} {ρ M : α → Op Z} (hρ : ∀ a, (ρ a).PosSemidef)
    (marginal : ∀ φ, (ν.ex fun a => (ρ a).trace.re) * ν'.ex φ = ν.ex fun a => (ρ a).trace.re * φ a)
    (bounded : ∀ a ψ, |expectation (M a) (ketbra ψ ψ)| ≤ normSq ψ) {γ : ℝ} (hγ : 0 < γ) :
    (ν.ex fun a => expectation (M a) (ρ a)) ≤ (ν'.ex fun a => expectation (M a) (averageState ν ρ)) +
      γ * (ν.ex fun a => (ρ a).trace.re) + holevo ν ρ / (2 * γ) := by
  set σ := averageState ν ρ with mixture
  have hσ : σ.PosSemidef := posSemidef_sum _ fun a _ => (hρ a).smul (ν.mass_nonneg a)
  have trace : σ.trace.re = ν.ex fun a => (ρ a).trace.re := by simpa using expectation_averageState 1 ν ρ
  let d (a : α) := traceDist (normalized (ρ a)) (normalized σ)
  have concave := sum_entropy_add_sq_le (fun _ => Law.mass_pos) hρ mixture.symm
  rw [← Law.ex_eq_sum_support, Law.ex_add, ← le_sub_iff_add_le'] at concave
  have each (a : α) : expectation (M a) (ρ a) ≤ (ρ a).trace.re * expectation (M a) (normalized σ) +
      γ * (ρ a).trace.re + (ρ a).trace.re * (2 * d a ^ 2) / (2 * γ) := by
    have close : expectation (M a) (normalized (ρ a)) - expectation (M a) (normalized σ) ≤ 2 * d a :=
      expectation_sub_le (bounded a) ((hρ a).1.real_smul _) (hσ.1.real_smul _)
    have linear : 2 * d a - γ ≤ 2 * d a ^ 2 / (2 * γ) :=
      (le_div_iff₀ (by positivity)).2 (by linarith [sq_nonneg (d a - γ)])
    conv_lhs => rw [← trace_smul_normalized (hρ a), expectation_smul_right]
    rw [mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left (add_le_add close linear) (re_trace_nonneg (hρ a))]
  refine (ν.ex_mono each).trans ?_
  rw [Law.ex_add, Law.ex_add, Law.ex_const_mul, Law.ex_div_const, ← marginal, ← trace, ← Law.ex_const_mul]
  simp only [← expectation_smul_right, trace_smul_normalized hσ]
  gcongr
  exact concave

/-! ## The entropy that a channel adds -/

/-- On average, a measurement with one operator for each outcome does not raise the entropy (Groenewold; Lindblad). -/
theorem sum_entropy_conj_le [Fintype α] {K : α → Op Z} (total : ∑ a, (K a)ᴴ * K a = 1) (hρ : ρ.PosSemidef) :
    ∑ a, entropy (K a * ρ * (K a)ᴴ) ≤ entropy ρ := by
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hρ
  calc ∑ a, entropy (K a * (B * Bᴴ) * (K a)ᴴ) = ∑ a, 1 * entropy ((K a * B)ᴴ * (K a * B)) :=
        sum_congr rfl fun a _ => by
          rw [← entropy_mul_conjTranspose, one_mul]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ ≤ entropy (∑ a, (1 : ℝ) • ((K a * B)ᴴ * (K a * B))) :=
        sum_entropy_le (fun _ _ => one_pos) fun a => posSemidef_conjTranspose_mul_self _
    _ = entropy (Bᴴ * (∑ a, (K a)ᴴ * K a) * B) := by
        simp only [one_smul, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    _ = entropy (B * Bᴴ) := by rw [total, Matrix.mul_one, entropy_mul_conjTranspose]

/-- A channel adds at most the entropy of the choice of its Kraus operator, and Gibbs' inequality bounds that in terms
of any positive weights `q`. -/
theorem entropy_kraus_le [Fintype α] {K : α → Op Z} (total : ∑ a, (K a)ᴴ * K a = 1) {q : α → ℝ} (hq : ∀ a, 0 < q a)
    (hρ : ρ.PosSemidef) :
    entropy (∑ a, K a * ρ * (K a)ᴴ) ≤
      entropy ρ - ∑ a, (K a * ρ * (K a)ᴴ).trace.re * Real.log (q a) + (∑ a, q a - 1) * ρ.trace.re := by
  rcases (re_trace_nonneg hρ).eq_or_lt with zero | pos
  · simp [eq_zero_of_re_trace hρ zero.symm]
  have branch (a : α) : (K a * ρ * (K a)ᴴ).PosSemidef := (hasKraus_conj (K a)).posSemidef hρ
  have trace := (isChannel_kraus total).trace_eq ρ
  have traces : ∑ a, (K a * ρ * (K a)ᴴ).trace.re = ρ.trace.re := by rw [← trace, trace_sum, Complex.re_sum]
  have mixing := mul_le_mul_of_nonneg_left (vonNeumannEntropy_sum_le branch) (Real.log_nonneg one_le_two)
  have measured := sum_entropy_conj_le total hρ
  have gibbs := Dominated.gibbs ⟨fun a => re_trace_nonneg (branch a), fun a => (mul_pos (hq a) pos).le,
    fun a zero => absurd zero (mul_pos (hq a) pos).ne'⟩
  simp only [Real.log_mul (hq _).ne' pos.ne', mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← Finset.sum_mul,
    traces] at gibbs
  simp only [entropy, sum_add_distrib, ← Finset.mul_sum, trace] at measured ⊢
  linarith

/-- Operators whose outcomes have total probability one are the Kraus operators of a channel. -/
theorem sum_conjTranspose_mul_eq_one [Fintype α] {K : α → Op Z} (total : ∀ ψ, ∑ a, normSq (K a *ᵥ ψ) = normSq ψ) :
    ∑ a, (K a)ᴴ * K a = 1 := by
  have stacked : IsIsometry (of fun (p : α × Z) z => K p.1 p.2 z) :=
    isIsometry_of_normSq fun ψ => (normSq_eq_sum_fst _).trans (total ψ)
  rw [← stacked.conjTranspose_mul]
  ext
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

omit [DecidableEq Z] in
/-- The effect of a uniformly random operator is that of the mean `K₀` plus that of the deviation from it. -/
theorem averageState_conj {Y : Type} [Fintype Y] [Nonempty Y] {K : Y → Op Z} {K₀ : Op Z} (mean : ∑ y, (K y - K₀) = 0)
    (σ : Op Z) : (averageState (unif Y) fun y => K y * σ * (K y)ᴴ) =
      K₀ * σ * K₀ᴴ + averageState (unif Y) fun y => (K y - K₀) * σ * (K y - K₀)ᴴ := by
  have expand (y : Y) : K y * σ * (K y)ᴴ =
      K₀ * σ * K₀ᴴ + (K y - K₀) * σ * (K y - K₀)ᴴ + (K y - K₀) * (σ * K₀ᴴ) + K₀ * σ * (K y - K₀)ᴴ := by
    simp only [conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [averageState_eq_sum, averageState_eq_sum]
  simp only [expand, mass_unif, one_div, ← smul_sum]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, ← Matrix.sum_mul, ← Matrix.mul_sum,
    ← conjTranspose_sum, mean, card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
  simp [smul_smul]

/-- Applying a uniformly random operator `K y` adds little entropy if the result is usually close to that of the mean
`K₀`. Indeed `K₀` and the deviations `K y - K₀` are Kraus operators for the same channel. This takes the place of Lemma
8.3. -/
theorem entropy_average_le {Y : Type} [Fintype Y] [Nonempty Y] {K : Y → Op Z} {K₀ : Op Z} (mean : ∑ y, (K y - K₀) = 0)
    (total : ∀ ψ, ((unif Y).ex fun y => normSq (K y *ᵥ ψ)) = normSq ψ) (hρ : ρ.PosSemidef) {T : ℝ} (hT : 0 < T) :
    entropy (averageState (unif Y) fun y => K y * ρ * (K y)ᴴ) ≤ entropy ρ +
      Real.log (T * Fintype.card Y) * ((unif Y).ex fun y => ((K y - K₀) * ρ * (K y - K₀)ᴴ).trace.re) +
      ρ.trace.re / T := by
  have hN : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  let L (a : Option Y) : Op Z := a.elim K₀ fun y => √(Fintype.card Y : ℝ)⁻¹ • (K y - K₀)
  have deviation (σ : Op Z) (y : Y) :
      L (some y) * σ * (L (some y))ᴴ = (Fintype.card Y : ℝ)⁻¹ • ((K y - K₀) * σ * (K y - K₀)ᴴ) := by
    simp only [L, Option.elim, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt (inv_nonneg.2 hN.le)]
  have same (σ : Op Z) : ∑ a, L a * σ * (L a)ᴴ = averageState (unif Y) fun y => K y * σ * (K y)ᴴ := by
    rw [Fintype.sum_option, averageState_conj mean, averageState_eq_sum]
    simp only [deviation, mass_unif, one_div]
    rfl
  have kraus : ∑ a, (L a)ᴴ * L a = 1 := sum_conjTranspose_mul_eq_one fun ψ => by
    have := congrArg (expectation 1) (same (ketbra ψ ψ))
    rw [expectation_sum_right, expectation_averageState] at this
    simpa only [conj_ketbra, expectation_one_left, trace_ketbra_self, Complex.ofReal_re, total] using this
  have bound := entropy_kraus_le kraus (q := fun a => a.elim 1 fun _ => (T * Fintype.card Y)⁻¹)
    (fun a => by cases a <;> simp only [Option.elim] <;> positivity) hρ
  rw [same] at bound
  refine bound.trans_eq ?_
  simp only [Fintype.sum_option, deviation, Option.elim, Real.log_one, Real.log_inv, trace_smul, Complex.smul_re,
    smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul, ex_unif]
  field_simp
  ring

end OneQuantumParty.Decoys
