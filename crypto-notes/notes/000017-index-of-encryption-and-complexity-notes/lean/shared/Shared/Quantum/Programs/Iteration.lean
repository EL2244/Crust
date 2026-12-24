import Shared.Quantum.Operators
import Shared.LinearAlgebra.Spectral

/-! # Two reflections make a rotation

Amplitude amplification alternates a reflection about the good states with a reflection about the start. The start may be a
whole subspace. Then the state splits into parts that rotate separately (Jordan's lemma), and as long as none of them can
overshoot, each gains at least as much as the fastest does. So a stored state need not be prepared again in each iteration. -/

noncomputable section
namespace Shared.Quantum
open Matrix Real
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω G : Op ι} {θ φ : ℝ}

/-- The factor `sin ((2t + 1) θ) / sin θ` by which `t` iterations multiply the amplitude `sin θ`. -/
def gain : ℕ → ℝ → ℝ
  | 0, _ => 1
  | t + 1, θ => gain t θ + 2 * cos (2 * (t + 1) * θ)

theorem gain_mul_sin (t : ℕ) (θ : ℝ) : gain t θ * sin θ = sin ((2 * t + 1) * θ) := by
  induction t with
  | zero => simp [gain]
  | succ t ih =>
    rw [gain, add_mul, ih, show (2 * (t + 1 : ℕ) + 1) * θ = 2 * (t + 1) * θ + θ by push_cast; ring,
      show (2 * t + 1) * θ = 2 * (t + 1) * θ - θ by ring, sin_add, sin_sub]
    ring

theorem abs_gain_le (t : ℕ) (θ : ℝ) : |gain t θ| ≤ 2 * t + 1 := by
  induction t with
  | zero => simp [gain]
  | succ t ih =>
    rw [abs_le] at ih ⊢
    rw [gain]; push_cast
    constructor <;> linarith [cos_le_one (2 * (t + 1) * θ), neg_one_le_cos (2 * (t + 1) * θ)]

/-- Smaller amplitudes gain more. -/
theorem gain_le_gain {t : ℕ} (h0 : 0 ≤ φ) (le : φ ≤ θ) (top : 2 * t * θ ≤ π) : gain t θ ≤ gain t φ := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    push_cast at top
    have := cos_le_cos_of_nonneg_of_le_pi (x := 2 * (t + 1) * φ) (by positivity) top (by gcongr)
    rw [gain, gain]
    linarith [ih (by linarith)]

/-- One iteration of amplitude amplification, from the start `Ω` towards the good states `G`. -/
def iteration (Ω G : Op ι) : Op ι := (1 - (2 : ℂ) • Ω) * (1 - (2 : ℂ) • G)

/-- The iterations stay in the plane of `w` and its good part. -/
theorem iteration_pow_mulVec (hG : G * G = G) {w : Ket ι} (start : Ω *ᵥ w = w)
    (angle : Ω *ᵥ G *ᵥ w = ((sin θ ^ 2 : ℝ) : ℂ) • w) (t : ℕ) :
    ∃ x y : ℝ, (iteration Ω G ^ t) *ᵥ w = (-1 : ℂ) ^ t • ((x : ℂ) • w + (y : ℂ) • G *ᵥ w) ∧
      x + y = gain t θ ∧ x + sin θ ^ 2 * y = cos (2 * t * θ) ∧ |x| ≤ 2 * t + 1 := by
  induction t with
  | zero => exact ⟨1, 0, by simp [gain]⟩
  | succ t ih =>
    obtain ⟨x, y, state, good, back, bound⟩ := ih
    have next : cos (2 * (t + 1) * θ) = x + sin θ ^ 2 * y - 2 * sin θ * ((x + y) * sin θ) := by
      rw [back, good, gain_mul_sin, show 2 * (t + 1) * θ = (2 * t + 1) * θ + θ by ring,
        show 2 * t * θ = (2 * t + 1) * θ - θ by ring, cos_add, cos_sub]
      ring
    refine ⟨(1 - 4 * sin θ ^ 2) * x - 2 * sin θ ^ 2 * y, 2 * x + y, ?_, by rw [gain, next, ← good]; ring,
      by push_cast; rw [next]; ring, ?_⟩
    · have twice : G *ᵥ G *ᵥ w = G *ᵥ w := by rw [mulVec_mulVec, hG]
      rw [pow_succ', ← mulVec_mulVec, state, iteration, ← mulVec_mulVec]
      generalize sin θ ^ 2 = μ at angle ⊢
      simp only [mulVec_smul, mulVec_add, mulVec_sub, sub_mulVec, smul_mulVec, one_mulVec, twice, start, angle]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      ring
    · rw [abs_le] at bound ⊢
      push_cast
      constructor <;> linarith [cos_le_one (2 * (t + 1) * θ), neg_one_le_cos (2 * (t + 1) * θ)]

/-- Jordan's lemma: a start state splits into parts with definite angles, whose good parts are orthogonal. -/
theorem exists_angles (hΩ : IsStarProjection Ω) (hG : IsStarProjection G) {p : ℝ} (hp : 0 ≤ p)
    (rare : ∀ v, Ω *ᵥ v = v → normSq (G *ᵥ v) ≤ p * normSq v) {ψ : Ket ι} (start : Ω *ᵥ ψ = ψ) :
    ∃ w : ι → Ket ι, ψ = ∑ i, w i ∧ (∀ i j, i ≠ j → braket (G *ᵥ w i) (G *ᵥ w j) = 0) ∧
      ∀ i, Ω *ᵥ w i = w i ∧ ∃ μ : ℝ, 0 ≤ μ ∧ μ ≤ p ∧ Ω *ᵥ G *ᵥ w i = (μ : ℂ) • w i := by
  have hA : (Ω * G * Ω).IsHermitian := by simp [IsHermitian, hΩ.isHermitian.eq, hG.isHermitian.eq, Matrix.mul_assoc]
  have h := hA.isDiagonalization
  generalize hA.eigenvectors = U, hA.eigenvalues = d at h
  have fixed (v : Ket ι) : Ω *ᵥ Ω *ᵥ v = Ω *ᵥ v := by rw [mulVec_mulVec, hΩ.mul_self]
  have eigen i : Ω *ᵥ G *ᵥ Ω *ᵥ Uᵀ i = (d i : ℂ) • Uᵀ i := by
    rw [mulVec_mulVec, mulVec_mulVec, h.mulVec_col]; ext; simp
  have inner i j : braket (G *ᵥ Ω *ᵥ Uᵀ i) (G *ᵥ Ω *ᵥ Uᵀ j) = d j * if i = j then 1 else 0 := by
    rw [braket_mulVec_left, hG.isHermitian.eq, mulVec_mulVec _ G G, hG.mul_self, braket_mulVec_left, hΩ.isHermitian.eq, eigen,
      braket_smul_right, braket_eq_dotProduct, h.star_col_dotProduct]
  have value i : normSq (G *ᵥ Ω *ᵥ Uᵀ i) = d i := by rw [normSq_eq_re, inner]; simp
  refine ⟨fun i => (Uᴴ *ᵥ ψ) i • Ω *ᵥ Uᵀ i, ?_, fun i j ne => ?_, fun i => ⟨by rw [mulVec_smul, fixed], d i, ?_, ?_, ?_⟩⟩
  · have : ∑ i, (Uᴴ *ᵥ ψ) i • Uᵀ i = U *ᵥ Uᴴ *ᵥ ψ := by
      ext a; rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [← mulVec_smul, ← mulVec_sum, this]
    rw [mulVec_mulVec ψ, h.mul_conjTranspose_self, one_mulVec, start]
  · simp only [mulVec_smul, braket_smul_left, braket_smul_right, inner, ite_eq_right ne, mul_zero]
  · exact value i ▸ normSq_nonneg _
  · refine value i ▸ (rare _ (fixed _)).trans (mul_le_of_le_one_right hp ?_)
    exact (norm₂_le_norm₂.1 (norm₂_projection_mulVec_le hΩ _)).trans (h.sum_norm_sq_col i).le
  · simp only [mulVec_smul]
    rw [← fixed (G *ᵥ _), eigen, mulVec_smul, smul_comm]

/-- **Amplification in place.** If no start state is good with probability above `p`, then about `π / (4 √p)` iterations multiply
the probability of every start state by about `1 / p`. -/
theorem amplify_in_place {p : ℝ} (pos : 0 < p) (le : p ≤ 1) : ∃ t : ℕ, (2 * t + 1) * √p ≤ π / 2 ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {Ω G : Op ι}, IsStarProjection Ω → IsStarProjection G →
      (∀ v, Ω *ᵥ v = v → normSq (G *ᵥ v) ≤ p * normSq v) →
      ∀ ψ, Ω *ᵥ ψ = ψ → (1 - 4 * p) * normSq (G *ᵥ ψ) ≤ p * normSq (G *ᵥ (iteration Ω G ^ t) *ᵥ ψ) := by
  have sine {μ : ℝ} (h : μ ≤ p) : sin (arcsin √μ) = √μ :=
    sin_arcsin (by linarith [sqrt_nonneg μ]) ((sqrt_le_sqrt (h.trans le)).trans sqrt_one.le)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = arcsin √p := ⟨_, rfl⟩
  have θpos : 0 < θ := hθ ▸ arcsin_pos.2 (sqrt_pos.2 pos)
  have θle : θ ≤ π / 2 := hθ ▸ arcsin_le_pi_div_two _
  have sinθ : sin θ = √p := hθ ▸ sine le_rfl
  -- Stop just short of a right angle.
  obtain ⟨t, below, near⟩ : ∃ t : ℕ, (2 * t + 1) * θ ≤ π / 2 ∧ π / 2 ≤ (2 * t + 3) * θ := by
    have h₁ := Nat.floor_le (a := (π / 2 - θ) / (2 * θ)) (div_nonneg (by linarith) (by linarith))
    have h₂ := Nat.lt_floor_add_one ((π / 2 - θ) / (2 * θ))
    rw [le_div_iff₀ (by linarith)] at h₁
    rw [div_lt_iff₀ (by linarith)] at h₂
    exact ⟨⌊(π / 2 - θ) / (2 * θ)⌋₊, by linarith, by linarith⟩
  have nonneg : 0 ≤ gain t θ := by
    have := sin_nonneg_of_nonneg_of_le_pi (x := (2 * t + 1) * θ) (by positivity) (by linarith)
    rw [← gain_mul_sin, sinθ] at this
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (sqrt_pos.2 pos)
  have large : 1 - 4 * p ≤ p * gain t θ ^ 2 := by
    obtain ⟨δ, hδ⟩ : ∃ δ, (2 * t + 1) * θ = π / 2 - 2 * δ := ⟨(π / 2 - (2 * t + 1) * θ) / 2, by ring⟩
    have small : sin δ ^ 2 ≤ p := by
      rw [← sq_sqrt pos.le, ← sinθ]
      exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith) θle (by linarith)) 2
    have : p * gain t θ ^ 2 = (1 - 2 * sin δ ^ 2) ^ 2 := by
      rw [← sq_sqrt pos.le, ← sinθ, ← mul_pow, mul_comm, gain_mul_sin, hδ, sin_pi_div_two_sub, cos_two_mul, cos_sq']
      ring
    linarith [sq_nonneg (sin δ ^ 2)]
  refine ⟨t, le_trans (by rw [← sinθ]; gcongr; exact sin_le θpos.le) below, fun {ι _ _ Ω G} hΩ hG rare ψ start => ?_⟩
  obtain ⟨w, rfl, orthogonal, angle⟩ := exists_angles hΩ hG pos.le rare start
  have part i : ∃ c : ℝ, gain t θ ≤ c ∧ G *ᵥ (iteration Ω G ^ t) *ᵥ w i = (-1 : ℂ) ^ t • (c : ℂ) • G *ᵥ w i := by
    obtain ⟨fixed, μ, h0, hμ, eigen⟩ := angle i
    obtain ⟨x, y, state, good, -⟩ :=
      iteration_pow_mulVec (θ := arcsin √μ) hG.mul_self fixed (by rw [sine hμ, sq_sqrt h0, eigen]) t
    refine ⟨x + y, good ▸ gain_le_gain (arcsin_nonneg.2 (sqrt_nonneg _)) (hθ ▸ monotone_arcsin (sqrt_le_sqrt hμ)) (by linarith), ?_⟩
    rw [state, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hG.mul_self, ← add_smul, Complex.ofReal_add]
  choose c hc part using part
  simp only [mulVec_sum, part]
  rw [normSq_sum_of_orthogonal _ _ fun i _ j _ => orthogonal i j, normSq_sum_of_orthogonal _ _ fun i _ j _ ne => by
    simp only [braket_smul_left, braket_smul_right, orthogonal i j ne, mul_zero], Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [normSq_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, norm_eq_abs, sq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (large.trans (by gcongr; exact hc i)) (normSq_nonneg _)

end Shared.Quantum
