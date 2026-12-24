import Shared.Probability.Basic
import Shared.Quantum.Algorithms.Amplification

/-! # Until the search overshoots, the amplitude of a marked key grows linearly

Grover's iteration is a rotation (`amplitude_amplification`), so this is an estimate for the sine. -/

noncomputable section
namespace QuantumEvenMansour.Grover
open Real Matrix Shared.Quantum
open Fintype (card)

theorem half_mul_sin_le {m θ : ℝ} (hm : 0 ≤ m) (nonneg : 0 ≤ θ) (acute : θ ≤ π / 2) (early : m * sin θ ≤ 1) :
    m / 2 * sin θ ≤ sin (m * θ) := by
  have jordan : 1 / 2 ≤ 2 / π := by rw [le_div_iff₀ pi_pos]; linarith [pi_le_four]
  have still : m * θ ≤ π / 2 := by
    have : 2 / π * (m * θ) ≤ 1 := by linarith [mul_le_mul_of_nonneg_left (mul_le_sin nonneg acute) hm]
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at this
    linarith
  linarith [mul_le_sin (mul_nonneg hm nonneg) still, mul_le_mul_of_nonneg_right jordan (mul_nonneg hm nonneg),
    mul_le_mul_of_nonneg_left (sin_le nonneg) hm]

/-- Near a right angle. -/
theorem three_quarters_le_sin_sq {m θ : ℝ} (hm : 0 ≤ m) (nonneg : 0 ≤ θ) (acute : θ ≤ π / 2) (small : sin θ ≤ 0.18)
    (late : 1.1 ≤ m * sin θ) (early : m * sin θ ≤ 1.92) : 3 / 4 ≤ sin (m * θ) ^ 2 := by
  have below := pi_gt_d2
  have above := pi_lt_d2
  have jordan : θ ≤ 0.3 := by
    have := (mul_le_sin nonneg acute).trans small
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos] at this
    linarith
  have close : 0.96 * θ ≤ sin θ := by
    obtain rfl | pos := nonneg.eq_or_lt
    · simp
    · nlinarith [sin_gt_sub_cube pos, mul_le_mul jordan jordan nonneg (by norm_num)]
  have lo : 1.1 ≤ m * θ := late.trans (mul_le_mul_of_nonneg_left (sin_le nonneg) hm)
  have hi : m * θ ≤ 2 := by linarith [mul_le_mul_of_nonneg_left close hm]
  have := one_sub_sq_div_two_le_cos (x := π / 2 - m * θ)
  rw [cos_pi_div_two_sub] at this
  have : 0.87 ≤ sin (m * θ) := by nlinarith
  nlinarith

variable {Key : Type} [Fintype Key] [DecidableEq Key] (Marked : Key → Prop)

/-- Grover's search with `j` iterations. Each changes the sign of the marked keys, and then reflects about the uniform
superposition. -/
def search (j : ℕ) : Op Key := groverIterate (ketbra (uniformKet Key) (uniformKet Key)) (proj Marked) ^ j

/-- The amplitude of a marked key has grown by a factor `a`. -/
theorem exists_angle [Nonempty Key] {K : Key} (marked : Marked K) (j : ℕ) :
    ∃ θ a : ℝ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ 0 < sin θ ∧ (unif Key).pr Marked = sin θ ^ 2 ∧ a * sin θ = sin ((2 * j + 1) * θ) ∧
      ‖(search Marked j *ᵥ uniformKet Key) K‖ ^ 2 = a ^ 2 / card Key := by
  classical
  have positive : 0 < (unif Key).pr Marked := pr_unif_pos ⟨K, marked⟩
  obtain ⟨θ, nonneg, acute, sine⟩ : ∃ θ, 0 ≤ θ ∧ θ ≤ π / 2 ∧ sin θ = √((unif Key).pr Marked) :=
    ⟨arcsin _, arcsin_nonneg.2 (Real.sqrt_nonneg _), arcsin_le_pi_div_two _,
      sin_arcsin (by linarith [Real.sqrt_nonneg ((unif Key).pr Marked)]) (Real.sqrt_le_one.2 (Law.pr_le_one _ _))⟩
  have angle : (unif Key).pr Marked = sin θ ^ 2 := by rw [sine, Real.sq_sqrt positive.le]
  obtain ⟨a, state, rotated⟩ := amplitude_amplification (θ := θ) (isProjection_proj Marked) isState_uniformKet
    (by rw [← outcomeProb_eq_normSq, outcomeProb_uniformKet, ← pr_unif, angle]) j
  refine ⟨θ, a, nonneg, acute, sine ▸ Real.sqrt_pos.2 positive, angle, rotated, ?_⟩
  have value := congrFun state K
  simp only [Pi.smul_apply, proj_mulVec, ite_eq_left marked] at value
  rw [search, value, norm_smul, mul_pow, norm_uniformKet_sq, Complex.norm_real, norm_eq_abs, sq_abs, ← div_eq_mul_inv]

theorem amplitude_ge [Nonempty Key] {K : Key} (marked : Marked K) {j : ℕ}
    (early : (2 * j + 1) ^ 2 * (unif Key).pr Marked ≤ 1) :
    ((2 * j + 1) / 2) ^ 2 / card Key ≤ ‖(search Marked j *ᵥ uniformKet Key) K‖ ^ 2 := by
  obtain ⟨θ, a, nonneg, acute, positive, angle, rotated, value⟩ := exists_angle Marked marked j
  have large : (2 * j + 1) / 2 ≤ a := by
    refine le_of_mul_le_mul_right (rotated ▸ half_mul_sin_le (by positivity) nonneg acute ?_) positive
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rwa [mul_pow, one_pow, ← angle])
  rw [value]
  gcongr

/-- If one or two keys are marked, then about 0.6 √M iterations end on one of them with probability 3/4. -/
theorem amplitude_large [Nonempty Key] {K : Key} (marked : Marked K) {j : ℕ} (many : 64 ≤ card Key)
    (late : 1.1 * √(card Key) ≤ 2 * j + 1) (early : 2 * j + 1 ≤ 1.35 * √(card Key))
    (one : 1 ≤ card Key * (unif Key).pr Marked) (two : card Key * (unif Key).pr Marked ≤ 2) :
    3 / 4 ≤ card Key * (unif Key).pr Marked * ‖(search Marked j *ᵥ uniformKet Key) K‖ ^ 2 := by
  obtain ⟨θ, a, nonneg, acute, positive, angle, rotated, value⟩ := exists_angle Marked marked j
  have many : (64 : ℝ) ≤ card Key := by exact_mod_cast many
  have scaled : (√(card Key) * sin θ) ^ 2 = card Key * (unif Key).pr Marked := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), angle]
  have lo : 1 ≤ √(card Key) * sin θ := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rwa [scaled, one_pow])
  have hi : √(card Key) * sin θ ≤ 1.42 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) (by rw [scaled]; linarith)
  have root : 8 ≤ √(card Key) := Real.le_sqrt_of_sq_le (by linarith)
  calc _ ≤ sin ((2 * j + 1) * θ) ^ 2 :=
        three_quarters_le_sin_sq (by positivity) nonneg acute
          (by linarith [mul_le_mul_of_nonneg_right root positive.le])
          (by linarith [mul_le_mul_of_nonneg_right late positive.le])
          (by linarith [mul_le_mul_of_nonneg_right early positive.le])
    _ = _ := by rw [value, ← rotated, angle]; field_simp

end QuantumEvenMansour.Grover
