import NoQuantumKEM.Background.Tests
import Shared.Probability.Concentration.Binomial

/-!
# Repeating a test on one witness

Marriott and Watrous showed that a test can be repeated without using up its witness. On an eigenvector of the
acceptance operator with the eigenvalue `a`, the repetitions behave like independent tosses of a coin of bias `a`. So
the number of heads tells whether `a` is above or below a threshold.

Lemma 7.5 of the paper uses phase estimation here, with which the precision `ζ` costs about `1 / ζ` runs of the test.
Repetition costs `1 / ζ²` runs. We can afford that because the errors of the measurement are smaller than the paper's
bound on them (see `Walk/Measure`).
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {X Y W : Register} [AddCommGroup Y] {n : ℕ}

/-- `accept` and `reject` are the Kraus operators of a measurement with the acceptance operator `V`, and they keep every
eigenvector of `V` in its eigenspace. -/
structure IsRepeatable (accept reject V : Op W) : Prop where
  accept_eq : acceptᴴ * accept = V
  reject_eq : rejectᴴ * reject = 1 - V
  commute_accept : Commute V accept
  commute_reject : Commute V reject

/-- Two projections give a repeatable measurement, in place of Jordan's lemma. Its Kraus operators are half the sum and
half the difference of the two reflections. -/
theorem isRepeatable_projections {C P : Op W} (hC : IsStarProjection C) (hP : IsStarProjection P) :
    IsRepeatable (1 - C - P) (C - P) ((1 - C - P) * (1 - C - P)) where
  accept_eq := by rw [(hC.one_sub.isHermitian.sub hP.isHermitian).eq]
  reject_eq := by
    rw [(hC.isHermitian.sub hP.isHermitian).eq]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hC.mul_self, hP.mul_self]
    abel
  commute_accept := mul_assoc _ _ _
  commute_reject := by
    have anticommute : (1 - C - P) * (C - P) = -((C - P) * (1 - C - P)) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hC.mul_self, hP.mul_self]
      abel
    change _ * _ = _ * _
    rw [mul_assoc, anticommute, mul_neg, ← mul_assoc, anticommute, neg_mul, neg_neg, mul_assoc]

namespace IsRepeatable
variable {accept reject V : Op W}

theorem isEffect (h : IsRepeatable accept reject V) : IsEffect V :=
  ⟨h.accept_eq ▸ posSemidef_conjTranspose_mul_self _, h.reject_eq ▸ posSemidef_conjTranspose_mul_self _⟩

/-- One more repetition is one more toss of the coin. -/
theorem toss (h : IsRepeatable accept reject V) (r : ℕ) (E : ℕ → Prop) :
    acceptᴴ * cfc (fun a => (binomial r a).pr fun heads => E (1 + heads)) V * accept +
      rejectᴴ * cfc (fun a => (binomial r a).pr E) V * reject = cfc (fun a => (binomial (r + 1) a).pr E) V := by
  have hV := h.isEffect.posSemidef.isHermitian
  have conj {K : Op W} (commute : Commute V K) (f : ℝ → ℝ) : Kᴴ * cfc f V * K = Kᴴ * K * cfc f V := by
    rw [mul_assoc, (hV.commute_cfc commute f).eq, mul_assoc]
  rw [conj h.commute_accept, conj h.commute_reject, h.accept_eq, h.reject_eq, sub_mul, one_mul, hV.self_mul_cfc,
    hV.self_mul_cfc, ← hV.cfc_sub, ← hV.cfc_add]
  refine hV.cfc_congr fun i => ?_
  obtain ⟨nonneg, le_one⟩ := (isEffect_iff_eigenvalues hV).1 h.isEffect i
  rw [binomial_succ, Law.pr_bind, ex_coin nonneg le_one]
  simp [sub_mul]

end IsRepeatable

variable {V : (X → Y) → Op W}

/-- Make a repeatable measurement `r` times, and accept if the number of successes lies in `E`. -/
theorem isTest_repetitions {K : (X → Y) → Bool → Op W} (repeatable : ∀ H, IsRepeatable (K H true) (K H false) (V H))
    (measure : QueryImplements standardOracle (fun H => dilation (K H)) n) (r : ℕ) (E : ℕ → Prop) :
    IsTest (fun H => cfc (fun a => (binomial r a).pr E) (V H)) (n * r) := by
  induction r generalizing E with
  | zero =>
    classical
    refine (isTest_proj fun _ => E 0).congr fun H => ?_
    have hV := (repeatable H).isEffect.posSemidef.isHermitian
    by_cases accepted : E 0 <;> simp [proj, Law.pr_pure, accepted, hV.cfc_one, hV.cfc_zero]
  | succ r rest =>
    refine (IsTest.after_measurement (fun b => rest (cond b (fun heads => E (1 + heads)) E)) measure).congr fun H => ?_
    rw [Fintype.sum_bool]
    exact (repeatable H).toss r E

/-- Apply one of two unitaries, chosen by a qubit in the state |+⟩, and measure that qubit in the Hadamard basis. The
Kraus operators are half the sum and half the difference of the unitaries. -/
theorem queryImplements_of_sum_of_difference {K : (X → Y) → Bool → Op W}
    (sum : QueryImplements standardOracle (fun H => K H true + K H false) n)
    (difference : QueryImplements standardOracle (fun H => K H true - K H false) n) :
    QueryImplements standardOracle (fun H => dilation (K H)) n := fun J f φ => by
  have part (b : Bool) : Converts (fun j => standardOracle (f j)) n φ
      fun j => cond b (K (f j) true + K (f j) false) (K (f j) true - K (f j) false) *ᵥ φ j := by
    cases b
    exacts [difference J f φ, sum J f φ]
  have outcomes (i j : J) : braket (dilation (K (f i)) *ᵥ φ i) (dilation (K (f j)) *ᵥ φ j) =
      ∑ b, braket (K (f i) b *ᵥ φ i) (K (f j) b *ᵥ φ j) := braket_eq_sum_snd _ _
  -- Each unitary is applied on two branches of amplitude `1 / 2`, which avoids a square root.
  refine .of_parts (fun b : Bool × Bool => (part b.1).smul fun _ => 2⁻¹) (fun i j => ?_) fun i j => ?_ <;>
    simp only [outcomes, Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_mulVec, sub_mulVec,
      braket_smul_left, braket_smul_right, braket_add_left, braket_add_right, braket_sub_left, braket_sub_right,
      show star (2⁻¹ : ℂ) = 2⁻¹ by simp] <;>
    ring

/-- **The theorem of Marriott and Watrous.** Any test can be repeated `r` times on one witness. -/
theorem IsTest.repeated (h : IsTest V n) (r : ℕ) (E : ℕ → Prop) :
    IsTest (fun H => cfc (fun a => (binomial r a).pr E) (V H)) (2 * n * r) := by
  obtain ⟨T, input, P, hinput, hP, reflection, operator⟩ := h.exists_reflection
  -- The two projections say that the ancillas are clean and that the test accepts.
  have clean := isProjection_mul_conjTranspose hinput
  have repeatable (H : X → Y) := isRepeatable_projections clean (hP H)
  have measure : QueryImplements standardOracle
      (fun H => dilation (cond · (1 - input * inputᴴ - P H) (input * inputᴴ - P H))) (2 * n) := by
    refine queryImplements_of_sum_of_difference (reflection.congr fun H => ?_)
      (((QueryImplements.const (isUnitary_flipSign clean)).mono (H := fun H => H) (Nat.zero_le _)).congr fun H => ?_)
    all_goals simp only [flipSign, two_smul, Bool.cond_true, Bool.cond_false]; abel
  refine ((isTest_repetitions repeatable measure r E).after_isometry hinput).congr fun H => ?_
  -- When the ancillas are clean, the repeatable measurement has the acceptance operator of the test.
  have restricts : (1 - input * inputᴴ - P H) * (1 - input * inputᴴ - P H) * input = input * V H := by
    rw [Matrix.mul_assoc, operator]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc, hinput.conjTranspose_mul,
      Matrix.mul_one, (hP H).mul_self_mul]
    abel
  rw [Matrix.mul_assoc, (repeatable H).isEffect.posSemidef.isHermitian.cfc_mul_eq_mul_cfc
    (h.isEffect H).posSemidef.isHermitian restricts, isometry_cancel_left hinput]

/-- Accept if at least a fraction `t` of the repetitions do. By Hoeffding's inequality, this test nearly always accepts
the eigenvectors above `t + ζ` and rejects those below `t - ζ`. -/
theorem IsTest.exists_sharp (h : IsTest V n) (t : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℕ) :
    ∃ f : ℝ → ℝ, IsTest (fun H => cfc f (V H)) (2 * n * r) ∧ ∀ a ∈ Set.Icc (0 : ℝ) 1,
      |f a - if t ≤ a then 1 else 0| ≤ if t - ζ ≤ a ∧ a < t + ζ then 1 else Real.exp (-(2 * r * ζ ^ 2)) := by
  refine ⟨_, h.repeated r fun heads => r * t ≤ heads, fun a ⟨nonneg, le_one⟩ => ?_⟩
  by_cases above : t ≤ a
  · rw [ite_eq_left above, abs_sub_comm, ← Law.pr_not, abs_of_nonneg (Law.pr_nonneg _ _)]
    split_ifs with near
    · exact Law.pr_le_one _ _
    · have far : t ≤ a - ζ := le_of_not_gt fun _ => near ⟨by linarith, by linarith⟩
      exact (hoeffding_binomial_lower nonneg le_one r hζ).trans' <| Law.pr_mono _ fun _ few =>
        (not_le.1 few).le.trans (mul_le_mul_of_nonneg_left far r.cast_nonneg)
  · rw [ite_eq_right above, sub_zero, abs_of_nonneg (Law.pr_nonneg _ _)]
    split_ifs with near
    · exact Law.pr_le_one _ _
    · have far : a + ζ ≤ t := le_of_not_gt fun _ => near ⟨by linarith, by linarith [not_le.1 above]⟩
      exact (hoeffding_binomial_upper nonneg le_one r hζ).trans' <| Law.pr_mono _ fun _ many =>
        (mul_le_mul_of_nonneg_left far r.cast_nonneg).trans many

end NoQuantumKEM
