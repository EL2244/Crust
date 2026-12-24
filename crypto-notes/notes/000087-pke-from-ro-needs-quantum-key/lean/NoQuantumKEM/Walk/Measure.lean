import NoQuantumKEM.Background.Tests
import NoQuantumKEM.Background.Uncompute
import NoQuantumKEM.Walk.Spectral
import NoQuantumKEM.Walk.Amplify

/-!
# Measuring whether a key works

This is Lemma 7.5 of the paper. Eve sharpens the test by repetition, runs it, copies its answer and runs it backwards.
That is nearly a measurement of the projection on the working keys. It errs slightly on the eigenvectors that are far
from the threshold, and can do anything on those that are near it.

The paper bounds the error for every input state, and loses a square root. In the walk, the inputs that matter are
unnormalized operators with `0 ≤ ρ ≤ 1`. For these, each eigenvalue near the threshold adds at most a constant to the
error in the trace norm, and no square root is lost.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped ComplexOrder

variable {X Y W : Register} [AddCommGroup Y] {V : (X → Y) → Op W} {n : ℕ}

/-- A channel `M` outputs a bit and what is left of the state. This is how far it is from measuring the projection
`P`, in the trace norm, on the input `ρ`. -/
def measurementError (M : Op W → Op (Bool × W)) (P ρ : Op W) : ℝ :=
  (branch (M ρ) true - P * ρ * P).traceNorm + (branch (M ρ) false - (1 - P) * ρ * (1 - P)).traceNorm

section
variable {M : Op W → Op (Bool × W)} {K P ρ : Op W}

theorem traceNorm_mul_effect_le (A : Op W) (hK : IsEffect K) : (A * K).traceNorm ≤ A.traceNorm :=
  (traceNorm_mul_le_mul_opNorm A K).trans
    (mul_le_of_le_one_right (traceNorm_nonneg A) (hK.posSemidef.opNorm_le_one hK.le_one))

theorem traceNorm_conj_sub_conj_le (hK : IsEffect K) (hP : IsEffect P) (hρ : ρ.IsHermitian) :
    (K * ρ * K - P * ρ * P).traceNorm ≤ 2 * ((K - P) * ρ).traceNorm := by
  have split : K * ρ * K - P * ρ * P = (K - P) * ρ * K + ((K - P) * ρ * P)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_sub, hK.posSemidef.isHermitian.eq, hP.posSemidef.isHermitian.eq, hρ.eq]
    noncomm_ring
  rw [split, two_mul]
  exact (traceNorm_add_le _ _).trans <| add_le_add (traceNorm_mul_effect_le _ hK) <|
    (traceNorm_conjTranspose _).trans_le (traceNorm_mul_effect_le _ hP)

/-- The error for one outcome. What `M` leaves beyond `K ρ K` is positive, so its norm is its trace. -/
theorem LeavesAtLeast.traceNorm_sub_le {b : Bool} (h : LeavesAtLeast M b K) (hK : IsEffect K) (hP : IsStarProjection P)
    (hρ : ρ.PosSemidef) :
    (branch (M ρ) b - P * ρ * P).traceNorm ≤
      (branch (M ρ) b).trace.re - expectation P ρ + 4 * ((K - P) * ρ).traceNorm := by
  have beyond : (branch (M ρ) b - K * ρ * K).traceNorm = (branch (M ρ) b - K * ρ * K).trace.re := (h ρ hρ).traceNorm_eq
  have lost := (abs_le.1 (isEffect_one.abs_expectation_le_traceNorm (K * ρ * K - P * ρ * P))).1
  have ideal : (P * ρ * P).trace.re = expectation P ρ := by rw [trace_mul_cycle, hP.mul_self, expectation]
  rw [expectation_one_left] at lost
  rw [trace_sub, Complex.sub_re] at beyond lost
  linarith [traceNorm_sub_le_add_sub (branch (M ρ) b) (K * ρ * K) (P * ρ * P),
    traceNorm_conj_sub_conj_le hK (isEffect_of_isProjection hP) hρ.isHermitian]

/-- If a test is run and uncomputed, and its acceptance operator `K` is close to the projection `P`, then the result is
close to a measurement of `P`. -/
theorem measurementError_le_of_leavesAtLeast (hM : IsChannel M) (accept : LeavesAtLeast M true K)
    (reject : LeavesAtLeast M false (1 - K)) (hK : IsEffect K) (hP : IsStarProjection P) (hρ : ρ.PosSemidef) :
    measurementError M P ρ ≤ 8 * ((K - P) * ρ).traceNorm := by
  have accepted := accept.traceNorm_sub_le hK hP hρ
  have rejected := reject.traceNorm_sub_le hK.one_sub hP.one_sub hρ
  have total := congrArg Complex.re ((sum_trace_branch (M ρ)).trans (hM.trace_eq ρ))
  rw [sub_sub_sub_cancel_left, ← neg_sub K P, neg_mul, traceNorm_neg, expectation_sub_left, expectation_one_left]
    at rejected
  rw [Fintype.sum_bool, Complex.add_re] at total
  rw [measurementError]
  linarith

/-- Let `d` be at most `β` on the eigenvalues of `K`, apart from a few that are `near`. The trace of `ρ` bounds the
contribution of the many, and `ρ ≤ 1` that of the few. -/
theorem traceNorm_cfc_mul_le (hK : K.IsHermitian) (hρ : IsEffect ρ) {β : ℝ} (hβ : 0 ≤ β) {d : ℝ → ℝ}
    (near : ℝ → Prop) [DecidablePred near]
    (small : ∀ i, |d (hK.eigenvalues i)| ≤ if near (hK.eigenvalues i) then 1 else β) :
    (cfc d K * ρ).traceNorm ≤ β * ρ.trace.re + ∑ i, if near (hK.eigenvalues i) then 1 else 0 := by
  have split : cfc d K = cfc (fun a => if near a then 0 else d a) K + cfc (fun a => if near a then d a else 0) K := by
    rw [← hK.cfc_add]
    exact hK.cfc_congr fun i => by split_ifs <;> simp
  rw [split, add_mul]
  refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (traceNorm_mul_le_opNorm_mul _ _).trans ?_
    rw [hρ.posSemidef.traceNorm_eq]
    refine mul_le_mul_of_nonneg_right (hK.opNorm_cfc_le hβ fun i => ?_) (re_trace_nonneg hρ.posSemidef)
    specialize small i
    split_ifs at small ⊢
    exacts [abs_zero.trans_le hβ, small]
  · refine (traceNorm_mul_effect_le _ hρ).trans ?_
    rw [(hK.isDiagonalization_cfc _).traceNorm_eq]
    refine sum_le_sum fun i _ => ?_
    specialize small i
    split_ifs at small ⊢
    exacts [small, abs_zero.le]

end

/-- Run a test, copy its answer, and run it backwards. -/
theorem IsTest.uncomputed (h : IsTest V n) :
    ∃ M : (X → Y) → Op W → Op (Bool × W), Costs M (2 * n) ∧
      ∀ H, LeavesAtLeast (M H) true (V H) ∧ LeavesAtLeast (M H) false (1 - V H) := by
  classical
  obtain ⟨R, A, accepts, implements, operator⟩ := h
  obtain ⟨M, costs, leaves⟩ := run_copy_uncompute implements fun z => decide (accepts z)
  refine ⟨M, costs, fun H => ⟨by simpa only [operator, decide_eq_true_eq] using leaves H true, ?_⟩⟩
  have rejecting : 1 - V H = (A H)ᴴ * proj (¬accepts ·) * A H := by
    rw [eq_sub_of_add_eq' (proj_add_proj_not accepts), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, operator,
      (implements.isIsometry (isUnitary_standardOracle H)).conjTranspose_mul]
  simpa only [rejecting, decide_eq_false_iff_not] using leaves H false

/-- **Lemma 7.5**, for an input with `0 ≤ ρ ≤ 1` and with `r` repetitions of the test. The last term is the number of
eigenvalues within `ζ` of the threshold. -/
theorem IsTest.exists_measurement (h : IsTest V n) (t : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (r : ℕ) :
    ∃ M : (X → Y) → Op W → Op (Bool × W), Costs M (4 * n * r) ∧ ∀ G ρ, IsEffect ρ →
      measurementError (M G) (working t (V G)) ρ ≤
        8 * (Real.exp (-(2 * r * ζ ^ 2)) * ρ.trace.re + (workingDim (t - ζ) (V G) - workingDim (t + ζ) (V G))) := by
  obtain ⟨f, sharp, accurate⟩ := h.exists_sharp t hζ.le r
  obtain ⟨M, costs, leaves⟩ := sharp.uncomputed
  refine ⟨M, costs.mono (le_of_eq (by ring)), fun G ρ hρ => ?_⟩
  have hV := (h.isEffect G).posSemidef.isHermitian
  have near : workingDim (t - ζ) (V G) - workingDim (t + ζ) (V G) =
      ∑ i, if t - ζ ≤ hV.eigenvalues i ∧ hV.eigenvalues i < t + ζ then 1 else 0 := by
    rw [workingDim_eq hV, workingDim_eq hV, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    obtain high | low := le_or_gt (t + ζ) (hV.eigenvalues i)
    · rw [ite_eq_left high, ite_eq_left (by linarith), ite_eq_right fun near => near.2.not_ge high, sub_self]
    · simp only [low, low.not_ge, and_true, ite_false, sub_zero]
  calc _ ≤ 8 * ((cfc f (V G) - working t (V G)) * ρ).traceNorm :=
        measurementError_le_of_leavesAtLeast (costs.isChannel G) (leaves G).1 (leaves G).2 (sharp.isEffect G)
          (isProjection_working hV t) hρ.posSemidef
    _ ≤ _ := by
        rw [working, ← hV.cfc_sub, near]
        exact mul_le_mul_of_nonneg_left (traceNorm_cfc_mul_le hV hρ (Real.exp_pos _).le (fun a => t - ζ ≤ a ∧ a < t + ζ)
          fun i => accurate _ ((isEffect_iff_eigenvalues hV).1 (h.isEffect G) i)) (by norm_num)

end NoQuantumKEM
