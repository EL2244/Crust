import Shared.LinearAlgebra.Frobenius
import Shared.LinearAlgebra.Loewner
import Shared.LinearAlgebra.SingularValues

/-!
# The Golden–Thompson inequality

For Hermitian matrices, `tr exp(A + B) ≤ tr (exp A · exp B)`. We follow Dyson. Repeated use of the Cauchy–Schwarz
inequality gives `tr (XY)^N ≤ tr (X^N Y^N)` when `N` is a power of two. For `X = exp(A / N)` and `Y = exp(B / N)`, the left
side tends to `tr exp(A + B)` by the Lie product formula.
-/

noncomputable section

open scoped ComplexOrder MatrixOrder
open RCLike (re)
open Real (exp)

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜} {c t : ℝ}

namespace GoldenThompson

/-! ## Traces of powers -/

theorem trace_pow_comm (X Y : Matrix n n 𝕜) : ∀ k : ℕ, ((X * Y) ^ k).trace = ((Y * X) ^ k).trace
  | 0 => by rw [pow_zero, pow_zero]
  | k + 1 => by rw [pow_succ, ← mul_assoc, mul_pow_mul, mul_assoc, trace_mul_comm, mul_assoc, ← pow_succ]

theorem two_mul_trace_pow_le (m : ℕ) (X Y : Matrix n n 𝕜) :
    2 * re ((X * Y) ^ 2 ^ m).trace ≤ re ((X * Xᴴ) ^ 2 ^ m).trace + re ((Y * Yᴴ) ^ 2 ^ m).trace := by
  induction m generalizing X Y with
  | zero =>
    have h := (posSemidef_self_mul_conjTranspose (X - Yᴴ)).re_trace_nonneg
    have flip : re (Yᴴ * Xᴴ).trace = re (X * Y).trace := by
      rw [← conjTranspose_mul, trace_conjTranspose]
      exact RCLike.conj_re _
    simp only [conjTranspose_sub, conjTranspose_conjTranspose, sub_mul, mul_sub, trace_sub, _root_.map_sub, flip,
      trace_mul_comm Yᴴ Y] at h
    simp only [pow_zero, pow_one]
    linarith
  | succ m ih =>
    have first := ih (X * Y) (X * Y)
    have second := ih (Y * Yᴴ) (Xᴴ * X)
    rw [conjTranspose_mul X Y, mul_assoc X Y (Yᴴ * Xᴴ), trace_pow_comm X (Y * (Yᴴ * Xᴴ))] at first
    rw [trace_pow_comm X Xᴴ]
    simp only [pow_succ' 2 m, pow_mul, sq]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc] at first second ⊢
    linarith

theorem trace_mul_pow_le (m : ℕ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    re ((A * B) ^ 2 ^ m).trace ≤ re (A ^ 2 ^ m * B ^ 2 ^ m).trace := by
  induction m generalizing A B with
  | zero => simp only [pow_zero, pow_one, le_refl]
  | succ m ih =>
    have square {X : Matrix n n 𝕜} (h : X.IsHermitian) : (X * X).IsHermitian := by rw [IsHermitian, conjTranspose_mul, h.eq]
    have first := two_mul_trace_pow_le m (A * B) (A * B)
    have second := ih (square hA) (square hB)
    rw [conjTranspose_mul, hA.eq, hB.eq, ← mul_assoc (A * B) B A, trace_pow_comm (A * B * B) A] at first
    simp only [pow_succ' 2 m, pow_mul, sq]
    simp only [mul_assoc] at first second ⊢
    linarith

/-! ## Norms of exponentials -/

theorem exp_bounds (hA : A.IsHermitian) (h : A.opNorm ≤ c) (t0 : 0 ≤ t) (small : t * c ≤ 1) :
    (cfc (fun x => exp (t * x)) A).opNorm ≤ exp (t * c) ∧
      (cfc (fun x => exp (t * x)) A - 1 - t • A).opNorm ≤ (t * c) ^ 2 ∧ (t • A).opNorm ≤ t * c := by
  have le (i : n) : |t * hA.eigenvalues i| ≤ t * c := by
    rw [abs_mul, abs_of_nonneg t0]
    exact mul_le_mul_of_nonneg_left ((hA.abs_eigenvalues_le_opNorm i).trans h) t0
  have rest : cfc (fun x => exp (t * x) - 1 - t * x) A = cfc (fun x => exp (t * x)) A - 1 - t • A := by
    rw [hA.cfc_sub, hA.cfc_sub, hA.cfc_one, hA.cfc_const_mul t fun x => x, hA.cfc_id]
  refine ⟨?_, ?_, ?_⟩
  · refine hA.opNorm_cfc_le (Real.exp_pos _).le fun i => ?_
    exact (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.2 (abs_le.1 (le i)).2)
  · rw [← rest]
    refine hA.opNorm_cfc_le (sq_nonneg _) fun i => ?_
    exact (Real.abs_exp_sub_one_sub_id_le ((le i).trans small)).trans (sq_le_sq' (abs_le.1 (le i)).1 (abs_le.1 (le i)).2)
  · rw [opNorm_real_smul, abs_of_nonneg t0]
    exact mul_le_mul_of_nonneg_left h t0

theorem opNorm_pow_sub_pow {M δ : ℝ} (one : 1 ≤ M) (hA : A.opNorm ≤ M) (hB : B.opNorm ≤ M) (h : (A - B).opNorm ≤ δ)
    (k : ℕ) : (A ^ k - B ^ k).opNorm ≤ k * M ^ k * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : A ^ (k + 1) - B ^ (k + 1) = (A ^ k - B ^ k) * A + B ^ k * (A - B) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub, sub_add_sub_cancel]
    have first := opNorm_mul_le_of_le ih hA
    have second := opNorm_mul_le_of_le ((opNorm_pow_le B k).trans (pow_le_pow_left₀ B.opNorm_nonneg hB k)) h
    have slack := mul_le_mul_of_nonneg_left one ((opNorm_nonneg _).trans second)
    rw [split, Nat.cast_succ, pow_succ M]
    exact (opNorm_add_le _ _).trans (by linarith)

theorem exp_inv_mul_pow (hA : A.IsHermitian) {N : ℕ} (h : N * t = 1) : cfc (fun x => exp (t * x)) A ^ N = cfc exp A := by
  rw [← hA.cfc_pow]
  exact hA.cfc_congr fun i => by rw [← Real.exp_nat_mul, ← mul_assoc, h, one_mul]

end GoldenThompson

open GoldenThompson

/-- The Lie product formula, with an error bound. Here `t = 1 / N`. -/
theorem IsHermitian.lie_product (hA : A.IsHermitian) (hB : B.IsHermitian) (hc : A.opNorm + B.opNorm ≤ c) {N : ℕ}
    (t0 : 0 ≤ t) (hN : N * t = 1) (small : t * c ≤ 1) :
    (cfc Real.exp (A + B) - (cfc (fun x => Real.exp (t * x)) A * cfc (fun x => Real.exp (t * x)) B) ^ N).opNorm ≤
      Real.exp (2 * c) * (Real.exp 1 + 4) * c ^ 2 * t := by
  obtain ⟨a1, a2, a3⟩ := exp_bounds hA (c := c) (by linarith [B.opNorm_nonneg]) t0 small
  obtain ⟨b1, b2, b3⟩ := exp_bounds hB (c := c) (by linarith [A.opNorm_nonneg]) t0 small
  obtain ⟨c1, c2, -⟩ := exp_bounds (hA.add hB) ((opNorm_add_le A B).trans hc) t0 small
  rw [← exp_inv_mul_pow (hA.add hB) hN]
  rw [smul_add] at c2
  generalize cfc (fun x => Real.exp (t * x)) A = X, cfc (fun x => Real.exp (t * x)) B = Y,
    cfc (fun x => Real.exp (t * x)) (A + B) = Z, t • A = P, t • B = Q at *
  have nonneg : 0 ≤ t * c := P.opNorm_nonneg.trans a3
  have step : (Z - X * Y).opNorm ≤ (Real.exp 1 + 4) * (t * c) ^ 2 := by
    have e : Z - X * Y = Z - 1 - (P + Q) - ((X - 1 - P) * Y + (Y - 1 - Q) + P * (Y - 1 - Q) + P * Q) := by
      simp only [_root_.sub_mul, _root_.mul_sub, _root_.one_mul, _root_.mul_one]
      abel
    have add {S T : Matrix n n 𝕜} {x y : ℝ} (hS : S.opNorm ≤ x) (hT : T.opNorm ≤ y) : (S + T).opNorm ≤ x + y :=
      (opNorm_add_le S T).trans (add_le_add hS hT)
    have := add (add (add (opNorm_mul_le_of_le a2 (b1.trans (Real.exp_le_exp.2 small))) b2)
      (opNorm_mul_le_of_le (a3.trans small) b2)) (opNorm_mul_le_of_le a3 b3)
    rw [e]
    exact (opNorm_sub_le _ _).trans (by linarith)
  refine (opNorm_pow_sub_pow (M := Real.exp (t * c + t * c)) (Real.one_le_exp (by linarith))
    (c1.trans (Real.exp_le_exp.2 (by linarith))) ((opNorm_mul_le_of_le a1 b1).trans_eq (Real.exp_add _ _).symm)
    step N).trans_eq ?_
  rw [← Real.exp_nat_mul, show N * (t * c + t * c) = 2 * c by linear_combination 2 * c * hN]
  linear_combination Real.exp (2 * c) * (Real.exp 1 + 4) * c ^ 2 * t * hN

/-- The Golden–Thompson inequality. -/
theorem IsHermitian.golden_thompson (hA : A.IsHermitian) (hB : B.IsHermitian) :
    re (cfc Real.exp (A + B)).trace ≤ re (cfc Real.exp A * cfc Real.exp B).trace := by
  obtain ⟨c, hc⟩ : ∃ c, A.opNorm + B.opNorm ≤ c := ⟨_, le_rfl⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (max c (Fintype.card n * (Real.exp (2 * c) * (Real.exp 1 + 4) * c ^ 2) / η))
    (one_lt_two (α := ℝ))
  have pos : (0 : ℝ) < 2 ^ m := by positivity
  have hN : ((2 ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ m)⁻¹ = 1 := by push_cast; exact mul_inv_cancel₀ pos.ne'
  have lie := hA.lie_product hB hc (inv_pos.2 pos).le hN ((inv_mul_le_one₀ pos).2 ((le_max_left _ _).trans hm.le))
  have error := ((RCLike.re_le_norm _).trans (norm_trace_le_card_mul_opNorm _)).trans
    (mul_le_mul_of_nonneg_left lie (Nat.cast_nonneg (Fintype.card n)))
  have dyson := trace_mul_pow_le m (A.isHermitian_cfc fun x => Real.exp (((2 : ℝ) ^ m)⁻¹ * x))
    (B.isHermitian_cfc fun x => Real.exp (((2 : ℝ) ^ m)⁻¹ * x))
  have tiny := (div_le_iff₀' pos).2 ((div_le_iff₀ hη).1 ((le_max_right _ _).trans hm.le))
  rw [exp_inv_mul_pow hA hN, exp_inv_mul_pow hB hN] at dyson
  rw [trace_sub, _root_.map_sub, ← _root_.mul_assoc, ← div_eq_mul_inv] at error
  exact (sub_le_iff_le_add'.1 (error.trans tiny)).trans (add_le_add dyson le_rfl)

end Matrix
