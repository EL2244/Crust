import OneKey.Game.Martingale
import Shared.Probability.Matrix.Azuma
import Shared.LinearAlgebra.OperatorNorm

/-!
# The matrix Azuma inequality along a history

This is the method of Ahlswede and Winter. The norm of a matrix `B` is the largest eigenvalue of the symmetric matrix that
has `B` and `Bᵀ` off the diagonal. The trace of the exponential of that matrix, discounted by a constant factor for each
query, is a supermartingale. The inequality for one step, which rests on that of Golden and Thompson, is in the shared
library.
-/

noncomputable section
namespace OneKey.Events
open Cryptography Finset Matrix Real

variable {ι X α : Type}

/-- The symmetric matrix with the blocks `B` and `Bᵀ` off the diagonal. -/
def dilate (B : Matrix X X ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ := fromBlocks 0 B Bᵀ 0

theorem isHermitian_dilate (B : Matrix X X ℝ) : (dilate B).IsHermitian := isHermitian_zero.fromBlocks rfl isHermitian_zero

theorem dilate_add (B C : Matrix X X ℝ) : dilate (B + C) = dilate B + dilate C := by simp [dilate, fromBlocks_add]

theorem dilate_zero : dilate (0 : Matrix X X ℝ) = 0 := fromBlocks_zero

variable [Fintype X]

theorem dilate_mulVec (B : Matrix X X ℝ) (u v : X → ℝ) : dilate B *ᵥ Sum.elim u v = Sum.elim (B *ᵥ v) (Bᵀ *ᵥ u) := by
  simp [dilate, fromBlocks_mulVec]

theorem opNorm_dilate_le (B : Matrix X X ℝ) : (dilate B).opNorm ≤ B.opNorm := by
  refine (opNorm_le_iff_sq B.opNorm_nonneg).2 fun v => ?_
  rw [← Sum.elim_comp_inl_inr v, dilate_mulVec, l2Norm_sq_sumElim, l2Norm_sq_sumElim]
  have := Bᵀ.l2Norm_mulVec_sq_le (v ∘ Sum.inl)
  rw [opNorm_transpose] at this
  linarith [B.l2Norm_mulVec_sq_le (v ∘ Sum.inr)]

variable [DecidableEq X]

theorem opNorm_le_of_dilate {B : Matrix X X ℝ} {z : ℝ} (pos : 0 < z) (le : ∀ j, (isHermitian_dilate B).eigenvalues j ≤ z) :
    B.opNorm ≤ z := by
  have form (v : X ⊕ X → ℝ) : v ⬝ᵥ dilate B *ᵥ v ≤ z * l2Norm v ^ 2 := by
    have diag := (isHermitian_dilate B).isDiagonalization
    refine (diag.re_dotProduct_mulVec_eq v).trans_le ?_
    rw [l2Norm_sq, ← diag.sum_norm_sq v, Finset.mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le j) (sq_nonneg _)
  refine (opNorm_le_iff_sq pos.le).2 fun v => le_of_mul_le_mul_left ?_ pos
  have cross : v ⬝ᵥ Bᵀ *ᵥ B *ᵥ v = l2Norm (B *ᵥ v) ^ 2 := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_self_eq_l2Norm_sq]
  have := form (Sum.elim (B *ᵥ v) (z • v))
  rw [dilate_mulVec, sumElim_dotProduct_sumElim, mulVec_smul, dotProduct_smul, smul_dotProduct, cross,
    dotProduct_self_eq_l2Norm_sq, l2Norm_sq_sumElim, l2Norm_smul, Real.norm_eq_abs, abs_of_pos pos, smul_eq_mul] at this
  linarith

/-- The trace of `exp (l • dilate B)`, a smooth substitute for `exp (l * ‖B‖)`. -/
def traceExp (l : ℝ) (B : Matrix X X ℝ) : ℝ := (cfc (fun x => exp (l * x)) (dilate B)).trace

theorem traceExp_eq_sum (l : ℝ) (B : Matrix X X ℝ) : traceExp l B = ∑ j, exp (l * (isHermitian_dilate B).eigenvalues j) :=
  (isHermitian_dilate B).trace_cfc _

theorem traceExp_nonneg (l : ℝ) (B : Matrix X X ℝ) : 0 ≤ traceExp l B := by
  rw [traceExp_eq_sum]
  positivity

theorem traceExp_zero (l : ℝ) : traceExp l (0 : Matrix X X ℝ) = 2 * Fintype.card X := by
  simp [traceExp, dilate_zero, two_mul]

theorem exp_le_traceExp {B : Matrix X X ℝ} {l z : ℝ} (hl : 0 ≤ l) (pos : 0 < z) (lt : z < B.opNorm) :
    exp (l * z) ≤ traceExp l B := by
  obtain ⟨j, hj⟩ := not_forall.1 (mt (opNorm_le_of_dilate pos) (not_le.2 lt))
  rw [traceExp_eq_sum]
  exact (exp_le_exp.2 (mul_le_mul_of_nonneg_left (not_le.1 hj).le hl)).trans
    (single_le_sum (f := fun j => exp (l * (isHermitian_dilate B).eigenvalues j)) (fun _ _ => (exp_pos _).le) (mem_univ j))

/-- One step: an increment of mean zero and norm at most `b`. -/
theorem sum_traceExp_add_le (l : ℝ) (B : Matrix X X ℝ) {F : Finset X} {Y : X → Matrix X X ℝ} {b : ℝ}
    (centred : ∑ y ∈ F, Y y = 0) (bounded : ∀ y, (Y y).opNorm ≤ b) :
    ∑ y ∈ F, traceExp l (Y y + B) ≤ #F * (exp (b ^ 2 * l ^ 2 / 2) * traceExp l B) := by
  rcases F.eq_empty_or_nonempty with rfl | ne
  · simp
  have entries (a c : X) : ∑ y ∈ F, Y y a c = 0 := by rw [← Matrix.sum_apply, centred, Matrix.zero_apply]
  rw [← div_le_iff₀' (Nat.cast_pos.2 ne.card_pos), ← ex_unifOn F ne]
  simp only [traceExp, add_comm _ B, dilate_add]
  refine Law.ex_sum_exp_add_le (isHermitian_dilate B) (fun y => isHermitian_dilate (Y y)) ?_
    (fun y _ => (opNorm_dilate_le _).trans (bounded y)) l
  rintro (a | a) (c | c) <;> simp [ex_unifOn, dilate, entries]

variable [DecidableEq ι]

/-- Increments of norm at most `b` that occur only at queries to permutation `i`, with mean zero over the possible
answers. -/
structure Increments (Y : History ι X → Step ι X → Matrix X X ℝ) (i : ι) (b : ℝ) : Prop where
  silent : ∀ past s, s.letter.1 ≠ i → Y past s = 0
  centred : ∀ past σ x, ∑ y ∈ free past σ, Y past ⟨σ, x, y⟩ = 0
  bounded : ∀ past s, (Y past s).opNorm ≤ b

variable {Y : History ι X → Step ι X → Matrix X X ℝ} {i : ι} {b : ℝ}

theorem Increments.opNorm_le (hY : Increments Y i b) (h : History ι X) : (sumAlong Y h).opNorm ≤ b * used h i := by
  induction h with
  | nil => simp [sumAlong, used]
  | cons s past ih =>
    rw [sumAlong, used_cons]
    split_ifs with hs
    · push_cast
      linarith [opNorm_add_le (Y past s) (sumAlong Y past), hY.bounded past s]
    · rwa [hY.silent past s hs, zero_add, add_zero]

variable [Fintype ι] {D : QueryAlg (ι × Bool × X) X α} {budget : ι → ℕ}

theorem Increments.ex_traceExp_le (hY : Increments Y i b) (hD : Within D budget) (l : ℝ) :
    ((unif (World ι X)).ex fun ω => traceExp l (sumAlong Y (history D ω))) ≤
      2 * Fintype.card X * exp (b ^ 2 * l ^ 2 / 2) ^ budget i := by
  have one : 1 ≤ exp (b ^ 2 * l ^ 2 / 2) := one_le_exp (by positivity)
  have potential := ex_potential_le hD (fun h => traceExp l (sumAlong Y h) / exp (b ^ 2 * l ^ 2 / 2) ^ used h i)
    fun h σ x _ => by
      by_cases hσ : σ.1 = i
      · simp only [sumAlong, used_cons, ite_eq_left hσ, ← Finset.sum_div]
        refine (div_le_div_of_nonneg_right (sum_traceExp_add_le l _ (hY.centred h σ x) fun y => hY.bounded _ _)
          (by positivity)).trans_eq ?_
        rw [pow_succ _ (used h i)]
        field_simp
      · simp [sumAlong, used_cons, hσ, fun y => hY.silent h ⟨σ, x, y⟩ hσ]
  rw [← div_le_iff₀ (by positivity), ← Law.ex_div_const]
  refine le_trans (Law.ex_mono _ fun ω => ?_) (potential.trans_eq (by simp [sumAlong, used, traceExp_zero]))
  exact div_le_div_of_nonneg_left (traceExp_nonneg _ _) (by positivity) (pow_le_pow_right₀ one (hD.used_le ω i))

/-- **The matrix Azuma inequality** (Lemma 8.4). -/
theorem Increments.azuma (hY : Increments Y i b) (hD : Within D budget) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) :
    ((unif (World ι X)).pr fun ω => b * √(budget i) * t < (sumAlong Y (history D ω)).opNorm) ≤
      2 * Fintype.card X * exp (-t ^ 2 / 2) := by
  have root : √(budget i) ^ 2 = budget i := sq_sqrt (Nat.cast_nonneg _)
  rcases (mul_nonneg hb (sqrt_nonneg (budget i))).eq_or_lt with zero | pos
  · refine (Law.pr_eq_zero _ fun ω => not_lt.2 ((hY.opNorm_le _).trans ?_)).trans_le (by positivity)
    calc b * used (history D ω) i ≤ b * √(budget i) ^ 2 := by rw [root]; gcongr; exact hD.used_le ω i
      _ = b * √(budget i) * t := by rw [sq, ← mul_assoc, ← zero, zero_mul, zero_mul]
  obtain ⟨l, hl, rfl⟩ : ∃ l, 0 ≤ l ∧ t = b * √(budget i) * l :=
    ⟨t / _, div_nonneg ht.le pos.le, (mul_div_cancel₀ _ pos.ne').symm⟩
  refine (Law.pr_mono _ fun ω => exp_le_traceExp hl (mul_pos pos ht)).trans <|
    (Law.pr_ge_le _ (fun _ => traceExp_nonneg _ _) (exp_pos _)).trans <|
    (div_le_iff₀ (exp_pos _)).2 <| (hY.ex_traceExp_le hD l).trans_eq ?_
  rw [mul_assoc _ (exp _), ← exp_add, ← exp_nat_mul]
  congr 2
  linear_combination -(b ^ 2 * l ^ 2 / 2) * root

end OneKey.Events
