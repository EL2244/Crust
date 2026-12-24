import AlekhnovichSize.Background.Sparse
import Shared.LinearAlgebra.Subspaces
import Shared.Probability.Concentration.Chebyshev
import Shared.Probability.Concentration.Jensen

/-!
# Sums of rows seldom fall in a small set (Lemma B.2, Steps 4 and 5)

Independent sums of the rows of a uniform matrix `H` are independent and uniform. So it is very unlikely that a noticeable fraction
of them lies in a set of small measure, even if the set is chosen after seeing `r` other sums. "Very" is the point: the
probability is an `s`-th power, where `s` is almost the number of rows that are left.
-/

noncomputable section
namespace AlekhnovichSize.EverySparse
open Complexity Cryptography Matrix

variable {m N r s : ℕ} {μ : ℝ}

/-- The matrix `U H`, as a list of rows. -/
def rowSums (U : Fin r → Str m) (H : Matrix (Fin m) (Fin N) F2) : Fin r → Str N := fun i => U i ᵥ* H

/-- If `u` is not in the span of `U`, then `u H` is uniform given `U H`. -/
theorem ex_fresh_row {U : Fin r → Str m} {u : Str m} (fresh : ¬∃ c, (of U)ᵀ *ᵥ c = u) (φ : (Fin r → Str N) → Str N → ℝ) :
    ((unif _).ex fun H => φ (rowSums U H) (u ᵥ* H)) = (unif _).ex fun H => (unif _).ex (φ (rowSums U H)) := by
  simp only [exists_mulVec_eq_iff, vecMul_transpose, not_forall] at fresh
  obtain ⟨w, hU, hu⟩ := fresh
  have hU (i) : U i ⬝ᵥ w = 0 := congrFun hU i
  have hu : u ⬝ᵥ w = 1 := dotProduct_comm u w ▸ F2.eq_one_of_ne_zero hu
  -- Adding `w xᵀ` to `H` moves `u H` by `x` and leaves `U H` alone.
  have shift (x : Str N) : ((unif _).ex fun H => φ (rowSums U H) (u ᵥ* H + x)) =
      (unif _).ex fun H => φ (rowSums U H) (u ᵥ* H) := by
    refine Eq.trans (Law.ex_congr _ fun H => ?_) (ex_unif_comp (law_add_right (vecMulVec w x)) _)
    unfold rowSums
    simp [vecMul_add, vecMul_vecMulVec, hU, hu]
  rw [← (Law.ex_congr (unif _) shift).trans (Law.ex_const _ _), Law.ex_comm]
  exact Law.ex_congr _ fun H => ex_unif_comp (law_add_left _) _

private theorem pr_spanned_le (U : Fin r → Str m) : ((unif (Str m)).pr fun u => ∃ c, (of U)ᵀ *ᵥ c = u) ≤ 2 ^ r / 2 ^ m := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ m) fun c => ?_).trans_eq (by simp [div_eq_mul_inv])
  exact (Law.pr_mono _ fun _ => Eq.symm).trans (by simp [pr_unif_eq])

/-- The `s`-th moment of the fraction of the sums `u H` that lie in a set of measure `μ`. The weight `ψ` is there for the induction,
which reveals one more sum at each step. -/
theorem ex_hits_pow_le (U : Fin r → Str m) {Z : (Fin r → Str N) → Str N → Prop} (small : ∀ P, (unif _).pr (Z P) ≤ μ)
    (room : 2 ^ (r + s) / 2 ^ m ≤ μ) {ψ : (Fin r → Str N) → ℝ} (nonneg : ∀ P, 0 ≤ ψ P) :
    ((unif _).ex fun H => ψ (rowSums U H) * ((unif _).pr fun u => Z (rowSums U H) (u ᵥ* H)) ^ s) ≤
      (2 * μ) ^ s * (unif _).ex fun H => ψ (rowSums U H) := by
  classical
  have μ0 : 0 ≤ μ := le_trans (by positivity) room
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    set total := (unif _).ex fun H : Matrix (Fin m) (Fin N) F2 => ψ (rowSums U H)
    have total0 : 0 ≤ total := Law.ex_nonneg _ _ fun _ => nonneg _
    let hit (P x) := ψ P * if Z P x then 1 else 0
    have one (u : Str m) : ((unif _).ex fun H => hit (rowSums U H) (u ᵥ* H)) ≤
        total * if ∃ c, (of U)ᵀ *ᵥ c = u then 1 else μ := by
      rw [← Law.ex_mul_const]
      split_ifs with spanned
      · exact Law.ex_mono _ fun H => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (nonneg _)
      · rw [ex_fresh_row spanned]
        refine Law.ex_mono _ fun H => ?_
        rw [Law.ex_const_mul, ← Law.pr_eq]
        exact mul_le_mul_of_nonneg_left (small _) (nonneg _)
    have spanned := (pr_spanned_le U).trans (le_trans (by gcongr <;> norm_num) room)
    calc _ = (unif _).ex fun u => (unif _).ex fun H =>
            hit (rowSums U H) (u ᵥ* H) * ((unif _).pr fun u => Z (rowSums U H) (u ᵥ* H)) ^ s := by
          rw [Law.ex_comm]
          simp only [hit, Law.ex_mul_const, Law.ex_const_mul, ← Law.pr_eq]
          exact Law.ex_congr _ fun H => by ring
      _ ≤ (unif _).ex fun u => (2 * μ) ^ s * (total * if ∃ c, (of U)ᵀ *ᵥ c = u then 1 else μ) := Law.ex_mono _ fun u =>
          (ih (Fin.cons u U) (Z := fun P => Z (Fin.tail P)) (fun _ => small _) (by rwa [add_assoc, add_comm 1])
            (ψ := fun P => hit (Fin.tail P) (P 0)) fun _ => mul_nonneg (nonneg _) (by split_ifs <;> norm_num)).trans
            (mul_le_mul_of_nonneg_left (one u) (by positivity))
      _ ≤ (2 * μ) ^ s * (total * (2 * μ)) := by
          rw [Law.ex_const_mul, Law.ex_const_mul, Law.ex_ite]
          gcongr
          linarith [mul_nonneg ((unif (Str m)).pr_nonneg fun u => ∃ c, (of U)ᵀ *ᵥ c = u) μ0]
      _ = _ := by ring

/-- **Step 5.** Few matrices put a fraction `β` of their sums in sets of measure `μ`. -/
theorem pr_often_hits_le {Z : (Fin r → Str N) → Str N → Prop} {β : ℝ} (small : ∀ P, (unif _).pr (Z P) ≤ μ)
    (room : 2 ^ (r + s) / 2 ^ m ≤ μ) (pos : 0 < β) :
    ((unif (Matrix (Fin m) (Fin N) F2)).pr fun H => β ≤ (unif _).ex fun U => (unif _).pr fun u => Z (rowSums U H) (u ᵥ* H)) ≤
      (2 * μ / β) ^ s := by
  refine (Law.pr_mono _ fun H h =>
    (pow_le_pow_left₀ pos.le h s).trans (Law.jensen_pow _ (fun _ _ => Law.pr_nonneg _ _) s)).trans ?_
  refine (Law.pr_ge_le _ (fun H => Law.ex_nonneg _ _ fun U => pow_nonneg (Law.pr_nonneg _ _) s) (pow_pos pos s)).trans ?_
  rw [div_pow, Law.ex_comm]
  gcongr
  exact Law.ex_le_const _ fun U => by simpa using ex_hits_pow_le U small room (ψ := fun _ => 1) fun _ => zero_le_one

/-- **Step 4.** If a function `φ P` has a small variance, then the set where it is well below its mean is small. So for few
matrices is its mean over the sums of rows noticeably lower than its mean over all vectors. -/
theorem pr_drop_le {φ : (Fin r → Str N) → Str N → ℝ} {q : ℝ} (nonneg : ∀ P x, 0 ≤ φ P x) (le_one : ∀ P x, φ P x ≤ 1)
    (room : 2 ^ (r + s) / 2 ^ m ≤ μ) (pos : 0 < q) :
    ((unif (Matrix (Fin m) (Fin N) F2)).pr fun H =>
      ((unif _).ex fun U => (unif _).variance (φ (rowSums U H))) ≤ 32 * q ^ 3 * μ ∧
      ((unif _).ex fun U => (unif _).ex fun u => φ (rowSums U H) (u ᵥ* H)) + 8 * q ≤
        (unif _).ex fun U => (unif _).ex (φ (rowSums U H))) ≤ (μ / q) ^ s := by
  have μ0 : 0 < μ := lt_of_lt_of_le (by positivity) room
  have v0 : 0 < μ * (4 * q) ^ 2 := by positivity
  let Z (P x) := (unif _).variance (φ P) ≤ μ * (4 * q) ^ 2 ∧ φ P x ≤ (unif _).ex (φ P) - 4 * q
  have small (P) : (unif _).pr (Z P) ≤ μ := by
    by_cases h : (unif _).variance (φ P) ≤ μ * (4 * q) ^ 2
    · exact (Law.pr_mono _ fun _ => And.right).trans
        ((Law.chebyshev_lower _ _ (by positivity)).trans ((div_le_iff₀ (by positivity)).2 h))
    · exact (Law.pr_eq_zero _ fun _ hZ => h hZ.1).trans_le μ0.le
  have drop (P x) : (unif _).ex (φ P) ≤
      φ P x + 4 * q + (if Z P x then 1 else 0) + (unif _).variance (φ P) / (μ * (4 * q) ^ 2) := by
    have := (unif _).ex_le_const (le_one P)
    have := nonneg P x
    have := div_nonneg ((unif _).variance_nonneg (φ P)) v0.le
    split_ifs with h
    · linarith
    rcases not_and_or.1 h with h | h
    · linarith [(one_le_div v0).2 (not_le.1 h).le]
    · linarith [not_le.1 h]
  rw [← mul_div_mul_left μ q two_ne_zero]
  refine le_trans (Law.pr_mono _ fun H ⟨variance, low⟩ => ?_) (pr_often_hits_le small room (by positivity))
  have mean := (unif _).ex_mono fun U => (unif _).ex_mono fun u => drop (rowSums U H) (u ᵥ* H)
  simp only [Law.ex_add, Law.ex_const, Law.ex_div_const, ← Law.pr_eq] at mean
  have : ((unif _).ex fun U => (unif _).variance (φ (rowSums U H))) / (μ * (4 * q) ^ 2) ≤ 2 * q :=
    (div_le_iff₀ v0).2 (by linarith)
  linarith

end AlekhnovichSize.EverySparse
