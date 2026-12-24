import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.RankNormalForm
import Shared.Algebra.Counting.RandomMatrix
import Shared.Probability.Basic

/-!
# A few fixed projections see the rank of every matrix

If `Φ` has rank `k`, and `P` and `Q` are uniform with `k` rows and `k` columns, then `P Φ Q` is invertible with
probability at least `1/16`. So a short list of pairs `(P, Q)` serves for all `Φ`. This is the non-uniform step in the
proof of Lemma 7.2 (b).
-/

noncomputable section

namespace LogDepthKeys

open Complexity Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k : ℕ} {Φ : Matrix ι κ F2}

/-- A linear map onto the square matrices gives a uniform matrix, which is invertible with probability above `1/4`. -/
theorem quarter_le_pr_isUnit {Ω : Type} [Finite Ω] [AddCommGroup Ω] (F : Ω → Matrix (Fin k) (Fin k) F2)
    (additive : ∀ a b, F (a + b) = F a + F b) (onto : Function.Surjective F) :
    1 / 4 ≤ (unif Ω).pr fun ω => IsUnit (F ω) :=
  quarter_lt_pr_isUnit.le.trans_eq (pr_unif_comp (law_of_surjective (.mk' F additive) onto) IsUnit).symm

/-- First `P` is good with probability `1/4`, and then `Q` is. -/
theorem le_pr_isUnit_mul_mul (h : k ≤ Φ.rank) :
    1 / 16 ≤ (unif (Matrix (Fin k) ι F2 × Matrix κ (Fin k) F2)).pr fun g => IsUnit (g.1 * Φ * g.2) := by
  classical
  obtain ⟨P₀, Q₀, one⟩ := (rank_le_rank_iff (A := Φ) (B := (1 : Matrix (Fin k) (Fin k) F2))).1 (by simpa using h)
  have first := quarter_le_pr_isUnit (fun P : Matrix (Fin k) ι F2 => P * Φ * Q₀) (by simp [Matrix.add_mul])
    fun Z => ⟨Z * P₀, by simp only [Matrix.mul_assoc] at one ⊢; rw [← one, Matrix.mul_one]⟩
  have second (P : Matrix (Fin k) ι F2) : (if IsUnit (P * Φ * Q₀) then 1 / 4 else 0) ≤
      (unif (Matrix κ (Fin k) F2)).pr fun Q => IsUnit (P * Φ * Q) := by
    split_ifs with hP
    · obtain ⟨inverse, h⟩ := hP.exists_right_inv
      exact quarter_le_pr_isUnit _ (Matrix.mul_add _) fun Z =>
        ⟨Q₀ * inverse * Z, by simp only [← Matrix.mul_assoc, h, Matrix.one_mul]⟩
    · exact Law.pr_nonneg _ _
  rw [pr_unif_prod]
  refine le_trans ?_ (Law.ex_mono _ second)
  rw [Law.ex_ite]
  linarith

/-- For matrices with fewer than `m` entries, `16 m` pairs suffice. -/
theorem exists_projections {m : ℕ} (hm : Fintype.card ι * Fintype.card κ < m) (k : ℕ) :
    ∃ g : Fin (16 * m) → Matrix (Fin k) ι F2 × Matrix κ (Fin k) F2,
      ∀ Φ : Matrix ι κ F2, k ≤ Φ.rank → ∃ c, IsUnit ((g c).1 * Φ * (g c).2) := by
  classical
  have missed (Φ : {Φ : Matrix ι κ F2 // k ≤ Φ.rank}) :
      ((unif (Fin (16 * m) → Matrix (Fin k) ι F2 × Matrix κ (Fin k) F2)).pr fun g =>
        ∀ c, ¬IsUnit ((g c).1 * Φ.1 * (g c).2)) ≤ (1 / 2) ^ m := by
    rw [pr_unif_forall fun g : Matrix (Fin k) ι F2 × Matrix κ (Fin k) F2 => ¬IsUnit (g.1 * Φ.1 * g.2), Fintype.card_fin]
    calc _ ≤ (15 / 16 : ℝ) ^ (16 * m) :=
          pow_le_pow_left₀ (Law.pr_nonneg _ _) (by rw [Law.pr_not]; linarith [le_pr_isUnit_mul_mul Φ.2]) _
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have few : Fintype.card {Φ : Matrix ι κ F2 // k ≤ Φ.rank} < 2 ^ m := by
    refine (Fintype.card_subtype_le _).trans_lt (lt_of_eq_of_lt ?_ (Nat.pow_lt_pow_right one_lt_two hm))
    rw [← Fintype.card_congr of]
    simp [pow_mul']
  obtain ⟨g, hg⟩ := Law.exists_forall_not _ ((Finset.sum_le_sum fun Φ _ => missed Φ).trans_lt (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
    exact_mod_cast few))
  exact ⟨g, fun Φ hΦ => by simpa using hg ⟨Φ, hΦ⟩⟩

end LogDepthKeys
