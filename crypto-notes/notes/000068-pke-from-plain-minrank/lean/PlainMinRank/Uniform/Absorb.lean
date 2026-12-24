import PlainMinRank.Rules.Noise
import Shared.LinearAlgebra.Rank
import Shared.Algebra.Counting.RandomMatrix

/-!
# Random matrices of full rank, and column spaces that add

An oblong uniform matrix almost always has full rank (Lemma 6.1(a)). The consequence `pr_not_absorbs` is the probabilistic part of
Lemma 11.3.
-/

namespace PlainMinRank.Uniform
open Complexity Matrix Noise

variable {p a c : Type} [Fintype p] [Fintype a] [Fintype c]

/-- A matrix is the product of two factors of its own rank, which have one-sided inverses. -/
theorem exists_factorization (A : Matrix p c F2) : ∃ (L : Matrix p (Fin A.rank) F2) (L' : Matrix (Fin A.rank) p F2)
    (Q : Matrix (Fin A.rank) c F2) (Q' : Matrix c (Fin A.rank) F2), L * Q = A ∧ L' * L = 1 ∧ Q * Q' = 1 := by
  obtain ⟨L, Q, eq, hL, hQ⟩ := exists_rank_factorization (A := A) rfl
  obtain ⟨L', hL⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hL.trans (Fintype.card_fin _).symm)
  obtain ⟨Q', hQ⟩ := rank_eq_card_height_iff_exists_right_inverse.1 (hQ.trans (Fintype.card_fin _).symm)
  exact ⟨L, L', Q, Q', eq.symm, hL, hQ⟩

theorem pr_no_right_inverse [DecidableEq p] :
    ((unif (Matrix p c F2)).pr fun G => ¬∃ G' : Matrix c p F2, G * G' = 1) ≤ 2 ^ Fintype.card p / 2 ^ Fintype.card c := by
  simpa [rank_eq_card_height_iff_exists_right_inverse] using pr_rank_ne_card_height_le (m := p) (n := c) (K := F2)

/-- A uniform matrix times a matrix of full column rank is uniform. -/
theorem law_mul_of_left_inverse [DecidableEq c] {L : Matrix p c F2} {L' : Matrix c p F2} (h : L' * L = 1) :
    (law fun G : Matrix a p F2 => G * L) = unif _ :=
  law_of_onto (fun G : Matrix a p F2 => G * L) fun G => ⟨G * L', by simp only [Matrix.mul_assoc, h, Matrix.mul_one]⟩

/-- **Column spaces add.** If random combinations of the columns of `L` are added to a matrix `E` of low rank, the result almost
always has all columns of `L` in its column space. -/
theorem pr_not_absorbs (E : Matrix p c F2) (L : Matrix p a F2) :
    ((unif (Matrix a c F2)).pr fun T => ¬∃ C : Matrix c a F2, (E + L * T) * C = L) ≤
      2 ^ (Fintype.card a + E.rank) / 2 ^ Fintype.card c := by
  classical
  -- The columns of `N` are a basis of the kernel of `E`, and `T` is almost always surjective on that kernel.
  obtain ⟨P, -, Q, Q', eq, -, hQ⟩ := exists_factorization E
  obtain ⟨N, N', R, R', eq', hN, hR⟩ := exists_factorization (1 + Q' * Q)
  have kernel : E * N = 0 := by
    have : P * Q * (1 + Q' * Q) = 0 := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul, ZModModule.add_self]
    rw [← Matrix.mul_one N, ← hR, ← Matrix.mul_assoc N, eq', ← Matrix.mul_assoc, ← congrArg (· * (1 + Q' * Q)) eq, this,
      Matrix.zero_mul]
  have large : Fintype.card c ≤ (1 + Q' * Q).rank + E.rank := by
    have := rank_add_le (1 + Q' * Q) (Q' * Q)
    rw [add_add_cancel_right, rank_one] at this
    exact this.trans (Nat.add_le_add_left ((rank_mul_le_right _ _).trans (by simpa using Q.rank_le_card_height)) _)
  refine (Law.pr_mono _ fun T bad => ?_).trans (((pr_unif_comp (law_mul_of_left_inverse (a := a) hN) _).trans_le
    pr_no_right_inverse).trans ?_)
  · refine fun ⟨C, hC⟩ => bad ⟨N * C, ?_⟩
    rw [Matrix.add_mul, ← Matrix.mul_assoc, kernel, Matrix.zero_mul, zero_add, Matrix.mul_assoc, ← Matrix.mul_assoc T, hC,
      Matrix.mul_one]
  · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add, Fintype.card_fin]
    exact pow_le_pow_right₀ one_le_two (by omega)

end PlainMinRank.Uniform
