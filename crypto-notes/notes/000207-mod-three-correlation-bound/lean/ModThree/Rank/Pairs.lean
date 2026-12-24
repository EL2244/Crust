import Shared.LinearAlgebra.RankBlocks
import Shared.LinearAlgebra.RankNormalForm

/-!
# Maps that square to zero

Such a map `N` has a basis made of `rank N` pairs `u ↦ v ↦ 0` and of unpaired vectors. Instead of choosing that basis, we
use the map `H` that sends each `v` back to its `u`, and the projection `E` on the unpaired vectors. The last two theorems
say what happens to ranks when a block with leading part `N` joins the others, in Section 5 and in Section 6.
-/

noncomputable section

namespace ModThree

open Matrix Kronecker

variable {I J K : Type} [Field K] [Fintype I] [Fintype J] {N : Matrix I I K}

/-- The number of unpaired vectors. -/
def unpaired (N : Matrix I I K) : ℕ := Fintype.card I - 2 * N.rank

theorem unpaired_add (square : N * N = 0) : unpaired N + 2 * N.rank = Fintype.card I := by
  have := rank_add_rank_le_card_of_mul_eq_zero square
  unfold unpaired
  omega

/-- If `Y` is zero where the rows picked by `L` meet the columns picked by `R`, its rank is at least the rank of those
rows plus the rank of those columns. -/
theorem rank_add_rank_le_of_triangular {L Y R : Matrix I I K} (corner : L * (Y * R) = 0) :
    (L * Y).rank + (Y * R).rank ≤ Y.rank := by
  simpa [mul_assoc, corner] using rank_mul_add_rank_mul_le L Y R

variable [DecidableEq I] [DecidableEq J]

/-- The maps `H` and `E` exist, with the properties that we use. -/
theorem exists_pairs (square : N * N = 0) :
    ∃ H E : Matrix I I K, N * H * N = N ∧ H * H = 0 ∧ N * E = 0 ∧ H * E = 0 ∧ unpaired N ≤ E.rank := by
  have square' (A : Matrix I I K) : N * (N * A) = 0 := by rw [← mul_assoc, square, zero_mul]
  obtain ⟨H, back, forth, twice⟩ : ∃ H, N * H * N = N ∧ H * N * H = H ∧ H * H = 0 := by
    obtain ⟨A, inverse⟩ := N.exists_mul_mul_eq_self
    have inverse' (B : Matrix I I K) : N * (A * (N * B)) = N * B := by simp only [← mul_assoc, inverse]
    rw [mul_assoc] at inverse
    refine ⟨(1 - N * A) * (A * N * A), ?_, ?_, ?_⟩ <;> simp [mul_sub, sub_mul, mul_assoc, square', inverse, inverse']
  refine ⟨H, 1 - (H * N + N * H), back, twice, by simp [mul_sub, mul_add, ← mul_assoc, back, square],
    by simp [mul_sub, mul_add, ← mul_assoc, forth, twice], ?_⟩
  have whole := Matrix.rank_add_le (1 - (H * N + N * H)) (H * N + N * H)
  rw [sub_add_cancel, Matrix.rank_one] at whole
  have := (Matrix.rank_add_le (H * N) (N * H)).trans (add_le_add (rank_mul_le_right _ _) (rank_mul_le_left _ _))
  unfold unpaired
  omega

/-- With a pair, a chain of `M` becomes one chain that is a step longer and one that is a step shorter. With an unpaired
vector it stays as it is. This says so in terms of the ranks of powers. -/
theorem rank_pow_kroneckerSum (square : N * N = 0) (M : Matrix J J K) {a : ℕ} (unit : ((a + 1 : ℕ) : K) ≠ 0) :
    N.rank * ((M ^ a).rank + (M ^ (a + 2)).rank) + unpaired N * (M ^ (a + 1)).rank ≤
      ((N ⊗ₖ 1 + 1 ⊗ₖ M : Matrix (I × J) (I × J) K) ^ (a + 1)).rank := by
  have binomial (a : ℕ) : (N ⊗ₖ 1 + 1 ⊗ₖ M : Matrix (I × J) (I × J) K) ^ (a + 1) =
      1 ⊗ₖ (M ^ (a + 1)) + (((a + 1 : ℕ) : K) • N) ⊗ₖ (M ^ a) := by
    induction a with
    | zero => simp [add_comm]
    | succ a ih =>
      rw [pow_succ, ih, Nat.cast_succ (a + 1), add_smul, add_kronecker]
      simp only [mul_add, add_mul, ← mul_kronecker_mul, smul_mul_assoc, square, smul_zero, zero_kronecker, one_mul, mul_one,
        one_smul, ← pow_succ]
      abel
  rw [binomial, unpaired, ← Matrix.rank_smul unit N, ← unpaired]
  replace square : ((a + 1 : ℕ) : K) • N * ((a + 1 : ℕ) : K) • N = 0 := by simp [square]
  generalize ((a + 1 : ℕ) : K) • N = N at *
  obtain ⟨H, E, back, twice, NE, HE, many⟩ := exists_pairs square
  have pairs : (N * H).rank = N.rank :=
    (rank_mul_le_left _ _).antisymm (by simpa only [back] using rank_mul_le_left (N * H) N)
  set Y : Matrix (I × J) (I × J) K := 1 ⊗ₖ (M ^ (a + 1)) + N ⊗ₖ (M ^ a)
  -- `Y` is block triangular, with these three blocks on its diagonal.
  have same : Y * E ⊗ₖ 1 = E ⊗ₖ (M ^ (a + 1)) := by simp [Y, add_mul, ← mul_kronecker_mul, NE]
  have longer : N ⊗ₖ 1 * ((N + H) ⊗ₖ 1 * Y) * H ⊗ₖ 1 = (N * H) ⊗ₖ (M ^ a) := by
    simp [Y, add_mul, mul_add, ← mul_kronecker_mul, ← mul_assoc, square, back, mul_assoc N H H, twice]
  have shorter : (N + H) ⊗ₖ 1 * Y * (H ⊗ₖ M - (N * H) ⊗ₖ 1) = (N * H) ⊗ₖ (M ^ (a + 2)) := by
    simp [Y, add_mul, mul_add, mul_sub, ← mul_kronecker_mul, ← mul_assoc, square, mul_assoc H N N, twice, ← pow_succ]
  have outer := rank_add_rank_le_of_triangular (L := (N + H) ⊗ₖ 1) (Y := Y) (R := E ⊗ₖ 1)
    (by simp [same, ← mul_kronecker_mul, add_mul, NE, HE])
  have inner := rank_add_rank_le_of_triangular (L := N ⊗ₖ 1) (Y := (N + H) ⊗ₖ 1 * Y) (R := H ⊗ₖ M - (N * H) ⊗ₖ 1)
    (by rw [shorter]; simp [← mul_kronecker_mul, ← mul_assoc, square])
  have first := (congrArg Matrix.rank longer).ge.trans (rank_mul_le_left _ _)
  rw [same, rank_kronecker] at outer
  rw [shorter, rank_kronecker, pairs] at inner
  rw [rank_kronecker, pairs] at first
  have := Nat.mul_le_mul_right (M ^ (a + 1)).rank many
  rw [mul_add]
  omega

/-- In the sum `N + χM` with alternating signs `χ`, a product of basis vectors stays unpaired only if both factors are.
The sum is block triangular: it acts like `N` on the pairs of `N`, and like `M` on the unpaired vectors of `N`. -/
theorem unpaired_signedSum {χ : Matrix I I K} {M : Matrix J J K} (square : N * N = 0) (square' : M * M = 0)
    (involution : χ * χ = 1) (anti : N * χ = -(χ * N)) : unpaired (N ⊗ₖ 1 + χ ⊗ₖ M) ≤ unpaired N * unpaired M := by
  obtain ⟨H, E, back, twice, NE, HE, many⟩ := exists_pairs square
  set Y : Matrix (I × J) (I × J) K := N ⊗ₖ 1 + χ ⊗ₖ M
  have cancel (A : Matrix I I K) : χ * (χ * A) = A := by rw [← mul_assoc, involution, one_mul]
  have on_unpaired : Y * E ⊗ₖ 1 = (χ * E) ⊗ₖ M := by simp [Y, add_mul, ← mul_kronecker_mul, NE]
  have on_pairs : (H * χ) ⊗ₖ 1 * Y * H ⊗ₖ 1 = (H * χ * N * H) ⊗ₖ (1 : Matrix J J K) := by
    simp [Y, add_mul, mul_add, ← mul_kronecker_mul, mul_assoc, cancel, involution, twice]
  have triangular := rank_add_rank_le_of_triangular (L := (H * χ) ⊗ₖ 1) (Y := Y) (R := E ⊗ₖ 1)
    (by simp [on_unpaired, ← mul_kronecker_mul, mul_assoc, cancel, HE])
  have first := (congrArg Matrix.rank on_pairs).ge.trans (rank_mul_le_left _ _)
  rw [on_unpaired, rank_kronecker] at triangular
  rw [rank_kronecker, Matrix.rank_one] at first
  have all_pairs : N.rank ≤ (H * χ * N * H).rank := by
    refine le_of_eq_of_le ?_ (rank_mul_mul_le N _ (N * χ))
    rw [show N * (H * χ * N * H) * (N * χ) = N * H * (χ * (N * H * N * χ)) by simp only [mul_assoc], back,
      anti, mul_neg, cancel, mul_neg, back, Matrix.rank_neg]
  have all_unpaired : unpaired N ≤ (χ * E).rank := many.trans (by simpa only [cancel] using rank_mul_le_right χ (χ * E))
  rw [unpaired, Fintype.card_prod, Nat.sub_le_iff_le_add]
  have := Nat.mul_le_mul_right (Fintype.card J) all_pairs
  have := Nat.mul_le_mul_right M.rank all_unpaired
  have count : Fintype.card I * Fintype.card J =
      unpaired N * unpaired M + 2 * (N.rank * Fintype.card J + unpaired N * M.rank) := by
    rw [← unpaired_add square, ← unpaired_add square']
    ring
  omega

end ModThree
