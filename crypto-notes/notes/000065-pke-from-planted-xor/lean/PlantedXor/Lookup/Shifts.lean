import Shared.Algebra.Codes.Volume
import Shared.Complexity.Math.F2
import Shared.LinearAlgebra.RankBlocks
import Shared.Probability.Concentration.Hoeffding

/-!
# A shift has low degree, up to low rank (Section 3)

Taylor's formula writes the shift by `π` as a polynomial in the bits of `π`, whose coefficients are derivatives. A term
with more than `k` derivatives lowers the degree of a monomial by more than `k`. Nearly all monomials in `p` variables have
a degree close to `p / 2`, so such a jump starts at a rare monomial or ends at one. Hence all these terms together have low
rank. The argument is that of Croot, Lev and Pach.
-/

noncomputable section
namespace PlantedXor.Lookup
open Complexity Finset

/-- The permutation matrix `X^π`, which takes the function `g(x)` to `g(x + π)`. -/
def shift {G : Type} [AddCommGroup G] [DecidableEq G] (π : G) : Matrix G G F2 := (Equiv.addRight π).permMatrix F2

theorem shift_apply {G : Type} [AddCommGroup G] [DecidableEq G] (π x y : G) : shift π x y = if x + π = y then 1 else 0 := by
  simp [shift]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Taylor's formula -/

/-- The tensor product of `2 × 2` matrices, one for each bit. -/
def bitwise (M : ι → F2 → F2 → F2) : Matrix (ι → F2) (ι → F2) F2 := Matrix.of fun x y => ∏ i, M i (x i) (y i)

theorem bitwise_mul (M N : ι → F2 → F2 → F2) :
    bitwise M * bitwise N = bitwise fun i x y => M i x 0 * N i 0 y + M i x 1 * N i 1 y := by
  ext x y
  simp only [bitwise, Matrix.mul_apply, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun i c => M i (x i) c * N i c (y i)).symm.trans (prod_congr rfl fun i _ => F2.sum_univ _)

/-- The derivative `∂_J` with respect to all the bits in `J`. On the other bits it acts by `x + y + 1`, the identity. -/
def derivative (J : Finset ι) : Matrix (ι → F2) (ι → F2) F2 := bitwise fun i x y => if i ∈ J then 1 else x + y + 1

/-- **Taylor's formula.** -/
theorem shift_eq_sum (π : ι → F2) : shift π = ∑ J : Finset ι, (∏ i ∈ J, π i) • derivative J := by
  ext x y
  have entry (J : Finset ι) : derivative J x y = ∏ i ∈ Jᶜ, (x i + y i + 1) := by
    simp [derivative, bitwise, ← Fintype.prod_ite_mem Jᶜ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, entry]
  calc shift π x y = ∏ i, ((x + π) i + y i + 1) := by rw [shift_apply, F2.prod_add_add_one]
    _ = ∏ i, (π i + (x i + y i + 1)) := prod_congr rfl fun i _ => by rw [Pi.add_apply]; ring
    _ = _ := Fintype.prod_add π fun i => x i + y i + 1

/-- The sets of at most `k` bits, that is, the monomials of degree at most `k`. -/
def monomials (ι : Type) [Fintype ι] (k : ℕ) : Finset (Finset ι) := {J | #J ≤ k}

omit [DecidableEq ι] in
theorem card_monomials (k : ℕ) : #(monomials ι k) = ∑ i ∈ range (k + 1), (Fintype.card ι).choose i := by
  simpa [monomials] using (sum_card_fiberwise_eq_card_filter (univ : Finset (Finset ι)) (range (k + 1)) card).symm

/-- Taylor's formula, stopped after `k` derivatives. -/
def taylor (k : ℕ) (π : ι → F2) : Matrix (ι → F2) (ι → F2) F2 := ∑ J ∈ monomials ι k, (∏ i ∈ J, π i) • derivative J

/-! ## In the basis of monomials -/

/-- Column `m` holds the values of the monomial with the exponents `m`. -/
def monomialBasis : Matrix (ι → F2) (ι → F2) F2 := bitwise fun _ x m => if m = 1 then x else 1

/-- The matrix that removes the variables in `J` from a monomial that has them all, and sends other monomials to zero. -/
def removeVariables (J : Finset ι) : Matrix (ι → F2) (ι → F2) F2 :=
  bitwise fun i m' m => if i ∈ J then (m' + 1) * m else m' + m + 1

theorem derivative_eq (J : Finset ι) : derivative J = monomialBasis * removeVariables J * monomialBasis := by
  rw [derivative, monomialBasis, removeVariables, bitwise_mul, bitwise_mul]
  refine congrArg bitwise (funext fun i => ?_)
  by_cases h : i ∈ J <;> simp only [h, ite_true, ite_false] <;> decide

/-- The number of bits of `m` that are equal to `c`. -/
def countBits (c : F2) (m : ι → F2) : ℕ := #{i | m i = c}

/-- A derivative lowers the degree by `|J|`. -/
theorem degree_jump {J : Finset ι} {m' m : ι → F2} (h : removeVariables J m' m ≠ 0) :
    countBits 0 m' + countBits 1 m = Fintype.card ι + J.card := by
  have bit (i : ι) : ((if m' i = 0 then 1 else 0) + if m i = 1 then 1 else 0 : ℕ) = 1 + if i ∈ J then 1 else 0 := by
    have factor : (if i ∈ J then (m' i + 1) * m i else m' i + m i + 1) ≠ 0 := prod_ne_zero_iff.1 h i (mem_univ i)
    revert factor
    generalize m' i = x, m i = y
    by_cases mem : i ∈ J <;> simp only [mem, ite_true, ite_false] <;> revert x y <;> decide
  rw [countBits, countBits, card_filter, card_filter, ← sum_add_distrib, sum_congr rfl fun i _ => bit i, sum_add_distrib]
  simp

/-- The monomials in which the exponent `c` occurs at least `(p + k) / 2` times. -/
def rare (ι : Type) [Fintype ι] [DecidableEq ι] (c : F2) (k : ℕ) : Finset (ι → F2) :=
  {m | Fintype.card ι + k ≤ 2 * countBits c m}

/-- They can be counted with binomial coefficients. -/
theorem card_rare_le_sum (c : F2) {k r : ℕ} (le : Fintype.card ι ≤ k + 2 * r + 1) :
    #(rare ι c k) ≤ ∑ i ∈ range (r + 1), (Fintype.card ι).choose i := by
  have ball := Code.card_ball (fun _ : ι => c) r
  rw [ZMod.card, Code.ballVolume_two] at ball
  refine (card_le_card fun m mem => mem_filter.2 ⟨mem_univ m, ?_⟩).trans ball.le
  have all : countBits c m + hammingDist m (fun _ => c) = Fintype.card ι := card_filter_add_card_filter_not _
  have many := (mem_filter.1 mem).2
  omega

/-- They are rare by Hoeffding's inequality. -/
theorem card_rare_le (c : F2) (k : ℕ) :
    (#(rare ι c k) : ℝ) ≤ Real.exp (-(k : ℝ) ^ 2 / (2 * Fintype.card ι)) * 2 ^ Fintype.card ι := by
  have hoeffding := Law.hoeffding_count_upper (fun _ : ι => unif F2) univ (fun _ x => x = c) (p := 1 / 2)
    (ε := k / (2 * Fintype.card ι)) (fun _ _ => by rw [pr_unif_eq, ZMod.card]; norm_num) (by positivity)
  have threshold (p : ℝ) : p * (1 / 2 + k / (2 * p)) ≤ (p + k) / 2 := by
    obtain rfl | ne := eq_or_ne p 0
    · rw [zero_mul, zero_add]
      positivity
    · exact le_of_eq (by field_simp)
  have exponent (p : ℝ) : -(2 * p * (k / (2 * p)) ^ 2) = -(k : ℝ) ^ 2 / (2 * p) := by
    obtain rfl | ne := eq_or_ne p 0
    · simp
    · field_simp
  have size : (Fintype.card (ι → F2) : ℝ) = 2 ^ Fintype.card ι := by simp
  rw [card_univ, exponent, ← unif_pi fun _ : ι => F2] at hoeffding
  rw [← div_le_iff₀ (by positivity), ← size, rare, ← pr_unif]
  refine le_trans (Law.pr_mono _ fun m many => (threshold _).trans ?_) hoeffding
  have many : (Fintype.card ι + k : ℝ) ≤ 2 * countBits c m := by exact_mod_cast many
  show _ ≤ (countBits c m : ℝ)
  linarith

/-- In the basis of monomials, the terms with more than `k` derivatives lie in the rows and columns of rare monomials. -/
theorem rank_le_card_rare (k : ℕ) (π : ι → F2) :
    (shift π - taylor k π).rank ≤ #(rare ι 0 (k + 1)) + #(rare ι 1 (k + 1)) := by
  let dropped : Matrix (ι → F2) (ι → F2) F2 := ∑ J : Finset ι with ¬#J ≤ k, (∏ i ∈ J, π i) • removeVariables J
  have in_basis : shift π - taylor k π = monomialBasis * dropped * monomialBasis := by
    rw [shift_eq_sum, ← sum_filter_add_sum_filter_not univ (#· ≤ k), taylor, monomials, add_sub_cancel_left]
    simp only [dropped, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, derivative_eq]
  rw [in_basis]
  refine (Matrix.rank_mul_mul_le _ _ _).trans (Matrix.rank_le_card_add_card _ _ fun m' h' m h => ?_)
  simp only [rare, mem_filter, mem_univ, true_and] at h h'
  simp only [dropped, Matrix.sum_apply, Matrix.smul_apply]
  refine sum_eq_zero fun J long => ?_
  have long := (mem_filter.1 long).2
  have zero : removeVariables J m' m = 0 := by_contra fun ne => by have := degree_jump ne; omega
  rw [zero, smul_zero]

/-- **The terms with more than `k` derivatives have relative rank at most `2 exp (-k² / 2p)`.** -/
theorem rank_shift_sub_taylor (k : ℕ) (π : ι → F2) :
    ((shift π - taylor k π).rank : ℝ) ≤ 2 * Real.exp (-(k : ℝ) ^ 2 / (2 * Fintype.card ι)) * 2 ^ Fintype.card ι := by
  have rarer (c : F2) : #(rare ι c (k + 1)) ≤ #(rare ι c k) := card_le_card (monotone_filter_right _ fun _ _ _ => by omega)
  have le : ((shift π - taylor k π).rank : ℝ) ≤ #(rare ι 0 k) + #(rare ι 1 k) := by
    exact_mod_cast (rank_le_card_rare k π).trans (Nat.add_le_add (rarer 0) (rarer 1))
  linarith [card_rare_le (ι := ι) 0 k, card_rare_le (ι := ι) 1 k]

end PlantedXor.Lookup
