import Shared.LinearAlgebra.MatrixMultiplication

/-!
# Two ways to bound the rank of a tensor

An approximate bilinear algorithm is enough, since its high powers can be made exact at little cost (Bini, 1980). So is
an algorithm for many products at once, since a recursion has many products to do (Schönhage, 1981).
-/

noncomputable section
namespace AverageThreeSum
open Shared Finset Polynomial

variable {F S ι κ μ ι' κ' μ' : Type} [CommSemiring F] {h l m n q r : ℕ} {T : ι → κ → μ → F}

/-- The Kronecker product of `N` copies of a tensor. -/
def kroneckerPower (N : ℕ) (T : ι → κ → μ → F) (x : Fin N → ι) (y : Fin N → κ) (z : Fin N → μ) : F :=
  ∏ t, T (x t) (y t) (z t)

variable (S) in
/-- The direct sum of one copy of a tensor for each element of `S`. -/
def sideBySide [DecidableEq S] (T : ι → κ → μ → F) (x : S × ι) (y : S × κ) (z : S × μ) : F :=
  if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0

variable [Finite ι] [Finite κ] [Finite μ] [Finite ι'] [Finite κ'] [Finite μ']

/-! ## Approximate algorithms -/

/-- With polynomials as coefficients, `r` multiplications give `X ^ h` times `T`, up to terms of higher order. So the
*border rank* of `T` is at most `r`. -/
def Approximable (h r : ℕ) (T : ι → κ → μ → F) : Prop :=
  ∃ P : ι → κ → μ → F[X], tensorRank P ≤ r ∧ ∀ x y z, ∃ Q, P x y z = X ^ h * Q ∧ Q.coeff 0 = T x y z

theorem Approximable.power (approximable : Approximable h r T) (N : ℕ) :
    Approximable (h * N) (r ^ N) (kroneckerPower N T) := by
  obtain ⟨P, rank, leading⟩ := approximable
  choose Q factor leading using leading
  obtain ⟨a, b, c, sum⟩ := tensorRank_le_iff.1 rank
  refine ⟨kroneckerPower N P, ?_, fun x y z => ⟨kroneckerPower N Q x y z, ?_, ?_⟩⟩
  · refine (tensorRank_le_card (σ := Fin N → Fin r) (fun s x => ∏ t, a (s t) (x t)) (fun s y => ∏ t, b (s t) (y t))
      (fun s z => ∏ t, c (s t) (z t)) fun x y z => ?_).trans_eq (by simp)
    simp only [kroneckerPower, sum, Fintype.prod_sum, prod_mul_distrib]
  · simp [kroneckerPower, factor, prod_mul_distrib, pow_mul]
  · simp [kroneckerPower, coeff_zero_prod, leading]

/-- To be exact, compute only the coefficient of `X ^ h`. -/
theorem Approximable.rank_le (approximable : Approximable h r T) : tensorRank T ≤ (h + 1) ^ 2 * r := by
  obtain ⟨P, rank, leading⟩ := approximable
  obtain ⟨a, b, c, sum⟩ := tensorRank_le_iff.1 rank
  refine (tensorRank_le_card (σ := Fin r × Σ i : Fin (h + 1), Fin (i + 1)) (fun s x => (a s.1 x).coeff s.2.2)
    (fun s y => (b s.1 y).coeff (s.2.1 - s.2.2)) (fun s z => (c s.1 z).coeff (h - s.2.1)) fun x y z => ?_).trans ?_
  · obtain ⟨Q, factor, leading⟩ := leading x y z
    rw [← leading, ← coeff_X_pow_mul Q h 0, zero_add, ← factor, sum, finsetSum_coeff]
    simp only [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, sum_mul, Fintype.sum_prod_type,
      Fintype.sum_sigma]
  · calc _ = (∑ i : Fin (h + 1), (i.val + 1)) * r := by simp [mul_comm]
      _ ≤ (∑ _ : Fin (h + 1), (h + 1)) * r := by gcongr; omega
      _ = _ := by simp [sq]

/-! ## Many products at once -/

variable [Fintype S] [DecidableEq S]

/-- Each multiplication of an algorithm for `U` becomes an instance of `T`. These are done in `q` batches. -/
theorem tensorRank_kronecker_le_batches {U : ι' → κ' → μ' → F} (rank : tensorRank U ≤ q * Fintype.card S)
    (T : ι → κ → μ → F) :
    tensorRank (fun (x : ι' × ι) (y : κ' × κ) (z : μ' × μ) => U x.1 y.1 z.1 * T x.2 y.2 z.2) ≤
      q * tensorRank (sideBySide S T) := by
  obtain ⟨a, b, c, outer⟩ := tensorRank_le_iff.1 rank
  obtain ⟨a', b', c', batch⟩ := exists_eq_sum_tensorRank (sideBySide S T)
  have e : Fin q × S ≃ Fin (q * Fintype.card S) := Fintype.equivFinOfCardEq (by simp)
  refine (tensorRank_le_card (σ := Fin q × Fin _) (fun p x => ∑ s, a (e (p.1, s)) x.1 * a' p.2 (s, x.2))
    (fun p y => ∑ s, b (e (p.1, s)) y.1 * b' p.2 (s, y.2)) (fun p z => ∑ s, c (e (p.1, s)) z.1 * c' p.2 (s, z.2))
    fun x y z => ?_).trans_eq (by simp)
  rw [outer, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun g _ => ?_
  calc _ = ∑ s : (S × S) × S, a (e (g, s.1.1)) x.1 * b (e (g, s.1.2)) y.1 * c (e (g, s.2)) z.1 *
        sideBySide S T (s.1.1, x.2) (s.1.2, y.2) (s.2, z.2) := by
        simp [sideBySide, Fintype.sum_prod_type, ite_and, sum_mul]
    _ = _ := by
        conv_rhs => simp only [sum_mul_sum, ← Fintype.sum_prod_type']; rw [Fintype.sum_prod_type, sum_comm]
        simp only [batch, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- If a batch of matrix products takes `q` multiplications for each, then `j` levels of recursion take `O(q ^ j)`. -/
theorem matMulRank_pow_le_of_batch [Nonempty S]
    (batch : tensorRank (sideBySide S (matMulTensor F l m n)) ≤ q * Fintype.card S) (j : ℕ) :
    matMulRank F (l ^ j) (m ^ j) (n ^ j) ≤ q ^ j * Fintype.card S := by
  induction j with
  | zero => exact (matMulRank_le F 1 1 1).trans (Nat.mul_le_mul_left 1 Fintype.card_pos)
  | succ j ih =>
    let blocks {a b a' b' : ℕ} (x : Fin (a * a') × Fin (b * b')) := ((x.1.divNat, x.2.divNat), x.1.modNat, x.2.modNat)
    have same {a b : ℕ} (i i' : Fin (a * b)) : i = i' ↔ i.divNat = i'.divNat ∧ i.modNat = i'.modNat :=
      finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff
    calc matMulRank F (l ^ j * l) (m ^ j * m) (n ^ j * n)
      _ ≤ q ^ j * tensorRank (sideBySide S (matMulTensor F l m n)) := by
        refine (tensorRank_le_of_eq_comp blocks blocks blocks fun x y z => ?_).trans
          (tensorRank_kronecker_le_batches ih _)
        simp only [matMulTensor, blocks, ite_zero_mul_ite_zero, mul_one]
        exact if_congr (by rw [same x.2, same y.2, same z.2]; tauto) rfl rfl
      _ ≤ _ := by rw [pow_succ, mul_assoc]; gcongr

end AverageThreeSum
