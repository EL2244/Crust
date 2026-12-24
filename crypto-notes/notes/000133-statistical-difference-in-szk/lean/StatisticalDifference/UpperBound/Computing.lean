import StatisticalDifference.UpperBound.Rounding
import Shared.Complexity.PolyTime.Binary.Int

/-!
# Computing the combination

Every number in it is given by an explicit formula in rational arithmetic. The weights are of size `2 ^ O(K)` and are written in
unary, so we may as well spend time `2 ^ O(K)` on them, and expand Lagrange's products term by term.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Finset Polynomial

variable {ι : Type} {e : ι → Tree} {n k s K N₀ M : ι → ℕ}

theorem btime_kernelCoeff (hn : PTime e n) (hk : PTime e k) : BTime e fun a => kernelCoeff (n a) (k a) := by
  have square (p : ℚ[X]) (k : ℕ) : (p ^ 2).coeff k = ∑ i ∈ range (k + 1), p.coeff i * p.coeff (k - i) := by
    rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [kernelCoeff, show 4 = 2 * 2 from rfl, pow_mul, square, coeff_peakPolynomial]
  polytime

theorem btime_roundedVCoeff (hn : PTime e n) (hk : PTime e k) : BTime e fun a => roundedVCoeff (n a) (k a) := by
  unfold roundedVCoeff
  polytime [btime_kernelCoeff]

theorem lagrangeCoeff_eq (K : ℕ) (j : Fin (K + 1)) (k : ℕ) : lagrangeCoeff K j k =
    (∏ i ∈ univ.erase j, (squareNode K j - squareNode K i))⁻¹ *
      ∑ T ∈ (univ.erase j).powerset, if k = #T then ∏ i ∈ univ.erase j \ T, -squareNode K i else 0 := by
  rw [lagrangeCoeff, Lagrange.basis_eq_C_mul_nodal, coeff_C_mul, Lagrange.nodal_eq]
  simp only [sub_eq_add_neg (X : ℚ[X]), ← C_neg, prod_add, prod_const, ← map_prod C, mul_comm (X ^ _ : ℚ[X]), finsetSum_coeff,
    coeff_C_mul_X_pow]

theorem btime_lagrangeCoeff {j : ∀ a, Fin (K a + 1)} (hK : PTime e K) (budget : PTime e fun a => 2 ^ K a) (hj : PTime e j)
    (hk : PTime e k) : BTime e fun a => lagrangeCoeff (K a) (j a) (k a) := by
  have subsets : PTime e fun a => (univ.erase (j a)).powerset := .powerset (by polytime) (budget.pbound.of_le fun a => by simp)
  simp only [lagrangeCoeff_eq, squareNode]
  polytime

/-- The combination is computed in time polynomial in `M = 2 ^ K`. -/
theorem ptime_explicitCombination (many : ∀ a, 19 * (4 * n a + 1) < 2 ^ s a) (hN₀ : PTime e N₀) (hn : PTime e n) (hs : PTime e s)
    (budget : PTime e fun a => 2 ^ 2 ^ s a) : PTime e fun a => explicitCombination (N₀ a) (n a) (s a) := by
  have hK : PTime e fun a => 2 ^ s a := .powNat (.const 2) hs (budget.pbound.of_le fun _ => Nat.lt_two_pow_self.le)
  have binary : BTime (ext e fun a => Fin (2 ^ s a + 1)) fun p => (explicitCombination (N₀ p.1) (n p.1) (s p.1)).weight p.2 := by
    simp only [explicitCombination, levelWeight, termWeight]
    polytime [btime_roundedVCoeff, btime_lagrangeCoeff]
  have size : PTime e fun a => 2 ^ s a + 1 := hK.succ
  have weights : PTime e fun a (j : Fin (2 ^ s a + 1)) => (explicitCombination (N₀ a) (n a) (s a)).weight j :=
    .lam (.fin size) <| binary.ptimeInt <|
      ((budget.weaken.pbound.pow 12).add (.const 1)).of_le fun p => natAbs_weight_explicitCombination_le _ (many p.1) p.2
  have levels : PTime e fun a (j : Fin (2 ^ s a + 1)) => (explicitCombination (N₀ a) (n a) (s a)).level j := by
    simp only [explicitCombination]
    polytime
  exact PTree.node (by polytime : PTime e fun a => (-N₀ a : ℤ)) (PTree.node size (PTree.node weights levels))

/-- In particular, its size is polynomial in `M` and in the constant. -/
theorem pbound_explicitCombination (many : ∀ a, 19 * (4 * n a + 1) < 2 ^ s a) (hN₀ : PBound e N₀)
    (budget : PBound e fun a => 2 ^ 2 ^ s a) : PBound e fun a => codeLength (explicitCombination (N₀ a) (n a) (s a)) := by
  have hK : PBound e fun a => 2 ^ s a := budget.of_le fun _ => Nat.lt_two_pow_self.le
  have hs : PBound e s := hK.of_le fun _ => Nat.lt_two_pow_self.le
  have hn : PBound e n := hK.of_le fun a => by have := many a; omega
  have given : PTime (fun a => enc (N₀ a, n a, s a, 2 ^ 2 ^ s a)) fun a => (N₀ a, n a, s a, 2 ^ 2 ^ s a) := PTree.self
  have computed := ptime_explicitCombination many given.fst given.snd.fst given.snd.snd.fst given.snd.snd.snd
  exact computed.codeLength.pbound.pull_of_size id
    (hN₀.size_enc_nat.pair (hn.size_enc_nat.pair (hs.size_enc_nat.pair budget.size_enc_nat)))

theorem btime_offset {β : ι → ℚ} (hβ : BTime e β) (hM : PTime e M) : BTime e fun a => offset (β a) (M a) := by
  unfold offset approximateLog harmonic
  polytime

end StatisticalDifference
