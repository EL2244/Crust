import Shared.LinearAlgebra.Definitions.Growth
import Shared.LinearAlgebra.Tensors

/-! # The exponent of matrix multiplication

The rank of the product of one size bounds the exponent `ω`, by recursion. With Strassen's seven products and the size
of the input this gives `2 ≤ ω ≤ log₂ 7`. -/

namespace Shared

variable (F : Type*)

section Semiring

variable [CommSemiring F]

/-- The rank of the product of an `l × m` matrix and an `m × n` matrix. -/
noncomputable abbrev matMulRank (l m n : ℕ) : ℕ := tensorRank (matMulTensor F l m n)

/-- The tensor does describe the product of matrices. -/
theorem sum_matMulTensor {l m n : ℕ} (X : Matrix (Fin l) (Fin m) F) (Y : Matrix (Fin m) (Fin n) F) (i : Fin l) (k : Fin n) :
    ∑ x, ∑ y, matMulTensor F l m n x y (k, i) * (X x.1 x.2 * Y y.1 y.2) = (X * Y) i k := by
  simp [matMulTensor, Fintype.sum_prod_type, ite_and, Matrix.mul_apply]

theorem matMulRank_rotate (l m n : ℕ) : matMulRank F m n l = matMulRank F l m n := by
  refine Eq.trans (congrArg tensorRank ?_) (tensorRank_rotate _)
  funext y z x
  exact if_congr (by tauto) rfl rfl

theorem matMulRank_transpose (l m n : ℕ) : matMulRank F n m l = matMulRank F l m n := by
  suffices ∀ l n, matMulRank F n m l ≤ matMulRank F l m n from le_antisymm (this l n) (this n l)
  refine fun l n => (tensorRank_le_of_eq_comp Prod.swap Prod.swap Prod.swap fun x y z => ?_).trans_eq (tensorRank_swap _)
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩, fun h => ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩⟩ rfl rfl

theorem matMulRank_mono {l m n l' m' n' : ℕ} (hl : l ≤ l') (hm : m ≤ m') (hn : n ≤ n') :
    matMulRank F l m n ≤ matMulRank F l' m' n' :=
  tensorRank_le_of_eq_comp (Prod.map (Fin.castLE hl) (Fin.castLE hm)) (Prod.map (Fin.castLE hm) (Fin.castLE hn))
    (Prod.map (Fin.castLE hn) (Fin.castLE hl)) fun x y z => if_congr (by simp [Fin.ext_iff]) rfl rfl

/-- Multiplying block matrices. -/
theorem matMulRank_mul_le (l m n l' m' n' : ℕ) :
    matMulRank F (l * l') (m * m') (n * n') ≤ matMulRank F l m n * matMulRank F l' m' n' := by
  have split (a b : ℕ) : ∃ (f : Fin (a * b) → Fin a) (g : Fin (a * b) → Fin b), ∀ i j, i = j ↔ f i = f j ∧ g i = g j :=
    ⟨fun i => (finProdFinEquiv.symm i).1, fun i => (finProdFinEquiv.symm i).2,
      fun _ _ => finProdFinEquiv.symm.injective.eq_iff.symm.trans Prod.ext_iff⟩
  choose f g h using split
  refine (tensorRank_le_of_eq_comp (fun x => ((f _ _ x.1, f _ _ x.2), (g _ _ x.1, g _ _ x.2)))
    (fun x => ((f _ _ x.1, f _ _ x.2), (g _ _ x.1, g _ _ x.2))) (fun x => ((f _ _ x.1, f _ _ x.2), (g _ _ x.1, g _ _ x.2)))
    fun x y z => ?_).trans (tensorRank_kronecker_le (matMulTensor F l m n) (matMulTensor F l' m' n'))
  simp only [matMulTensor, ite_zero_mul_ite_zero, mul_one]
  exact if_congr (by rw [h _ _ x.2, h _ _ y.2, h _ _ z.2]; tauto) rfl rfl

/-- The schoolbook algorithm. -/
theorem matMulRank_le (l m n : ℕ) : matMulRank F l m n ≤ l * m * n := by
  have h (l : ℕ) : matMulRank F l 1 1 ≤ l := (tensorRank_le_card_mul_card _).trans_eq (by simp)
  have h₁ := matMulRank_mul_le F l 1 1 1 m 1
  have h₂ := matMulRank_mul_le F l m 1 1 1 n
  rw [Nat.mul_one, Nat.mul_one, Nat.one_mul] at h₁ h₂
  exact h₂.trans (Nat.mul_le_mul (h₁.trans (Nat.mul_le_mul (h l) ((matMulRank_rotate F 1 m 1).ge.trans (h m))))
    ((matMulRank_rotate F n 1 1).trans_le (h n)))

theorem matMulRank_pow_le (l m n k : ℕ) : matMulRank F (l ^ k) (m ^ k) (n ^ k) ≤ matMulRank F l m n ^ k := by
  induction k with
  | zero => exact matMulRank_le F 1 1 1
  | succ k ih => exact (matMulRank_mul_le F (l ^ k) (m ^ k) (n ^ k) l m n).trans (Nat.mul_le_mul_right _ ih)

end Semiring

/-- **Strassen's algorithm.** -/
theorem matMulRank_two_le [CommRing F] : matMulRank F 2 2 2 ≤ 7 := by
  -- Each product has three linear forms, and a form is given by its four coefficients.
  let form (rows : List (List ℤ)) (s : Fin 7) (x : Fin 2 × Fin 2) : ℤ := (rows.getD s []).getD (2 * x.1 + x.2) 0
  have : matMulRank ℤ 2 2 2 ≤ 7 := tensorRank_le_iff.2
    ⟨form [[1, 0, 0, 1], [0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 1], [1, 1, 0, 0], [-1, 0, 1, 0], [0, 1, 0, -1]],
      form [[1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, -1], [-1, 0, 1, 0], [0, 0, 0, 1], [1, 1, 0, 0], [0, 0, 1, 1]],
      form [[1, 0, 0, 1], [0, 1, 0, -1], [0, 0, 1, 1], [1, 1, 0, 0], [-1, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0]],
      by unfold form; decide +kernel⟩
  refine le_of_eq_of_le (congrArg tensorRank ?_) ((tensorRank_map_le (Int.castRingHom F) _).trans this)
  funext x y z
  unfold matMulTensor
  split
  exacts [(map_one _).symm, (map_zero _).symm]

variable [Field F]

/-- The rank is at least the number of entries of the first matrix. -/
theorem mul_le_matMulRank (l m : ℕ) {n : ℕ} (hn : 0 < n) : l * m ≤ matMulRank F l m n := by
  refine le_trans (le_of_eq_of_le (by simp) (Matrix.card_le_rank_of_triangular id
    (fun x => ((x.2, ⟨0, hn⟩), (⟨0, hn⟩, x.1))) (fun _ => 0) (by simp [matMulTensor]) fun x y h e => (e ?_).elim))
    (rank_flatten_le_tensorRank _)
  exact ite_eq_right fun e => h (Prod.ext e.2.2.symm e.1)

/-- The set of which `ω` is the infimum. -/
private def admissible : Set ℝ := {τ | ∃ C : ℝ, ∀ n : ℕ, 0 < n → (matMulRank F n n n : ℝ) ≤ C * (n : ℝ) ^ τ}

private theorem three_mem : 3 ∈ admissible F := ⟨1, fun n _ => by
  rw [one_mul, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, pow_three']
  exact_mod_cast matMulRank_le F n n n⟩

private theorem two_le_of_mem (τ : ℝ) (h : τ ∈ admissible F) : 2 ≤ τ := by
  obtain ⟨C, hC⟩ := h
  by_contra lt
  have gap : 0 < 2 - τ := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|C| ^ (2 - τ)⁻¹)
  have pos : (0 : ℝ) < n := (Real.rpow_nonneg (abs_nonneg C) _).trans_lt hn
  have large := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg C) _) hn gap
  rw [← Real.rpow_mul (abs_nonneg C), inv_mul_cancel₀ gap.ne', Real.rpow_one, Real.rpow_sub pos, Real.rpow_two] at large
  have := (lt_div_iff₀ (Real.rpow_pos_of_pos pos τ)).1 ((le_abs_self C).trans_lt large)
  have : (n : ℝ) * n ≤ matMulRank F n n n := by exact_mod_cast mul_le_matMulRank F n n (Nat.cast_pos.1 pos)
  linarith [hC n (Nat.cast_pos.1 pos), sq (n : ℝ)]

theorem two_le_matMulExponent : 2 ≤ matMulExponent F := by exact le_csInf ⟨3, three_mem F⟩ (two_le_of_mem F)

/-- For every `τ > ω`, the product of two `n × n` matrices has rank `O(n ^ τ)`. -/
theorem exists_matMulRank_le_of_lt {τ : ℝ} (h : matMulExponent F < τ) :
    ∃ C > 0, ∀ n : ℕ, (matMulRank F n n n : ℝ) ≤ C * (n : ℝ) ^ τ := by
  obtain ⟨σ, ⟨C, hC⟩, hσ⟩ := exists_lt_of_csInf_lt ⟨3, three_mem F⟩ h
  have pos : 0 < max C 1 := lt_max_of_lt_right one_pos
  refine ⟨max C 1, pos, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.le_zero.1 (matMulRank_le F 0 0 0), Nat.cast_zero]
    exact mul_nonneg pos.le (Real.rpow_nonneg le_rfl τ)
  · exact (hC n hn).trans (mul_le_mul (le_max_left C 1) (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hσ.le)
      (Real.rpow_nonneg n.cast_nonneg σ) pos.le)

/-- An algorithm for one size bounds the exponent. -/
theorem matMulExponent_le {q : ℕ} (hq : 1 < q) {τ : ℝ} (h : (matMulRank F q q q : ℝ) ≤ (q : ℝ) ^ τ) :
    matMulExponent F ≤ τ := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have one : 1 ≤ matMulRank F q q q := (Nat.mul_le_mul hq.le hq.le).trans (mul_le_matMulRank F q q (by omega))
  have hτ : 0 ≤ τ := (Real.rpow_le_rpow_left_iff hq').1 (by rw [Real.rpow_zero]; exact le_trans (by exact_mod_cast one) h)
  refine csInf_le (s := admissible F) ⟨2, two_le_of_mem F⟩ ⟨(q : ℝ) ^ τ, fun n hn => ?_⟩
  obtain ⟨k, lower, upper⟩ : ∃ k, n ≤ q ^ k ∧ q ^ k ≤ q * n := ⟨Nat.log q n + 1, (Nat.lt_pow_succ_log_self hq n).le,
    (pow_succ' q _).trans_le (Nat.mul_le_mul_left q (Nat.pow_log_le_self q hn.ne'))⟩
  calc (matMulRank F n n n : ℝ) ≤ (matMulRank F q q q : ℝ) ^ k := by
        exact_mod_cast (matMulRank_mono F lower lower lower).trans (matMulRank_pow_le F q q q k)
    _ ≤ ((q : ℝ) ^ τ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h k
    _ = ((q : ℝ) ^ k) ^ τ := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul q.cast_nonneg, ← Real.rpow_mul q.cast_nonneg, mul_comm]
    _ ≤ ((q : ℝ) * n) ^ τ := Real.rpow_le_rpow (pow_nonneg q.cast_nonneg k) (by exact_mod_cast upper) hτ
    _ = _ := Real.mul_rpow q.cast_nonneg n.cast_nonneg

theorem matMulExponent_le_logb_seven : matMulExponent F ≤ Real.logb 2 7 :=
  matMulExponent_le F (q := 2) (by norm_num) (by
    rw [Nat.cast_ofNat, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
    exact_mod_cast matMulRank_two_le F)

theorem matMulExponent_le_three : matMulExponent F ≤ 3 := by exact csInf_le ⟨2, two_le_of_mem F⟩ (three_mem F)

/-- No size beats the exponent. -/
theorem rpow_matMulExponent_le (n : ℕ) : (n : ℝ) ^ matMulExponent F ≤ matMulRank F n n n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith [two_le_matMulExponent F])]
    exact Nat.cast_nonneg _
  have one : (1 : ℝ) ≤ matMulRank F n n n := by exact_mod_cast (Nat.mul_le_mul hn hn).trans (mul_le_matMulRank F n n hn)
  obtain rfl | hn : n = 1 ∨ 1 < n := by omega
  · rwa [Nat.cast_one, Real.one_rpow]
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have e := Real.rpow_logb (one_pos.trans hn') hn'.ne' (one_pos.trans_le one)
  exact (Real.rpow_le_rpow_of_exponent_le hn'.le (matMulExponent_le F hn e.ge)).trans_eq e

/-- Nor does any rectangular size. -/
theorem rpow_matMulExponent_le_pow_three (l m n : ℕ) :
    ((l * m * n : ℕ) : ℝ) ^ matMulExponent F ≤ (matMulRank F l m n : ℝ) ^ 3 := by
  have h := (matMulRank_mul_le F (l * m) (m * n) (n * l) n l m).trans
    (Nat.mul_le_mul_right _ (matMulRank_mul_le F l m n m n l))
  rw [matMulRank_rotate F m n l, matMulRank_rotate F l m n, ← pow_three', show m * n * l = l * m * n by ring,
    show n * l * m = l * m * n by ring] at h
  exact (rpow_matMulExponent_le F _).trans (by exact_mod_cast h)

end Shared
