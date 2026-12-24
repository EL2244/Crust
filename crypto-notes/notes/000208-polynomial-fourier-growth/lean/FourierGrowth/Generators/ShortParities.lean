import FourierGrowth.Generators.Walk
import Shared.Algebra.Polynomial.Lagrange
import Shared.LinearAlgebra.Vandermonde
/-!
# A string that fools the parities of few bits

Naor and Naor showed that O(k + log log n) random bits are enough to fool all parities of at most `k` out of `n` bits,
with error 2^(-k). Here the seed consists of four elements `x, y, z, w` of a field of characteristic 2.

* `x` shortens the positions: the binary digits of a position are the coefficients of a polynomial, which is evaluated
  at `x`. Any `k` positions probably get different fingerprints.
* `y` turns the fingerprints into hashes whose sum over these positions is probably not zero.
* The bit at a position is one coordinate of `hash * z + w`. So the parity is uniform if that sum is not zero, and `w`
  makes each single bit exactly uniform.
-/
noncomputable section
namespace FourierGrowth.Generators
open Finset Polynomial

variable {K : Type} [Field K] {n L k : ℕ}

/-- The polynomial whose coefficients are the `L` binary digits of `i`, evaluated at `x`. -/
def fingerprint (L : ℕ) (x : K) (i : ℕ) : K := ∑ j : Fin L, (if i.testBit j then 1 else 0) * x ^ j.1

/-- The polynomial whose coefficients are `k` powers of the fingerprint, evaluated at `y`. -/
def positionHash (L k : ℕ) (x y : K) (i : ℕ) : K := ∑ j : Fin k, fingerprint L x i ^ j.1 * y ^ j.1

/-- The bit at the position `i`. The seed is `x, y, z, w`, and `read` reads one bit of a field element. -/
def guideBit (read : K → Bool) (L k : ℕ) (seed : Fin 4 → K) (i : ℕ) : Bool :=
  read (positionHash L k (seed 0) (seed 1) i * seed 2 + seed 3)

variable [Fintype K]

/-- A random point is rarely a root. -/
theorem pr_root_le {c : Fin L → K} (hc : c ≠ 0) :
    ((unif K).pr fun x => ∑ j, c j * x ^ j.1 = 0) ≤ L / Fintype.card K := by
  classical
  let P := (degreeLTEquiv K L).symm c
  have hP : P.1 ≠ 0 := fun h => hc ((degreeLTEquiv K L).symm.map_eq_zero_iff.1 (Subtype.ext h))
  have roots := (card_filter_eval_eq_zero_le hP univ).trans (natDegree_lt_of_mem_degreeLT P.2 hP).le
  simp only [P, eval_degreeLTEquiv_symm] at roots
  rw [pr_unif]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 roots) (Nat.cast_nonneg _)

/-- Two positions rarely have the same fingerprint. -/
theorem pr_fingerprint_eq_le {i i' : ℕ} (hi : i < 2 ^ L) (hi' : i' < 2 ^ L) (ne : i ≠ i') :
    ((unif K).pr fun x => fingerprint L x i = fingerprint L x i') ≤ L / Fintype.card K := by
  refine le_trans (Law.pr_mono _ fun x h => ?_)
    (pr_root_le (c := fun j => (if i.testBit j then 1 else 0) - if i'.testBit j then 1 else 0) fun h => ne ?_)
  · simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 h
  · refine Nat.eq_of_testBit_eq fun j => ?_
    rcases lt_or_ge j L with low | high
    · have := congrFun h ⟨j, low⟩
      revert this
      cases i.testBit j <;> cases i'.testBit j <;> simp
    · have := Nat.pow_le_pow_right two_pos high
      rw [Nat.testBit_lt_two_pow (hi.trans_le this), Nat.testBit_lt_two_pow (hi'.trans_le this)]

/-- The hashes of at most `k` positions rarely sum to zero. If the fingerprints differ, then by Vandermonde one of their
first `k` power sums is not zero, and these are the coefficients of the sum as a polynomial in `y`. -/
theorem pr_sum_positionHash_le (hn : n ≤ 2 ^ L) {S : Finset (Fin n)} (nonempty : S.Nonempty) (short : S.card ≤ k) :
    ((unif K).ex fun x => (unif K).pr fun y => ∑ i ∈ S, positionHash L k x y i = 0) ≤
      (k * k * L + k : ℕ) / Fintype.card K := by
  classical
  let Collision (x : K) := ∃ q ∈ (S ×ˢ S).filter fun q => q.1 ≠ q.2, fingerprint L x q.1 = fingerprint L x q.2
  have collision : (unif K).pr Collision ≤ (k * k : ℕ) * (L / Fintype.card K) := by
    refine (Law.pr_exists_mem_le_card_mul _ _ fun q hq => pr_fingerprint_eq_le (q.1.2.trans_le hn) (q.2.2.trans_le hn)
      (Fin.val_ne_of_ne (mem_filter.1 hq).2)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    exact (card_filter_le _ _).trans ((card_product S S).trans_le (Nat.mul_le_mul short short))
  have root (x : K) : ((unif K).pr fun y => ∑ i ∈ S, positionHash L k x y i = 0) ≤
      (if Collision x then 1 else 0) + k / Fintype.card K := by
    split_ifs with h
    · exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have distinct : Set.InjOn (fun i : Fin n => fingerprint L x i) S := fun i hi i' hi' eq =>
      by_contra fun ne => h ⟨(i, i'), mem_filter.2 ⟨mem_product.2 ⟨hi, hi'⟩, ne⟩, eq⟩
    simp only [zero_add, positionHash, sum_comm (s := S), ← sum_mul]
    obtain ⟨i, hi⟩ := nonempty
    refine pr_root_le fun zero => one_ne_zero
      (Matrix.eq_zero_of_forall_sum_mul_pow_eq_zero (c := fun _ => (1 : K)) distinct (fun j hj => ?_) hi)
    simpa using congrFun zero ⟨j, hj.trans_le short⟩
  calc _ ≤ _ := Law.ex_mono _ root
    _ ≤ (k * k : ℕ) * (L / Fintype.card K : ℝ) + k / Fintype.card K := by
        rwa [Law.ex_add, Law.ex_const, ← Law.pr_eq, add_le_add_iff_right]
    _ = _ := by push_cast; ring

variable {φ : K →+ ZMod 2}

/-- A coordinate of `c * z + a` is uniform if `z` is, unless `c = 0`. -/
theorem ex_coordinate (hφ : Function.Surjective φ) {c : K} (hc : c ≠ 0) (a : K) (ψ : ZMod 2 → ℝ) :
    ((unif K).ex fun z => ψ (φ (c * z + a))) = (ψ 0 + ψ 1) / 2 := by
  have affine : Function.Bijective fun z => c * z + a :=
    Finite.injective_iff_bijective.1 fun _ _ h => mul_left_cancel₀ hc (add_right_cancel h)
  rw [ex_unif_comp (law_bijective affine) fun u => ψ (φ u), ex_unif_comp (law_of_surjective φ hφ), ex_unif_F2]

theorem ex_four (g : (Fin 4 → K) → ℝ) : (unif (Fin 4 → K)).ex g =
    (unif K).ex fun x => (unif K).ex fun y => (unif K).ex fun z => (unif K).ex fun w => g ![x, y, z, w] := by
  let e : K × K × K × K ≃ (Fin 4 → K) := ⟨fun s => ![s.1, s.2.1, s.2.2.1, s.2.2.2], fun s => (s 0, s 1, s 2, s 3),
    fun _ => rfl, fun s => funext fun j => by fin_cases j <;> rfl⟩
  simp only [← ex_unif_equiv e g, ex_unif_pair]
  rfl

/-- **The string fools short parities**, if the field has about k² 2^k log n elements. -/
theorem foolsShortParities_guideBit (hφ : Function.Surjective φ) (hn : n ≤ 2 ^ L)
    (large : (k * k * L + k) * 2 ^ k ≤ Fintype.card K) :
    FoolsShortParities k (law fun seed (i : Fin n) => guideBit (φ · = 1) L k seed i) where
  uniform_bit i ψ := by
    have mask (a : K) : ((unif K).ex fun w => ψ (φ (a + w) = 1)) = (ψ false + ψ true) / 2 := by
      simp only [add_comm a]
      simpa only [one_mul, zero_ne_one, decide_false, decide_true] using
        ex_coordinate hφ one_ne_zero a fun u => ψ (u = 1)
    rw [ex_law, ex_four]
    show ((unif K).ex fun x => (unif K).ex fun y => (unif K).ex fun z => (unif K).ex fun w =>
      ψ (φ (positionHash L k x y i * z + w) = 1)) = _
    simp only [mask, Law.ex_const]
  bias_le S nonempty short := by
    classical
    have sign (u : ZMod 2) : bitSign (decide (u = 1)) = bitSign u := rfl
    have parity (x y z w : K) : Cube.chi S (fun i : Fin n => guideBit (φ · = 1) L k ![x, y, z, w] i) =
        bitSign (φ ((∑ i ∈ S, positionHash L k x y i) * z + ∑ _i ∈ S, w)) := by
      rw [sum_mul, ← sum_add_distrib, map_sum, bitSign_sum]
      exact prod_congr rfl fun i _ => sign _
    rw [ex_law, ex_four]
    simp only [parity]
    calc _ ≤ (unif K).ex fun x => (unif K).pr fun y => ∑ i ∈ S, positionHash L k x y i = 0 := by
          refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun x => ?_)
          rw [Law.pr_eq]
          refine (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun y => ?_)
          split_ifs with h
          · exact Law.abs_ex_le_const _ fun z => Law.abs_ex_le_const _ fun w => (abs_bitSign _).le
          · rw [Law.ex_comm]
            simp only [ex_coordinate hφ h]
            simp
      _ ≤ _ := pr_sum_positionHash_le hn nonempty short
      _ ≤ _ := by
          rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by positivity), one_mul]
          exact_mod_cast large

end FourierGrowth.Generators
