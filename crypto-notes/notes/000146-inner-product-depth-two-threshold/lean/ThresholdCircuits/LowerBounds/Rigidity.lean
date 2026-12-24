import ThresholdCircuits.Statements
import ThresholdCircuits.LowerBounds.Hadamard
import ThresholdCircuits.LowerBounds.Parameters

/-!
# Rigidity, for nearly half of the entries

A majority vote among `O(1 / α²)` random shifts of a matrix with advantage `α` is wrong on only a tiny fraction of the
entries.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {F : Type} [Field F] {n m : ℕ}

/-- The explicit theorem, for every length `n`. -/
theorem sqrt_le_of_lowRank (h : ExplicitRigidity) (two : (2 : F) ≠ 0) {L : Bits n → Bits n → F} {r : ℕ} (hr : 1 ≤ r)
    (hL : LowRank F L (2 ^ r)) (few : fraction (fun x y => L x y ≠ walshHadamard F n x y) ≤ sparsity / 4) :
    √(n : ℝ) ≤ 100 * r := by
  obtain ⟨n', e, even, le, same, restrict⟩ := exists_even_restriction n
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have le' : (n : ℝ) ≤ n' + 1 := by exact_mod_cast le
  refine Real.sqrt_le_iff.2 ⟨by positivity, le_of_not_gt fun big => ?_⟩
  have root : 90 * r ≤ √(n' : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
  refine (h F n' ((Nat.cast_le (α := ℝ)).1 (by push_cast; nlinarith)) even (.of fun x y => L (e x) (e y))
    (.inr ⟨two, ?_⟩)).not_ge ?_
  · have : (2 : ℝ) ^ (r + 1) ≤ 2 ^ (√(n' : ℝ) / 45) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
    refine (Nat.cast_le.2 (lowRank_iff_rank_le.1 (hL.comp e e))).trans ?_
    push_cast
    linarith [one_le_pow₀ (n := r) (one_le_two (α := ℝ)), pow_succ (2 : ℝ) r]
  · have := restrict fun x y => L x y ≠ walshHadamard F n x y
    refine le_trans (fraction_mono fun x y => ?_) (this.trans (by linarith : _ ≤ sparsity))
    simp [hadamard_apply, same]

/-- The multilinear extension of the majority of `m` signs. -/
def majority (v : Fin m → F) : F :=
  ∑ σ : Fin m → Bool, (if m < 2 * #{i | σ i} then -1 else 1) * ∏ i, ((if σ i then -2⁻¹ else 2⁻¹) * v i + 2⁻¹)

/-- It is right whenever most of its arguments are, whatever the others may be. -/
theorem majority_eq (two : (2 : F) ≠ 0) {v : Fin m → F} (b : Bool) (S : Finset (Fin m)) (most : m < 2 * #S)
    (h : ∀ i ∈ S, v i = if b then -1 else 1) : majority v = if b then -1 else 1 := by
  have total : ∑ σ : Fin m → Bool, ∏ i, ((if σ i then -2⁻¹ else 2⁻¹) * v i + 2⁻¹) = 1 := by
    rw [← Fintype.prod_sum fun i (s : Bool) => (if s then -2⁻¹ else 2⁻¹) * v i + 2⁻¹]
    refine prod_eq_one fun i _ => ?_
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    linear_combination mul_inv_cancel₀ two
  have scaled := congrArg ((if b then -1 else 1 : F) * ·) total
  refine Eq.trans ?_ (scaled.trans (mul_one _))
  rw [majority, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases agree : ∀ i ∈ S, σ i = b
  · cases b
    · have : #{i | σ i} ≤ #Sᶜ := card_le_card fun i hi => mem_compl.2 fun mem => by simp [agree i mem] at hi
      rw [card_compl, Fintype.card_fin] at this
      rw [ite_eq_right (by omega)]; rfl
    · have : #S ≤ #{i | σ i} := card_le_card fun i hi => by simp [agree i hi]
      rw [ite_eq_left (by omega)]; rfl
  · obtain ⟨i, hi, ne⟩ : ∃ i ∈ S, σ i ≠ b := by simpa using agree
    rw [prod_eq_zero (mem_univ i), mul_zero, mul_zero]
    rw [h i hi, Bool.eq_not_iff.2 ne]
    cases b <;> simp

theorem LowRank.majority {X Y : Type} {L : Fin m → X → Y → F} {R : ℕ} (h : ∀ i, LowRank F (L i) R) :
    LowRank F (fun x y => majority (L · x y)) (2 ^ m * (R + 1) ^ m) :=
  (LowRank.sum univ fun σ : Fin m → Bool => (LowRank.prod univ fun i =>
    ((h i).const_mul (if σ i then -2⁻¹ else 2⁻¹)).add (.const 2⁻¹)).const_mul _).mono (by simp)

/-- **Amplification.** A majority of `m` suitable shifts of `L` is wrong on at most a fraction `ε` of the entries. -/
theorem exists_majority_of_shifts (two : (2 : F) ≠ 0) {L : Bits n → Bits n → F} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hm : 1 ≤ m) (enough : 1 ≤ ε * (m * α ^ 2))
    (agree : 1 / 2 + α ≤ fraction fun x y => L x y = walshHadamard F n x y) :
    ∃ s : Fin m → Bits n × Bits n,
      fraction (fun x y => majority (fun i => shifted L (s i) x y) ≠ walshHadamard F n x y) ≤ ε := by
  classical
  let right (x y : Bits n) := L x y = walshHadamard F n x y
  obtain ⟨s, -, few⟩ :=
    exists_samples (unif (Bits n × Bits n)) (fun s x y => right (x + s.1) (y + s.2)) hα hε enough
  refine ⟨s, le_trans (fraction_mono fun x y wrong => le_of_not_gt fun close => wrong ?_) few⟩
  rw [pr_shift right] at close
  refine majority_eq two _ {i | right (x + (s i).1) (y + (s i).2)} ((Nat.cast_lt (α := ℝ)).1 ?_) fun i hi => ?_
  · have most := (le_sub_iff_add_le.2 agree).trans_lt (sub_lt_of_abs_sub_lt_left close)
    rw [lt_div_iff₀ (Nat.cast_pos.2 hm)] at most
    push_cast; linarith
  · exact (congrArg _ (mem_filter.1 hi).2).trans (shiftSign_mul_hadamard _ x y)

/-- **The Walsh–Hadamard matrix is rigid** against any advantage. -/
theorem rigidity (h : ExplicitRigidity) : Rigidity := by
  have hε := sparsity_pos
  refine ⟨sparsity / 3200, by positivity, fun F _ two n _ α hα L agree => ?_⟩
  have positive : 1 ≤ L.rank := Matrix.rank_pos_iff.2 fun zero => by
    obtain ⟨p, hp⟩ := Law.exists_of_pr_pos _ (lt_of_lt_of_le (by positivity) agree)
    rcases hadamard_eq (F := F) p.1 p.2 with h | h <;> simp [zero, h] at hp
  -- The rank has `r` bits, and the vote has `m` members.
  obtain ⟨r, hr, digits, log⟩ := exists_digits (x := 1 + L.rank) (by exact_mod_cast Nat.add_le_add_left positive 1)
  obtain ⟨m, hm, enough, size⟩ := exists_sample_size (ε := sparsity / 4) (by positivity)
    (by linarith [sparsity_le_one]) hα (by linarith [agree.trans (fraction_le_one _)])
  obtain ⟨s, few⟩ := exists_majority_of_shifts two hα (by positivity) hm enough agree
  have rank := LowRank.majority fun i => (lowRank_iff_rank_le.2 (le_refl L.rank)).shifted (s i)
  have bits : 2 ^ m * (L.rank + 1) ^ m ≤ 2 ^ (m * r + r * m) := by
    rw [pow_add, pow_mul 2 r]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ hr))
      (Nat.pow_le_pow_left (by rw [add_comm]; exact_mod_cast digits.le) _)
  have root := sqrt_le_of_lowRank h two (by nlinarith only [hm, hr]) (rank.mono bits) few
  rw [← Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
  calc _ ≤ sparsity / 3200 * α ^ 2 * (200 * m * r) := by gcongr; push_cast at root; linarith
    _ ≤ sparsity / 3200 * α ^ 2 * (200 * (2 / (sparsity / 4 * α ^ 2)) * (2 * Real.logb 2 (1 + L.rank))) := by gcongr
    _ = _ := by field_simp; ring

end ThresholdCircuits.LowerBounds
