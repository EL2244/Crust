import ThresholdCircuits.LowerBounds.Comparison
import ThresholdCircuits.LowerBounds.IntegerWeights

/-!
# A circuit gives a random matrix of low rank with mostly the right signs

Give the output gate integer weights, and replace each of its inputs by a hashed comparison.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

/-- Every threshold gate has integer weights of polynomially many bits. -/
theorem exists_integer_gate {ι : Type} [Fintype ι] (g : ThresholdGate ι) :
    ∃ v : Option ι → ℤ, (∀ i, |v i| ≤ 2 ^ (Fintype.card ι + 3) ^ 3) ∧
      ∀ z, g.eval z ↔ 0 ≤ v none + ∑ i, v (some i) * if z i then 1 else 0 := by
  obtain ⟨v, small, same⟩ := exists_integer_weights fun i : Option ι => i.elim (-g.threshold) g.weight
  refine ⟨v, by simpa using small, fun z => ?_⟩
  have := same {i | i.elim true z}
  rw [sum_filter, sum_filter, Fintype.sum_option, Fintype.sum_option] at this
  simp only [mul_ite, mul_one, mul_zero, ThresholdGate.eval, decide_eq_true_eq]
  rw [← sub_nonneg, ← neg_add_eq_sub]
  exact this

/-- A generous bound on the weighted sum at the output gate, made odd. -/
theorem abs_output_le {ι : Type} [Fintype ι] {S : ℕ} (two : 2 ≤ S) (card : Fintype.card ι ≤ S) {v : Option ι → ℤ}
    {t : ι → ℤ} (small : ∀ i, |v i| ≤ 2 ^ (Fintype.card ι + 3) ^ 3) (ht : ∀ i, |t i| ≤ S) :
    |-1 - 2 * (v none + ∑ i, v (some i) * t i)| ≤ 2 ^ S ^ 10 := by
  have cube : S + 3 ≤ S ^ 3 := by nlinarith only [two, Nat.mul_le_mul two two]
  have small (i) : |v i| ≤ 2 ^ S ^ 9 :=
    (small i).trans (pow_le_pow_right₀ one_le_two ((Nat.pow_le_pow_left (by omega) 3).trans (pow_mul S 3 3).ge))
  have term (i) : |v (some i) * t i| ≤ 2 ^ S ^ 9 * S :=
    (abs_mul _ _).trans_le (mul_le_mul (small _) (ht i) (abs_nonneg _) (by positivity))
  have sum : |∑ i, v (some i) * t i| ≤ S * (2 ^ S ^ 9 * S) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => term i).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 card) (by positivity)
  have room : 2 ^ S ^ 9 * (2 * S ^ 2 + 3) ≤ 2 ^ S ^ 10 := by
    have : 2 * S ^ 2 + 3 ≤ S ^ 9 := by
      linarith only [Nat.mul_le_mul_left (S ^ 2) (Nat.pow_le_pow_left two 7), Nat.pow_le_pow_left two 2]
    refine (Nat.mul_le_mul_left _ (this.trans Nat.lt_two_pow_self.le)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by linarith only [Nat.mul_le_mul_left (S ^ 9) two])
  have room : (2 : ℤ) ^ S ^ 9 * (2 * S ^ 2 + 3) ≤ 2 ^ S ^ 10 := by exact_mod_cast room
  have bound := abs_le.1 ((abs_add_le _ _).trans (add_le_add (small none) sum))
  have one : (1 : ℤ) ≤ 2 ^ S ^ 9 := one_le_pow₀ one_le_two
  exact abs_le.2 ⟨by linarith [bound.2], by linarith [bound.1]⟩

/-- **A circuit gives a random matrix of low rank that rarely has the wrong sign.** Here `S` bounds both `n + 1` and the
number of inputs of the output gate, and the hash functions take `q` values. -/
theorem exists_random_matrix {n S : ℕ} (C : DepthTwoCircuit (Fin n ⊕ Fin n)) (two : 2 ≤ S) (hn : n + 1 ≤ S)
    (inputs : n + n + C.width ≤ S) (q : ℕ) [NeZero q] : ∃ μ : Law (Bits n → Bits n → ℝ),
      (∀ P ∈ μ.support, LowRank ℝ P (S ^ 2 * q + 2) ∧ ∀ x y, 1 ≤ |P x y| ∧ |P x y| ≤ 2 ^ S ^ 10) ∧
      ∀ x y, (μ.pr fun P => ¬0 < P x y * if C.eval (Sum.elim x y) then -1 else 1) ≤ S ^ 2 / q := by
  have card : Fintype.card ((Fin n ⊕ Fin n) ⊕ Fin C.width) ≤ S := by simpa using inputs
  let input (x y : Bits n) := Sum.elim (Sum.elim x y) fun j => (C.bottom j).eval (Sum.elim x y)
  have comparison : ∀ i, IsComparison (input · · i) := Sum.rec isComparison_input fun _ => isComparison_gate _
  choose T hT rarely using fun i => (comparison i).exists_hashed q
  obtain ⟨v, small, fires⟩ := exists_integer_gate C.output
  let total (hash) (x y : Bits n) : ℤ := v none + ∑ i, v (some i) * T i hash x y
  refine ⟨law fun hash x y => ((-1 - 2 * total hash x y : ℤ) : ℝ), fun P mem => ?_, fun x y => ?_⟩
  · obtain ⟨hash, rfl⟩ := mem_support_law.1 mem
    have rank : LowRank ℤ (total hash) _ :=
      (LowRank.const (v none)).add (LowRank.sum univ fun i => (hT i hash).1.const_mul (v (some i)))
    refine ⟨(((LowRank.const (-1 : ℤ)).sub (rank.const_mul 2)).map (Int.castRingHom ℝ)).mono ?_, fun x y => ?_⟩
    · rw [card_univ]
      linarith [Nat.mul_le_mul card (Nat.mul_le_mul_right q hn)]
    suffices 1 ≤ |-1 - 2 * total hash x y| ∧ |-1 - 2 * total hash x y| ≤ 2 ^ S ^ 10 by dsimp only; exact_mod_cast this
    exact ⟨Int.one_le_abs (by omega),
      abs_output_le two card small fun i => ((hT i hash).2 x y).trans (by exact_mod_cast hn)⟩
  -- The sign is right unless one of the hashed comparisons is wrong.
  rw [pr_law]
  refine le_trans (Law.pr_mono _ fun hash wrong => ?_)
    ((Law.pr_exists_le_card_mul_const _ fun i => rarely i x y).trans ?_)
  · by_contra! right
    have : C.eval (Sum.elim x y) ↔ 0 ≤ total hash x y := by simp only [total, right]; exact fires _
    refine wrong ?_
    simp only [this]
    split_ifs
    · exact mul_pos_of_neg_of_neg (Int.cast_lt_zero.2 (by omega)) neg_one_lt_zero
    · exact mul_pos (Int.cast_pos.2 (by omega)) one_pos
  · rw [sq, mul_div_assoc]
    have hn : (n + 1 : ℝ) ≤ S := by exact_mod_cast hn
    gcongr

end ThresholdCircuits.LowerBounds
