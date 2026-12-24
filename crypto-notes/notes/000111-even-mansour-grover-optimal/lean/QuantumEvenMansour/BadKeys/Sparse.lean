import QuantumEvenMansour.BadKeys.Capture
import QuantumEvenMansour.BadKeys.Commutator

/-! # The database is almost always sparse (Lemma 11.5)

A random answer is seldom captured by two given sets. So the number of captured entries has a small exponential moment, and
we can afford a union bound over all pairs of sets. -/

noncomputable section
namespace QuantumEvenMansour.BadKeys
open Finset Blocks
open Function (Injective)
open Fintype (card)
variable {ρ X ι Key : Type} [Fintype ρ] [DecidableEq ρ] [Fintype X] [DecidableEq X] [AddCommGroup X] [Fintype ι]
  [Fintype Key] {k k' : Key → X} {n t : ℕ} {h : Database ρ X → ι → ℝ}

omit [Fintype X] in
theorem sq_change_le (A B : Finset X) (e : X × X) (I : Table X) :
    ((4 : ℝ) ^ captured k k' A B (insert e I) - 4 ^ captured k k' A B I) ^ 2 ≤
      9 * (4 ^ captured k k' A B I) ^ 2 * #(captors k k' A B e) := by
  by_cases same : captured k k' A B (insert e I) = captured k k' A B I
  · rw [same, sub_self, zero_pow two_ne_zero]
    positivity
  have new : e ∉ I := fun mem => same (by rw [insert_eq_of_mem mem])
  have caught : (captors k k' A B e).Nonempty := by_contra fun h => same (by rw [captured, filter_insert, ite_eq_right h]; rfl)
  have more : captured k k' A B (insert e I) = captured k k' A B I + 1 := by
    rw [captured, filter_insert, ite_eq_left caught, card_insert_of_notMem fun mem => new (mem_filter.1 mem).1]; rfl
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.2 (card_pos.2 caught)))
  rw [more, pow_succ (4 : ℝ)]
  ring

theorem moment_captured_le (hk : Injective k) (hk' : Injective k') (few : Few X t) (reach : Reachable t h) (c : ρ)
    (A B : Finset X) : ∑ I, ((4 : ℝ) ^ captured k k' A B (I c)) ^ 2 * sqLen (h I) ≤ (Real.exp 1 ^ (#A + #B)) ^ 2 := by
  have large : 10 * ((t : ℝ) + 10) ≤ √(card X) := Real.le_sqrt_of_sq_le (by
    have : (100 * (t + 10) ^ 2 : ℝ) ≤ card X := by exact_mod_cast few
    linarith)
  have root_pos : 0 < √(card X : ℝ) := lt_of_lt_of_le (by positivity) large
  have hθ : (0 : ℝ) ≤ 6 * (#A + #B) / √(card X) := by positivity
  refine (Real.sqrt_le_left (by positivity)).1 ((sqrt_moment_le (a := fun I => 4 ^ captured k k' A B (I c)) hθ
    (by simp [captured]) (fun I J le => ?_) (fun x J _ bounded => ?_) reach le_rfl).trans ?_)
  · exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (captured_mono A B (le c))) 2
  · refine (overAnswers_le few bounded (c := 0) (S := 9 * (4 ^ captured k k' A B (J c)) ^ 2 * ((#A + #B) ^ 2 / 4))
      (fun y => 9 * (4 ^ captured k k' A B (J c)) ^ 2 * #(captors k k' A B (entry x.2 y))) (by positivity)
      (fun y _ => ?_) ?_).trans (le_of_eq ?_)
    · by_cases here : c = x.1
      · rw [here, extend_self, zero_add]
        exact sq_change_le ..
      · rw [extend, Function.update_of_ne here, sub_self, zero_pow two_ne_zero]
        positivity
    · have : ∑ y ∈ free x.2 (J x.1), (#(captors k k' A B (entry x.2 y)) : ℝ) ≤ #A * #B := by
        exact_mod_cast sum_card_captors_le hk hk' A B _ x.2
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ((#A : ℝ) - #B)]) (by positivity)
    · rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
  · refine (Real.one_add_pow_le_exp_mul (by linarith) t).trans ?_
    rw [Real.exp_one_pow, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ root_pos, Nat.cast_add]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith [mul_le_mul_of_nonneg_left (show 6 * (t : ℝ) ≤ √(card X) by linarith) (show (0 : ℝ) ≤ #A + #B by positivity)]

open Classical in
/-- The indicator of the tables that are not sparse. -/
def dense (n : ℕ) (k k' : Key → X) (I : Table X) : ℝ := if Sparse n k k' I then 0 else 1

omit [Fintype X] in
theorem dense_nonneg (I : Table X) : 0 ≤ dense n k k' I := by
  rw [dense]; split_ifs <;> norm_num

omit [Fintype X] in
theorem dense_mono {I J : Table X} (sub : J ⊆ I) : dense n k k' J ≤ dense n k k' I := by
  by_cases sparse : Sparse n k k' I
  · rw [dense, dense, ite_eq_left sparse, ite_eq_left (sparse.mono sub)]
  · rw [dense, dense, ite_eq_right sparse]; split_ifs <;> norm_num

/-- Markov's inequality and the union bound. -/
theorem dense_le (size : card X = 2 ^ n) (I : Table X) :
    dense n k k' I ≤ ∑ p : Finset X × Finset X,
      ((4 : ℝ) ^ captured k k' p.1 p.2 I) ^ 2 / (card X * ((card X : ℝ) ^ (#p.1 + #p.2)) ^ 3) := by
  have pos : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  rw [dense]
  split_ifs with sparse
  · positivity
  simp only [Sparse, not_forall, not_le] at sparse
  obtain ⟨A, B, many⟩ := sparse
  have nonempty : 0 < #A := by
    obtain ⟨e, he⟩ := card_pos.1 (Nat.zero_lt_of_lt many)
    obtain ⟨K, hK⟩ := (mem_filter.1 he).2
    exact card_pos.2 ⟨_, (mem_captors.1 hK).1⟩
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ (A, B)))
  have : card X * (card X ^ (#A + #B)) ^ 3 ≤ ((2 ^ 2) ^ captured k k' A B I) ^ 2 := by
    simp only [size, ← pow_mul, ← pow_add, -Nat.reducePow]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left n (show 1 ≤ #A + #B by omega)])
  rw [le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast this

/-- **Lemma 11.5**, with 16 / N in place of the paper's N⁻⁴. -/
theorem weight_dense_le (size : card X = 2 ^ n) (hk : Injective k) (hk' : Injective k') (few : Few X t)
    (reach : Reachable t h) (c : ρ) : ∑ I, dense n k k' (I c) * sqLen (h I) ≤ 16 / card X := by
  have pos : (0 : ℝ) < card X := Nat.cast_pos.2 Fintype.card_pos
  have four : (4 : ℝ) ≤ card X := Nat.ofNat_le_cast.2 (le_trans (by norm_num) (few.mono t.zero_le))
  have euler : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  have subsets : ∑ A : Finset X, (card X : ℝ)⁻¹ ^ #A ≤ 4 := by
    have binomial := Fintype.sum_pow_mul_eq_add_pow X (card X : ℝ)⁻¹ 1
    have limit := Real.one_add_pow_le_exp_mul (x := (card X : ℝ)⁻¹) (by linarith [inv_pos.2 pos]) (card X)
    simp only [one_pow, mul_one, mul_inv_cancel₀ pos.ne'] at binomial limit
    rw [binomial, add_comm]
    exact limit.trans euler
  calc _ ≤ ∑ p : Finset X × Finset X, (∑ I, ((4 : ℝ) ^ captured k k' p.1 p.2 (I c)) ^ 2 * sqLen (h I)) /
        (card X * ((card X : ℝ) ^ (#p.1 + #p.2)) ^ 3) := by
        refine (sum_le_sum fun I _ => mul_le_mul_of_nonneg_right (dense_le size (I c)) (sqLen_nonneg _)).trans ?_
        simp only [sum_mul, sum_div, div_mul_eq_mul_div]
        exact sum_comm.le
    _ ≤ ∑ p : Finset X × Finset X, (card X : ℝ)⁻¹ ^ #p.1 * (card X : ℝ)⁻¹ ^ #p.2 / card X := by
        refine sum_le_sum fun p _ => ?_
        rw [div_le_iff₀ (by positivity), ← pow_add, inv_pow]
        calc _ ≤ _ := moment_captured_le hk hk' few reach c p.1 p.2
          _ ≤ ((card X : ℝ) ^ (#p.1 + #p.2)) ^ 2 := by gcongr; exact le_trans euler four
          _ = _ := by field_simp
    _ = (∑ A : Finset X, (card X : ℝ)⁻¹ ^ #A) ^ 2 / card X := by
        rw [← sum_div, Fintype.sum_prod_type, sq, sum_mul_sum]
    _ ≤ 4 ^ 2 / card X := by gcongr
    _ = _ := by norm_num

end QuantumEvenMansour.BadKeys
