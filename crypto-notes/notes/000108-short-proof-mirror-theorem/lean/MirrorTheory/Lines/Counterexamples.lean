import MirrorTheory.Statements
import MirrorTheory.Lines.Planes
import Shared.LinearAlgebra.Numerical
/-!
# The counterexamples (Example 5.2, Theorem 5.3 and Remark 5.5)

Lines with distinct slopes give the explicit example, and lines with random slopes give the others. With `20 ξ²` lines of length
`ξ` in `ξ³` planes the cubes add up to `20 N`, so any lower powers add up to a vanishing fraction of `N`.
-/
noncomputable section
open Finset Real
open Fintype (card)

namespace MirrorTheory
open Lines

theorem average_pos {n p e : ℕ} (S : System (BitStrings n) (Fin p) (Fin e)) (h : p ≤ 2 ^ n) : 0 < S.average :=
  div_pos (Nat.cast_pos.2 (Nat.descFactorial_pos.2 (by simpa using h))) (pow_pos (Nat.cast_pos.2 Fintype.card_pos) _)

/-- The system of `k` lines with distinct slopes. -/
theorem Lines.distinct_slopes (r t k : ℕ) {n p : ℕ} {c : ℝ} (hn : n = r + 2 * t) (hp : p = k * 2 ^ t) (ht : t ≠ 0)
    (few : k ≤ 2 ^ t) (h : loose (2 ^ r) k ≤ c * loose (2 ^ n) p) :
    ∃ (e : ℕ) (S : System (BitStrings n) (Fin p) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
      (∀ A ∈ S.components, #A = 2 ^ t) ∧ S.distinctSolutions ≤ c * S.average := by
  subst hn hp
  have length := GaloisField.fintype_card 2 t ht
  obtain ⟨slope⟩ : Nonempty (Fin k ↪ GaloisField 2 t) := Function.Embedding.nonempty_of_card_le (by simpa [length] using few)
  simpa only [length] using exists_system (coordinates r ht) (c := c) (congrArg (k * ·) length)
    ((noCollision_le_of_injective _ slope.injective).trans (by simpa using h))

/-- It is less likely that 240 lines land in distinct planes than that their points, thrown loose, are distinct. -/
theorem Lines.example_ratio : loose (2 ^ 14) 240 ≤ exp (-0.0011) * loose (2 ^ 30) 61440 := by
  refine (loose_le_exp (by norm_num)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_loose (by norm_num)) (exp_pos _).le))
  rw [← exp_add, exp_le_exp]
  norm_num

/-- **Example 5.2.** -/
theorem explicit_counterexample : ExplicitCounterexample := by
  have margin : exp (-0.0011) < 999 / 1000 := by numerical
  obtain ⟨e, S, acyclic, nonDegenerate, sizes, few⟩ :=
    distinct_slopes 14 8 240 (by norm_num) (by norm_num) (by norm_num) (by norm_num) example_ratio
  refine ⟨e, S, acyclic, nonDegenerate, sizes, ?_⟩
  exact few.trans_lt (mul_lt_mul_of_pos_right margin (average_pos S (by norm_num)))

/-- Theorem 5.3 in terms of the numbers of lines, planes and points on a line. -/
theorem Lines.random_slopes {r t k : ℕ} (long : 6 ≤ t) (few : 2 * k ≤ 2 ^ r) (repeats : 20 * 2 ^ r ≤ k * 2 ^ t)
    (head_start : 16 * 2 ^ r ≤ k * k) :
    ∃ (e : ℕ) (S : System (BitStrings (r + 2 * t)) (Fin (k * 2 ^ t)) (Fin e)), S.IsAcyclic ∧ S.NonDegenerate ∧
      (∀ A ∈ S.components, #A = 2 ^ t) ∧ S.distinctSolutions ≤ exp (-(k * (k / 2 ^ r) ^ 2 / 50)) * S.average := by
  have ht : t ≠ 0 := by omega
  have length := GaloisField.fintype_card 2 t ht
  obtain ⟨slope, h⟩ := exists_slopes (coordinates r ht) k
  have := h.trans (pr_parallel_le_loose (by simp) length (Nat.pow_le_pow_right two_pos long) few repeats head_start)
  rw [← pow_mul', ← pow_add] at this
  simpa only [length] using exists_system (coordinates r ht) (slope := slope) (c := exp (-(k * (k / 2 ^ r) ^ 2 / 50)))
    (congrArg (k * ·) length) (by simpa using this)

/-- **Theorem 5.3.** -/
theorem counterexamples : Counterexamples := by
  intro n t p long multiple N ξ lower upper
  obtain ⟨k, rfl⟩ := exists_eq_mul_left_of_dvd multiple
  have ξ_pos : 0 < ξ := pow_pos two_pos t
  have N_pos : 0 < N := pow_pos two_pos n
  rw [show ((k * 2 ^ t : ℕ) : ℝ) = k * ξ by push_cast; rfl] at lower upper ⊢
  have few := (le_div_iff₀ (by positivity)).1 upper
  have repeats := (div_le_iff₀ (by positivity)).1 (le_of_max_le_left lower)
  have head_start := pow_le_pow_left₀ (by positivity) (le_of_max_le_right lower) 2
  rw [mul_pow, sq_sqrt N_pos.le] at head_start
  have k_pos : 0 < k := Nat.pos_of_ne_zero fun h => by simp only [h, Nat.cast_zero] at repeats; linarith
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 * t := Nat.exists_eq_add_of_le' <| (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).1 <| by
    rw [pow_mul']
    show ξ ^ 2 ≤ N
    linarith [mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 k_pos) (sq_nonneg ξ)]
  have planes : N = 2 ^ r * ξ ^ 2 := by rw [← pow_mul', ← pow_add]
  have cancel {a b : ℕ} (h : a * ξ ^ 2 ≤ b * ξ ^ 2) : a ≤ b := Nat.cast_le.1 (le_of_mul_le_mul_right h (by positivity))
  rw [show ξ * (k * ξ) ^ 3 / (50 * N ^ 2) = k * (k / 2 ^ r) ^ 2 / 50 by rw [planes]; field_simp]
  exact random_slopes long (cancel (by push_cast; linarith)) (cancel (by push_cast; show _ ≤ k * ξ * _; linarith))
    (cancel (by push_cast; linarith))

/-- With components of one size `ξ`, the sum of the cubes is `ξ² p`. -/
theorem sum_cubes_of_equal_sizes {G : Type} {p e ξ : ℕ} {S : System G (Fin p) (Fin e)} (sizes : ∀ A ∈ S.components, #A = ξ) :
    ∑ A ∈ S.components, #A ^ 3 = ξ ^ 2 * p := calc
  _ = ∑ A ∈ S.components, ξ ^ 2 * #A := sum_congr rfl fun A hA => by rw [sizes A hA, pow_succ]
  _ = _ := by rw [← mul_sum, S.sum_card_components, Fintype.card_fin]

theorem cubes_are_tight : CubesAreTight := by
  intro t long
  have ξ_ge : 64 ≤ 2 ^ t := Nat.pow_le_pow_right two_pos long
  have planes : 2 ^ (3 * t) = 2 ^ t * 2 ^ t * 2 ^ t := by ring
  have square : 64 * 64 ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul ξ_ge ξ_ge
  have cube : 2 ^ t * 2 ^ t * 64 ≤ 2 ^ t * 2 ^ t * 2 ^ t := Nat.mul_le_mul_left _ ξ_ge
  obtain ⟨e, S, acyclic, nonDegenerate, sizes, short⟩ := random_slopes (r := 3 * t) (k := 20 * (2 ^ t * 2 ^ t)) long
    (by rw [planes]; omega) (by rw [planes, mul_assoc 20]) (by rw [planes]; nlinarith)
  have room : 20 * (2 ^ t * 2 ^ t) * 2 ^ t ≤ 2 ^ (3 * t + 2 * t) := by
    rw [pow_add, planes, two_mul, pow_add]; nlinarith
  refine ⟨_, _, e, S, acyclic, nonDegenerate, sizes, by rw [sum_cubes_of_equal_sizes sizes]; ring, short.trans_lt ?_⟩
  have loss : (((20 * (2 ^ t * 2 ^ t) : ℕ) : ℝ) * ((20 * (2 ^ t * 2 ^ t) : ℕ) / 2 ^ (3 * t)) ^ 2 / 50) = 160 := by
    push_cast; field_simp; ring
  have margin : exp (-160) < 1 / 100 := by numerical
  rw [loss, div_eq_mul_one_div S.average, mul_comm S.average]
  exact mul_lt_mul_of_pos_right margin (average_pos S room)

theorem cubes_are_necessary : CubesAreNecessary := by
  intro α c hα hc
  have ratio_lt : (2 : ℝ) ^ (α - 3) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show 0 < c / 20 by positivity) ratio_lt
  obtain ⟨n, p, e, S, acyclic, nonDegenerate, sizes, cubes, fails⟩ := cubes_are_tight (t + 6) (by omega)
  refine ⟨n, p, e, S, acyclic, nonDegenerate, ?_, fails⟩
  calc ∑ A ∈ S.components, (#A : ℝ) ^ α ≤ ∑ A ∈ S.components, c / 20 * (#A ^ 3 : ℕ) := sum_le_sum fun A hA => by
        have ξ_pos : (0 : ℝ) < 2 ^ (t + 6) := by positivity
        have small : ((2 : ℝ) ^ (t + 6)) ^ (α - (3 : ℕ)) ≤ c / 20 := by
          rw [← rpow_natCast, ← rpow_mul two_pos.le, mul_comm, rpow_mul two_pos.le, rpow_natCast, Nat.cast_ofNat]
          exact (pow_le_pow_of_le_one (by positivity) ratio_lt.le (by omega)).trans ht.le
        rw [rpow_sub ξ_pos, rpow_natCast, div_le_iff₀ (by positivity)] at small
        simpa only [sizes A hA, Nat.cast_pow, Nat.cast_ofNat] using small
    _ = c * 2 ^ n := by rw [← mul_sum, ← Nat.cast_sum, cubes]; push_cast; ring

/-- **Remark 5.5.** -/
theorem no_linear_condition : NoLinearCondition := by
  intro c hc
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (20 / c) (one_lt_two (α := ℝ))
  obtain ⟨n, p, e, S, acyclic, nonDegenerate, sizes, cubes, fails⟩ := cubes_are_tight (t + 6) (by omega)
  refine ⟨n, p, e, S, acyclic, nonDegenerate, ?_, fails⟩
  have largest : S.maxSize ≤ 2 ^ (t + 6) := Finset.sup_le fun A hA => (sizes A hA).le
  have cubes : ((2 : ℝ) ^ (t + 6)) ^ 2 * p = 20 * 2 ^ n := by exact_mod_cast (sum_cubes_of_equal_sizes sizes).symm.trans cubes
  have long : 20 ≤ 2 ^ (t + 6) * c := (div_le_iff₀ hc).1 (ht.le.trans (pow_le_pow_right₀ one_le_two (by omega)))
  calc (S.maxSize * p : ℝ) ≤ 2 ^ (t + 6) * p := by exact_mod_cast Nat.mul_le_mul_right p largest
    _ ≤ c * 2 ^ n := le_of_mul_le_mul_left (a := 2 ^ (t + 6))
      (by linarith [mul_le_mul_of_nonneg_right long (pow_pos two_pos n).le]) (by positivity)

end MirrorTheory
