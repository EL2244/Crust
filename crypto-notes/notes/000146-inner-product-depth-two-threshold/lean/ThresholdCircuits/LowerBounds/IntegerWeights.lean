import Mathlib

/-!
# A threshold gate needs only polynomially many bits for each weight

The paper takes a vertex of a polyhedron. We use the argument of Frank and Tardos instead. By Dirichlet's theorem, a
multiple of the weights is close to a small integer vector. That vector decides all comparisons except its ties. The
remainder decides the ties, and it has fewer nonzero weights.
-/

noncomputable section

namespace ThresholdCircuits.LowerBounds

open Finset

variable {ι : Type} [Fintype ι]

/-- Dirichlet's theorem on simultaneous approximation. -/
theorem dirichlet (w : ι → ℝ) (Q : ℕ) [NeZero Q] :
    ∃ (q : ℕ) (p : ι → ℤ), 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧ ∀ i, Q * |q * w i - p i| < 1 := by
  classical
  obtain ⟨a, b, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (a : Fin (Q ^ Fintype.card ι + 1)) i => ((⌊Q * (a : ℕ) * w i⌋ : ℤ) : ZMod Q)) (by simp)
  wlog lt : (a : ℕ) < b generalizing a b
  · exact this b a ne.symm eq.symm (by omega)
  choose p hp using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun eq i)
  refine ⟨b - a, p, by omega, by omega, fun i => ?_⟩
  have := congrArg (Int.cast : ℤ → ℝ) (hp i)
  push_cast at this
  rw [← abs_of_nonneg (Q.cast_nonneg (α := ℝ)), ← abs_mul, abs_lt, Nat.cast_sub lt.le]
  constructor <;> linarith [Int.floor_le (Q * (a : ℕ) * w i), Int.floor_le (Q * (b : ℕ) * w i),
    Int.lt_floor_add_one (Q * (a : ℕ) * w i), Int.lt_floor_add_one (Q * (b : ℕ) * w i)]

theorem abs_sum_le_card_mul {f : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, |f i| ≤ B) (S : Finset ι) :
    |∑ i ∈ S, f i| ≤ Fintype.card ι * B :=
  calc _ ≤ #S * B := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans (by simp))
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ S)) hB

/-- A multiple of the weights is close to a small integer vector, and equal to it wherever the weight is zero or
largest. -/
theorem exists_approximation {w : ι → ℝ} (nonzero : w ≠ 0) (Q : ℕ) [NeZero Q] :
    ∃ (c : ℝ) (p : ι → ℤ) (top : ι), 0 < c ∧ w top ≠ 0 ∧ (∀ i, Q * |c * w i - p i| < 1) ∧
      (∀ i, |(p i : ℝ)| ≤ 2 * Q ^ Fintype.card ι) ∧ ∀ i, i = top ∨ w i = 0 → c * w i - p i = 0 := by
  have one : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.pos Q
  obtain ⟨j, hj⟩ := Function.ne_iff.1 nonzero
  obtain ⟨top, -, largest⟩ := exists_max_image univ (|w ·|) ⟨j, mem_univ j⟩
  have pos : 0 < |w top| := (abs_pos.2 hj).trans_le (largest j (mem_univ j))
  obtain ⟨q, p, hq, le, close⟩ := dirichlet (fun i => w i / |w top|) Q
  have close' (i : ι) := (le_mul_of_one_le_left (abs_nonneg _) one).trans_lt (close i)
  refine ⟨q / |w top|, p, top, div_pos (Nat.cast_pos.2 hq) pos, abs_pos.1 pos, ?_⟩
  simp only [div_mul_eq_mul_div, mul_div_assoc]
  refine ⟨close, fun i => ?_, fun i hi => ?_⟩
  · have le : (q : ℝ) ≤ Q ^ Fintype.card ι := by exact_mod_cast le
    have : |q * (w i / |w top|)| ≤ q := by
      rw [abs_mul, Nat.abs_cast, abs_div, abs_abs]
      exact mul_le_of_le_one_right q.cast_nonneg ((div_le_one pos).2 (largest i (mem_univ i)))
    linarith [abs_sub_abs_le_abs_sub (p i : ℝ) (q * (w i / |w top|)), (abs_sub_comm _ _).trans_lt (close' i),
      one_le_pow₀ (n := Fintype.card ι) one]
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, w i / |w top| = z := by
      obtain rfl | zero := hi
      · rcases abs_choice (w i) with h | h
        exacts [⟨1, by simp [h, abs_pos.1 pos]⟩, ⟨-1, by simp [h, div_neg, abs_pos.1 pos]⟩]
      · exact ⟨0, by simp [zero]⟩
    have := close' i
    simp only [hz] at this ⊢
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)

/-- An integer decides the sign of a sum with a small remainder, unless it is zero. -/
theorem nonneg_add_iff (z : ℤ) {a b K : ℝ} (ha : |a| < 1) (hb : |b| < K) (tie : 0 ≤ a ↔ 0 ≤ b) :
    0 ≤ z + a ↔ 0 ≤ K * z + b := by
  have hK := (abs_nonneg b).trans hb.le
  rw [abs_lt] at ha hb
  obtain h | rfl | h := lt_trichotomy z 0
  · have : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    exact iff_of_false (by linarith [ha.2]) (by linarith [hb.2, mul_le_mul_of_nonneg_left this hK])
  · simpa only [Int.cast_zero, mul_zero, zero_add] using tie
  · have : (1 : ℝ) ≤ z := by exact_mod_cast h
    exact iff_of_true (by linarith [ha.1]) (by linarith [hb.1, mul_le_mul_of_nonneg_left this hK])

/-- The induction on the number `d` of weights that may be nonzero. -/
theorem exists_integer_weights_of_support {Q d : ℕ} (hQ : Fintype.card ι < Q) (T : Finset ι) (w : ι → ℝ)
    (card : #T = d) (zero : ∀ i ∉ T, w i = 0) :
    ∃ v : ι → ℤ, (∀ i, |(v i : ℝ)| ≤ ((3 * Q ^ (Fintype.card ι + 1)) ^ d : ℕ)) ∧
      ∀ S : Finset ι, 0 ≤ ∑ i ∈ S, w i ↔ 0 ≤ ∑ i ∈ S, (v i : ℝ) := by
  classical
  have : NeZero Q := ⟨by omega⟩
  have hQ' : (Fintype.card ι : ℝ) < Q := by exact_mod_cast hQ
  have one : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_of_lt hQ
  induction d generalizing T w with
  | zero => exact ⟨0, by simp, by simp [fun i => zero i (by simp [card_eq_zero.1 card])]⟩
  | succ d ih =>
    obtain rfl | nonzero := eq_or_ne w 0
    · exact ⟨0, fun _ => le_of_eq_of_le (by simp) (Nat.cast_nonneg _), by simp⟩
    obtain ⟨c, p, top, hc, htop, close, small_p, exact⟩ := exists_approximation nonzero Q
    obtain ⟨v, small, same⟩ := ih (T.erase top) (fun i => c * w i - p i)
      (by rw [card_erase_of_mem (by_contra fun h => htop (zero _ h)), card]; rfl)
      fun i hi => exact i (or_iff_not_imp_left.2 fun ne => zero i fun h => hi (mem_erase.2 ⟨ne, h⟩))
    have hM : 0 < (3 * Q ^ (Fintype.card ι + 1)) ^ d := by have := NeZero.pos Q; positivity
    rw [pow_succ _ d]
    generalize (3 * Q ^ (Fintype.card ι + 1)) ^ d = M at small hM
    have hM : (0 : ℝ) < M := by exact_mod_cast hM
    have hQM : (0 : ℝ) < Q * M := by positivity
    refine ⟨fun i => Q * M * p i + v i, fun i => ?_, fun S => ?_⟩
    · push_cast
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hQM]
      have more := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := Fintype.card ι + 1) one) hM.le
      rw [pow_succ] at more ⊢
      linarith [small i, mul_le_mul_of_nonneg_left (small_p i) hQM.le]
    have each (i) : |c * w i - p i| ≤ 1 / Q := (le_div_iff₀' (by positivity)).2 (close i).le
    have rest : |∑ i ∈ S, (c * w i - p i)| < 1 :=
      (abs_sum_le_card_mul (by positivity) each S).trans_lt (by rwa [mul_one_div, div_lt_one (by positivity)])
    have rest' := (abs_sum_le_card_mul hM.le small S).trans_lt (mul_lt_mul_of_pos_right hQ' hM)
    have signs := nonneg_add_iff (∑ i ∈ S, p i) rest rest' (same S)
    push_cast at signs ⊢
    rw [sum_sub_distrib, add_sub_cancel, ← mul_sum, mul_nonneg_iff_of_pos_left hc] at signs
    rwa [sum_add_distrib, ← mul_sum]

/-- Real weights can be replaced by integers of polynomially many bits without changing the sign of any sum. -/
theorem exists_integer_weights (w : ι → ℝ) : ∃ v : ι → ℤ, (∀ i, |v i| ≤ 2 ^ (Fintype.card ι + 2) ^ 3) ∧
    ∀ S : Finset ι, 0 ≤ ∑ i ∈ S, w i ↔ 0 ≤ ∑ i ∈ S, v i := by
  obtain ⟨v, small, same⟩ := exists_integer_weights_of_support Nat.lt_two_pow_self univ w card_univ (by simp)
  refine ⟨v, fun i => ?_, fun S => (same S).trans (by norm_cast)⟩
  have (k : ℕ) : (3 * (2 ^ k) ^ (k + 1)) ^ k ≤ 2 ^ (k + 2) ^ 3 :=
    calc _ ≤ (2 ^ 2 * (2 ^ k) ^ (k + 1)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right two_pos (by linarith [k.zero_le, (k ^ 2).zero_le])
  exact_mod_cast (small i).trans (Nat.cast_le.2 (this _))

end ThresholdCircuits.LowerBounds
