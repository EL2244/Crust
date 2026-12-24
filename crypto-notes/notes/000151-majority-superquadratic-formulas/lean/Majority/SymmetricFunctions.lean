import Majority.ParityShrinkage
import Majority.Background.RareVariables
import Majority.SymmetricFunctions.Survival
import Majority.SymmetricFunctions.Gain

/-!
# Majority needs superquadratic formulas (Section 8.2)

Let a function of 2k variables jump at the middle, as majority does. After a p-random restriction it still needs
Ω(p² k²) parity leaves (`JumpsAt.le_ex_Lxor_restrict`), while for a suitable p it has about ε p² L of them
(`parity_shrinkage`). So L = Ω(k² / ε), and we may take 1/ε to be a small power of log k. For a jump at another layer we
keep 2k variables that have at most their share of the leaves. Majority, counting modulo q and almost all symmetric
functions jump near the middle.

The paper applies Chebyshev's inequality to the restriction, and we use the variance directly.
-/

namespace Majority
open Complexity Filter Finset

namespace SymmetricFunctions

/-- The two sides of (3.1), with the factors p² cancelled. -/
theorem compare {k p M X : ℝ} (hk : 1 ≤ k) (hM : 0 < M) (hp : 1 / M ≤ p) (h1 : p ≤ 1) (small : 10 ^ 45 * M ^ 3 ≤ k)
    (h : (p * k) ^ 2 ≤ 2 * 10 ^ 44 * (p ^ 2 * X + M) + 8 * k) : k ^ 2 ≤ 10 ^ 45 * X := by
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have pM : 1 ≤ p * M := (div_le_iff₀ hM).1 hp
  have M1 : 1 ≤ M := pM.trans (mul_le_of_le_one_left hM.le h1)
  have negligible : 10 ^ 45 * (k * M) ≤ (p * k) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left small (show 0 ≤ p ^ 2 * k by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) pM) (show 0 ≤ k * M by positivity)]
  refine le_of_mul_le_mul_left (a := p ^ 2) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hk hM.le, mul_le_mul_of_nonneg_left M1 (zero_le_one.trans hk)]

/-- The bound for a jump at the middle. We write `gain (4 * k)` so that it says something for k = 1 too. -/
theorem jump_at_middle :
    ∃ C > (0 : ℝ), ∀ (k : ℕ) (f : BoolFn (Fin (2 * k))), JumpsAt f k → k ^ 2 * gain (4 * k) ≤ C * L f := by
  obtain ⟨ε₀, hε₀, shrinks⟩ := parity_shrinkage
  obtain ⟨k₀, large⟩ := eventually_atTop.1
    ((tendsto_gain.eventually_ge_atTop ε₀⁻¹).and (eventually_range_small (A := 4 * 10 ^ 45) (by norm_num)))
  have g₀ := gain_nonneg (4 * k₀)
  refine ⟨10 ^ 45 + 10 ^ 44 * gain (4 * k₀), by positivity, fun k f jump => ?_⟩
  have L0 : (0 : ℝ) ≤ L f := Nat.cast_nonneg _
  rcases le_or_gt k k₀ with bounded | hk
  · have quadratic : (k : ℝ) ^ 2 ≤ 10 ^ 44 * L f := by linarith [jump.sq_le_Lxor (Fintype.card_fin _), Lxor_le_L f]
    linarith [mul_le_mul quadratic (gain_mono (Nat.mul_le_mul_left 4 bounded)) (gain_nonneg _) (by positivity)]
  obtain ⟨hε, small⟩ := large (4 * k) (by omega)
  have pos := (inv_pos.2 hε₀).trans_le hε
  obtain ⟨p, hp, h1, upper⟩ := shrinks (gain (4 * k))⁻¹ (inv_pos.2 pos) (inv_le_of_inv_le₀ hε₀ hε) _ f
  have hM := Real.rpow_pos_of_pos two_pos ((gain (4 * k))⁻¹ ^ (-400000 : ℝ))
  generalize (2 : ℝ) ^ (gain (4 * k))⁻¹ ^ (-400000 : ℝ) = M at hM hp upper small
  have lower := jump.le_ex_Lxor_restrict (Fintype.card_fin _) (le_trans (by positivity) hp) h1
  have h := compare (k := k) (X := L f / gain (4 * k)) (by exact_mod_cast (by omega : 1 ≤ k)) hM hp h1
    (by push_cast at small; linarith) (by rw [div_eq_mul_inv]; linarith)
  rw [← mul_div_assoc, le_div_iff₀ pos] at h
  linarith [mul_nonneg g₀ L0]

/-- Negating all variables moves a jump to the other half of the cube. -/
theorem exists_mirror {n k : ℕ} {f : BoolFn (Fin n)} (jump : JumpsAt f k) :
    ∃ g : BoolFn (Fin n), JumpsAt g (n - k) ∧ (L g : ℝ) ≤ L f := by
  have count (x : Fin n → Bool) : ones x + ones (fun i => !x i) = n := by
    simpa [ones_eq_card] using card_filter_add_card_filter_not (s := univ) fun i => x i = true
  refine ⟨fun x => f fun i => !x i, fun x y hx hy => (jump _ _ ?_ ?_).symm,
    (isMeasure_L.comp_le f (k := 1) fun i =>
      (isMeasure_L.not _).trans_le (by exact_mod_cast L_variable i)).trans_eq (one_mul _)⟩
  · have := count y; omega
  · have := count x; omega

/-- The bound for a jump at any layer. -/
theorem jump_anywhere : ∃ C > (0 : ℝ), ∀ (n k : ℕ) (f : BoolFn (Fin n)), JumpsAt f k →
    n * (min k (n - k) : ℕ) * gain (4 * min k (n - k)) ≤ C * L f := by
  obtain ⟨C, hC, middle⟩ := jump_at_middle
  have lower_half {n k : ℕ} {f : BoolFn (Fin n)} (jump : JumpsAt f k) (hk : 2 * k ≤ n) :
      n * k * gain (4 * k) ≤ 2 * C * L f := by
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · rw [Nat.cast_zero, mul_zero, zero_mul]; positivity
    obtain ⟨F, rfl, size⟩ := exists_smallest_formula f
    obtain ⟨G, pad, count, value, -, rare⟩ := exists_rare_variables F false (r := 2 * k) (by simpa using hk)
    have h := (middle k G.eval fun x y hx hy => by
      rw [value, value]; exact jump _ _ (by simpa [count] using hx) (by simpa [count] using hy)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (L_le_size G)) hC.le)
    have rare : (n * G.size : ℝ) ≤ 2 * k * L F.eval := by rw [Fintype.card_fin, size] at rare; exact_mod_cast rare
    refine le_of_mul_le_mul_left (a := (k : ℝ)) ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, mul_le_mul_of_nonneg_left rare hC.le]
  refine ⟨2 * C, by positivity, fun n k f jump => ?_⟩
  by_cases hk : 2 * k ≤ n
  · rw [min_eq_left (by omega)]; exact lower_half jump hk
  · obtain ⟨g, jump, same⟩ := exists_mirror jump
    rw [min_eq_right (by omega)]
    exact (lower_half jump (by omega)).trans (mul_le_mul_of_nonneg_left same (by positivity))

/-- The bound for a jump between n/4 and 3n/4. -/
theorem jump_near_middle : ∃ c₀ > (0 : ℝ), ∀ (n k : ℕ) (f : BoolFn (Fin n)), n ≤ 4 * k → 4 * k ≤ 3 * n → JumpsAt f k →
    c₀ * n ^ 2 * gain n ≤ L f := by
  obtain ⟨C, hC, bound⟩ := jump_anywhere
  refine ⟨(4 * C)⁻¹, by positivity, fun n k f low high jump => ?_⟩
  have near : n ≤ 4 * min k (n - k) := by omega
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul (Nat.cast_le.2 near) (gain_mono near) (gain_nonneg n) (Nat.cast_nonneg _)) n.cast_nonneg
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  linarith [bound n k f jump]

/-- A random sequence of bits rarely has period two over `m` steps. -/
theorem pr_period_two {n a : ℕ} : ∀ m, a + m < n →
    ((unif (Fin (n + 1) → Bool)).pr fun v => ∀ j < m, v (.ofNat _ (a + j)) = v (.ofNat _ (a + j + 2))) = (2 ^ m)⁻¹
  | 0, _ => by simp
  | m + 1, h => by
    have earlier {j : ℕ} (hj : j < a + m + 2) (v : Fin (n + 1) → Bool) :
        flipAt (Fin.ofNat _ (a + m + 2)) v (.ofNat _ j) = v (.ofNat _ j) :=
      flipAt_of_ne (Fin.ne_of_val_ne (by rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] <;> omega)) v
    have split := (unif (Fin (n + 1) → Bool)).pr_and_add_pr_and_not
      (fun v => ∀ j < m, v (.ofNat _ (a + j)) = v (.ofNat _ (a + j + 2)))
      fun v => v (.ofNat _ (a + m)) = v (.ofNat _ (a + m + 2))
    -- Flipping the last bit exchanges the two cases.
    rw [pr_period_two m (by omega), ← pr_unif_comp (Cube.law_flipAt (Fin.ofNat _ (a + m + 2))) fun v => _ ∧ ¬_] at split
    simp only [Nat.forall_lt_succ_right]
    rw [pow_succ, mul_inv, ← split, eq_mul_inv_iff_mul_eq₀ two_ne_zero, mul_two]
    refine congrArg _ (Law.pr_congr _ fun v => and_congr (forall₂_congr fun j hj => ?_) ?_)
    · exact iff_of_eq (congrArg₂ Eq (earlier (by omega) v) (earlier (by omega) v)).symm
    · rw [earlier (j := a + m) (by omega), flipAt_self, bitNot_eq_not, Bool.not_eq_not]

end SymmetricFunctions

open SymmetricFunctions

/-- **Theorem 3.3.** -/
theorem jump_bound : JumpBound := by
  obtain ⟨C, hC, bound⟩ := jump_anywhere
  refine ⟨C⁻¹, inv_pos.2 hC, fun n k f _ _ jump => ?_⟩
  dsimp only
  rw [mul_assoc, mul_assoc, inv_mul_le_iff₀ hC, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (gain_mono (by omega)) (by positivity)).trans (bound n k f jump)

/-- **Theorem 1.2.** Majority jumps at ⌊n/2⌋. -/
theorem formula_bound : FormulaBound := by
  obtain ⟨c₀, hc₀, bound⟩ := jump_near_middle
  refine ⟨c₀, hc₀, fun n => ?_⟩
  rcases le_or_gt n 1 with h | h
  · rw [gain_eq_zero h, mul_zero]; exact Nat.cast_nonneg _
  · exact bound n (n / 2) _ (by omega) (by omega) fun x y hx hy => by simp only [majority, ne_eq, decide_eq_decide]; omega

/-- Counting modulo q jumps just after every multiple of q. -/
theorem counting_bound : CountingBound := by
  obtain ⟨c₀, hc₀, bound⟩ := jump_near_middle
  refine ⟨c₀, hc₀, fun q hq => (eventually_ge_atTop (4 * q)).mono fun n hn => ?_⟩
  have := Nat.div_add_mod (n / 2) q
  have := Nat.mod_lt (n / 2) (show 0 < q by omega)
  refine bound n (q * (n / 2 / q) + 1) _ (by omega) (by omega) fun x y hx hy => ?_
  have below : q ∣ ones x := ⟨n / 2 / q, by omega⟩
  have above : ¬q ∣ ones y := by
    rw [show ones y = ones x + 2 by omega, Nat.dvd_add_right below]
    exact Nat.not_dvd_of_pos_of_lt two_pos hq
  simp [divisible, below, above]

/-- A symmetric function without a jump between n/4 and 3n/4 has period two there. -/
theorem most_symmetric_functions : MostSymmetricFunctions := by
  obtain ⟨c₀, hc₀, bound⟩ := jump_near_middle
  refine ⟨c₀, hc₀, 1 / 4, by norm_num, (eventually_ge_atTop 2).mono fun n hn => ?_⟩
  refine (Law.pr_mono _ fun v small j hj => ?_).trans ((pr_period_two (a := n / 4) (n / 2) (by omega)).trans_le ?_)
  · refine by_contra fun differ => small.not_ge (bound n (n / 4 + j + 1) _ (by omega) (by omega) fun x y hx hy => ?_)
    rwa [symmetricFn, symmetricFn, Nat.add_right_cancel hx, hy]
  · rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    have : (n : ℝ) ≤ 4 * (n / 2 : ℕ) := by exact_mod_cast (by omega : n ≤ 4 * (n / 2))
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)

end Majority
