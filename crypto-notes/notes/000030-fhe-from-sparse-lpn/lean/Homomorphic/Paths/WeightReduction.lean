import Homomorphic.Statements
import Homomorphic.Background.Powers
import Homomorphic.Paths.Success

/-! # With `n ^ b` rows, paths reduce the weight to `Õ(n ^ μ)` (Corollary 6.4) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Real

/-- The number of rows `m(n)` of equation (6.3). -/
def rowCount (k : ℕ) (μ : ℚ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ sampleExponent k μ⌋₊

/-- The bound on the weight `ℓ(n)` of equation (6.3). -/
def weightBound (μ : ℚ) (n : ℕ) : ℕ := ⌈2 ^ 21 * (n : ℝ) ^ (μ : ℝ) * (Nat.clog 2 n : ℝ) ^ 7⌉₊

variable {k : ℕ} {μ : ℚ}

theorem one_lt_sampleExponent (three : 3 ≤ k) (lt : μ < 1) : 1 < sampleExponent k μ := by
  have : (3 : ℝ) ≤ k := by exact_mod_cast three
  have : (μ : ℝ) < 1 := by exact_mod_cast lt
  exact lt_add_of_pos_right _ (mul_pos (by linarith) (by linarith))

theorem pathLength_two_pow (r : ℕ) : pathLength (2 ^ r) = 2 * r + 1 := by rw [pathLength, Nat.clog_pow 2 _ one_lt_two]

theorem weightBound_two_pow (r : ℕ) : weightBound μ (2 ^ r) = ⌈2 ^ 21 * ((2 : ℝ) ^ (μ : ℝ)) ^ r * r ^ 7⌉₊ := by
  rw [weightBound, two_pow_rpow, Nat.clog_pow 2 _ one_lt_two]

theorem one_le_base (pos : 0 < μ) : (1 : ℝ) ≤ 2 ^ (μ : ℝ) := one_le_rpow one_le_two (by exact_mod_cast pos.le)

theorem base_lt_two (lt : μ < 1) : (2 : ℝ) ^ (μ : ℝ) < 2 :=
  (rpow_lt_rpow_of_exponent_lt one_lt_two (by exact_mod_cast lt)).trans_eq (rpow_one 2)

theorem le_weightBound (pos : 0 < μ) (r : ℕ) : 2 ^ 21 * r ^ 7 ≤ weightBound μ (2 ^ r) := by
  rw [weightBound_two_pow, ← Nat.cast_le (α := ℝ)]
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  nlinarith [one_le_pow₀ (n := r) (one_le_base pos), pow_nonneg (r.cast_nonneg (α := ℝ)) 7]

theorem weightBound_le (pos : 0 < μ) {r : ℕ} (one : 1 ≤ r) : weightBound μ (2 ^ r) ≤ 2 ^ 22 * r ^ 7 * ((2 : ℝ) ^ (μ : ℝ)) ^ r := by
  have : (1 : ℝ) ≤ (2 ^ (μ : ℝ)) ^ r * r ^ 7 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_base pos)) (one_le_pow₀ (by exact_mod_cast one))
  rw [weightBound_two_pow]
  exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)

/-- Dividing by about `2 r` and rounding down loses less than a factor of `3 r`. -/
theorem lt_mul_div {N t r : ℕ} (six : 6 ≤ r) (pos : 0 < t) (le : t ≤ 2 * r + 3) (large : 5 * t ≤ N) : N + 1 ≤ 3 * r * (N / t) := by
  have := Nat.lt_mul_div_succ N pos
  have := (Nat.le_div_iff_mul_le pos).2 large
  nlinarith

/-- The choice of `b` makes the powers of `n` cancel in the expansion `D`. -/
theorem le_expansion (three : 3 ≤ k) {n m' ℓ' : ℕ} {r : ℝ} (pos : 0 < n) (one : 1 ≤ r)
    (rows : (n : ℝ) ^ sampleExponent k μ ≤ 3 * r * m') (weight : 2 ^ 21 * (n : ℝ) ^ (μ : ℝ) * r ^ 7 ≤ 3 * r * ℓ') :
    192 * r ^ 2 ≤ expansion k n m' ℓ' := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 pos
  have hr : 0 < r := by linarith
  set θ := (n : ℝ) ^ ((μ - 1) / 2 : ℝ) with hθ
  have θ_pos : 0 < θ := rpow_pos_of_pos hn _
  have square : (n : ℝ) ^ (μ : ℝ) = θ ^ 2 * n := by
    rw [hθ, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_add_one hn.ne']
    congr 1; push_cast; ring
  have cancel : (n : ℝ) ^ sampleExponent k μ * θ ^ (k - 2) = n := by
    rw [hθ, ← rpow_natCast, ← rpow_mul hn.le, ← rpow_add hn, Nat.cast_sub (by omega)]
    exact (congrArg _ (by unfold sampleExponent; push_cast; ring)).trans (rpow_one _)
  have root : 576 * r ^ 3 * θ ≤ √(ℓ' / (2 * n)) := by
    refine le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (le_of_mul_le_mul_left ?_ (show 0 < 3 * r by linarith)))
    rw [square] at weight
    linarith [show 0 ≤ θ ^ 2 * n * r ^ 7 by positivity]
  calc 192 * r ^ 2 = 576 * r ^ 3 / (3 * r) := by field_simp; norm_num
    _ ≤ (576 * r ^ 3) ^ (k - 2) / (3 * r) :=
        div_le_div_of_nonneg_right (le_self_pow₀ (by linarith [one_le_pow₀ (n := 3) one]) (by omega)) (by linarith)
    _ = (n : ℝ) ^ sampleExponent k μ * θ ^ (k - 2) / n * ((576 * r ^ 3) ^ (k - 2) / (3 * r)) := by
        rw [cancel, div_self hn.ne', one_mul]
    _ = (n : ℝ) ^ sampleExponent k μ / (3 * r) / n * (576 * r ^ 3 * θ) ^ (k - 2) := by rw [mul_pow _ θ]; field_simp
    _ ≤ _ := by
        unfold expansion
        gcongr
        rwa [div_le_iff₀' (by linarith)]

/-- **Corollary 6.4.** -/
theorem paths_succeed (three : 3 ≤ k) (pos : 0 < μ) (lt : μ < 1) : ∀ᶠ r : ℕ in atTop,
    (((fixedWeight (2 ^ r) k).iid (Fin (rowCount k μ (2 ^ r)))).pr fun rows => ¬AlwaysSucceeds k (weightBound μ (2 ^ r)) rows) ≤
      (2 * r + 1) / 2 ^ weightBound μ (2 ^ r) := by
  filter_upwards [eventually_ge_atTop (2 * k), eventually_mul_pow_le (by positivity) (base_lt_two lt) (2 ^ 22) 7] with r large small
  have six : (6 : ℝ) ≤ r := by exact_mod_cast (by omega : 6 ≤ r)
  have fits : weightBound μ (2 ^ r) ≤ 2 ^ r := by exact_mod_cast (weightBound_le pos (by omega)).trans small
  have many : 2 ^ r ≤ rowCount k μ (2 ^ r) := Nat.le_floor ((rpow_one _).ge.trans
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) (one_lt_sampleExponent three lt).le))
  have long : 2 * k * (2 * r + 3) ≤ weightBound μ (2 ^ r) :=
    le_trans (by nlinarith [Nat.pow_le_pow_right (by omega : 0 < r) (by omega : 2 ≤ 7)]) (le_weightBound pos r)
  have five : 5 * (2 * r + 3) ≤ weightBound μ (2 ^ r) := (Nat.mul_le_mul_right _ (by omega)).trans long
  have rows : (rowCount k μ (2 ^ r) : ℝ) + 1 ≤ 3 * r * (rowCount k μ (2 ^ r) / (2 * r + 1) : ℕ) := by
    exact_mod_cast lt_mul_div (by omega) (by omega) (by omega) (by omega)
  have weight : (weightBound μ (2 ^ r) : ℝ) ≤ 3 * r * (weightBound μ (2 ^ r) / (2 * r + 3) : ℕ) := by
    exact_mod_cast Nat.le_of_succ_le (lt_mul_div (by omega) (by omega) le_rfl five)
  have expands := le_expansion (μ := μ) three (Nat.two_pow_pos r) (by linarith) ((Nat.lt_floor_add_one _).le.trans rows)
    (le_trans (by rw [weightBound, Nat.clog_pow 2 _ one_lt_two]; exact Nat.le_ceil _) weight)
  generalize weightBound μ (2 ^ r) = ℓ at *
  refine (pr_not_alwaysSucceeds_le (ℓ' := ℓ / (2 * r + 3)) (L := ℓ * log 2) three fits (by rw [pathLength_two_pow])
    ((Nat.le_div_iff_mul_le (by omega)).2 long) (mul_nonneg ℓ.cast_nonneg log_two_pos.le) ?_).trans_eq ?_
  · rw [pathLength_two_pow, Nat.cast_pow, Nat.cast_ofNat, log_pow]
    calc _ = 64 * ℓ * ((r + 1) * log 2) := by ring
      _ ≤ 64 * ℓ * r := mul_le_mul_of_nonneg_left (by nlinarith only [six, log_two_lt_d9]) (by positivity)
      _ ≤ 192 * r ^ 2 * (ℓ / (2 * r + 3) : ℕ) := by nlinarith only [six, weight]
      _ ≤ _ := mul_le_mul_of_nonneg_right expands (Nat.cast_nonneg _)
  · rw [exp_neg, exp_nat_mul, exp_log two_pos, pathLength_two_pow]
    push_cast
    rfl

section
variable {α : Type} {e : α → Tree} {n : α → ℕ}

theorem ptime_rowCount (three : 3 ≤ k) (lt : μ < 1) (hn : PTime e n) : PTime e fun a => rowCount k μ (n a) := by
  have rational : ((1 + (k / 2 - 1) * (1 - μ) : ℚ) : ℝ) = sampleExponent k μ := by push_cast; rfl
  have nonneg := Rat.cast_nonneg.1 ((zero_le_one.trans (one_lt_sampleExponent three lt).le).trans rational.ge)
  exact (ptime_floor_rpow nonneg (.const 1) hn).congr fun a => by rw [rational, Nat.cast_one, one_mul, rowCount]

theorem ptime_weightBound (pos : 0 < μ) (hn : PTime e n) : PTime e fun a => weightBound μ (n a) :=
  (ptime_ceil_rpow (c := fun a => 2 ^ 21 * Nat.clog 2 (n a) ^ 7) pos.le (by ptime) hn).congr fun a =>
    congrArg Nat.ceil (by push_cast; ring)

end

/-- **Anyone can make a vector sparser.** -/
theorem weight_reduction : WeightReduction := by
  intro k μ three pos lt
  have := ptime_rowCount three lt PTime.self
  have := ptime_weightBound pos PTime.self
  let select (n : ℕ) (x : (Fin (rowCount k μ n) → Str n) × Str n) : Finset (Fin (rowCount k μ n)) :=
    {i | reduce k (weightBound μ n) x.1 x.2 i ≠ 0}
  refine ⟨select, show Efficient select by dsimp only [select]; efficient, eventually_map.2 ?_⟩
  filter_upwards [paths_succeed three pos lt, eventually_gt_atTop k] with r succeeds large
  have bound : ⌈2 ^ 21 * ((2 ^ r : ℕ) : ℝ) ^ (μ : ℝ) * r ^ 7⌉₊ = weightBound μ (2 ^ r) := by
    rw [weightBound, Nat.clog_pow 2 _ one_lt_two]
  rw [Law.pr_not, sub_le_comm] at succeeds
  simp only [logb_two_pow, bound]
  refine succeeds.trans (Law.pr_mono_support _ fun rows mem always v => ?_)
  obtain ⟨light, few⟩ := always.reduce
    (fun i => ((mem_support_fixedWeight (large.trans Nat.lt_two_pow_self).le).1 (Law.mem_support_pi.1 mem i)).le)
    ((Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))).trans_le (le_weightBound pos r)) v
  have same : mark (select (2 ^ r) (rows, v)) = reduce k (weightBound μ (2 ^ r)) rows v := funext fun i => by
    simp only [mark_apply, select, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (by decide : ∀ b : F2, (if b ≠ 0 then 1 else 0) = b) _
  rw [← same, mark_vecMul] at light
  rw [pathLength_two_pow] at few
  exact ⟨light, by exact_mod_cast few⟩

end Homomorphic
