import SpnFromLpn.Assumption
import SpnFromLpn.Estimates
import Shared.LinearAlgebra.Logb

/-!
# A scale for every attacker (Section 4.2 and Lemma 9.18)

The scale `(i, j)` is the tree of height `i + j` for LPN in dimension `K = 2 ^ 2 ^ i`. Its addresses have about `2 ^ j lg K`
bits, and it has about `K ^ j` gates. For an attacker of polynomial size we take a constant `j` and `K ≈ N ^ (1 / j)`. For
larger attackers we take `lg K ≈ √(lg N)` and let `j` grow.
-/

noncomputable section
namespace SpnFromLpn
open Cryptography Filter Shared

/-- The scale `(i, j)` protects the `N`th cipher from attackers of size `s`. The constant `C` comes from the reductions. -/
structure Protects (C : ℕ) (η : ℕ → ℝ) (N s i j : ℕ) : Prop where
  pos : 0 < s
  /-- The tree has at most `N` gates. -/
  fits : C * (i + j + 1) ^ 2 + 2 ^ i * (j + C) ≤ Nat.log 2 N
  /-- There are far more addresses than queries. -/
  long : s ^ C ≤ 2 ^ 2 ^ (i + j)
  /-- The noise is low enough for the decoder. -/
  low : η (2 ^ 2 ^ i) ≤ 1 / 2 ^ (C * (i + j))
  /-- LPN is hard even for attackers who can read the tree's whole table. -/
  hard : LPNHard (2 ^ 2 ^ i) (η (2 ^ 2 ^ i)) ((2 ^ 2 ^ (i + j)) ^ C) (1 / ((2 ^ 2 ^ (i + j)) ^ C : ℕ))

/-- Statement (9.1): some scale protects the `N`th cipher from attackers of size `s`. -/
def HasScale (C : ℕ) (η : ℕ → ℝ) (N s : ℕ) : Prop := ∃ i j, Protects C η N s i j

variable {η : ℕ → ℝ} {β : ℝ}

theorem HasScale.pos {C N s : ℕ} : HasScale C η N s → 0 < s := fun ⟨_, _, scale⟩ => scale.pos

theorem HasScale.mono {C N s s' : ℕ} (h : HasScale C η N s) (pos : 0 < s') (le : s' ≤ s) : HasScale C η N s' :=
  let ⟨i, j, scale⟩ := h
  ⟨i, j, { scale with pos, long := (Nat.pow_le_pow_left le C).trans scale.long }⟩

theorem eventually_at_dimension {P : ℕ → Prop} (h : ∀ᶠ K in atTop, P K) : ∀ᶠ i : ℕ in atTop, P (2 ^ 2 ^ i) :=
  have grows := tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  (grows.comp grows).eventually h

/-- For large `N`, the number `lg N` lies between two late terms of an unbounded sequence. -/
theorem eventually_between (g : ℕ → ℕ) (unbounded : ∀ i, i ≤ g i) {P : ℕ → Prop}
    (h : ∀ᶠ i in atTop, ∀ N, g i ≤ Nat.log 2 N → Nat.log 2 N < g (i + 1) → P N) : ∀ᶠ N in atTop, P N := by
  obtain ⟨i₀, h⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨2 ^ g i₀, fun N hN => by_contra fun no => ?_⟩
  have below (k : ℕ) : g (i₀ + k) ≤ Nat.log 2 N := by
    induction k with
    | zero => exact Nat.le_log_of_pow_le Nat.one_lt_two hN
    | succ k ih => exact not_lt.1 fun lt => no (h _ (Nat.le_add_right ..) N ih lt)
  have := (unbounded _).trans (below (Nat.log 2 N + 1))
  omega

/-! ## Attackers of polynomial size -/

/-- **Lemma 9.18(a).** A constant `j` protects against the size `N ^ c`. -/
theorem polynomial_scale (C : ℕ) (low : LowNoise (2 * C) η) (hard : DecisionLPN Polynomially η) (c : ℕ) :
    ∀ᶠ N in atTop, HasScale C η N (N ^ c) := by
  obtain ⟨j, hj⟩ := (eventually_le_two_pow fun j => 2 * (j + C + 1) * (c * C)).exists
  refine (eventually_gt_atTop 0).mp <| eventually_between (fun i => 2 ^ i * (j + C + 1))
    (fun i => Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega))) ?_
  filter_upwards [eventually_at_dimension low, eventually_at_dimension (hard (2 ^ j * C)), eventually_ge_atTop j,
    eventually_le_two_pow fun i => C * (i + j + 1) ^ 2] with i low hard large small N above below pos
  refine ⟨i, j, Nat.pow_pos pos, by rw [mul_add _ _ 1] at above; omega, ?long, low.trans ?low,
    LPNHard.of_le hard (by positivity) (by simp only [← pow_mul, pow_add, mul_assoc, le_rfl])⟩
  case long =>
    rw [← pow_mul]
    refine (Nat.pow_le_pow_left (Nat.lt_pow_of_log_lt one_lt_two below).le _).trans ?_
    rw [← pow_mul, pow_add 2 i j]
    exact Nat.pow_le_pow_right Nat.two_pos (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ hj))
  case low =>
    push_cast
    rw [Real.logb_two_two_pow, Nat.cast_pow, ← pow_mul]
    exact one_div_natCast_pow_le le_rfl (by linarith [Nat.mul_le_mul_left C large])

/-! ## Larger attackers -/

/-- At a rate `K ^ (-β)` and with `lg K ≤ √(lg N)`, the height may be any small fraction of `lg K`. -/
theorem tall_scales (C : ℕ) (pos : 0 < β) (low : ∀ᶠ K : ℕ in atTop, η K ≤ (K : ℝ) ^ (-β)) :
    ∃ r, ∀ᶠ i in atTop, ∀ N j bits T, r * (i + j + 1) ≤ 2 ^ i → 2 ^ i * 2 ^ i ≤ Nat.log 2 N → bits ≤ 2 ^ j →
      2 ^ (2 * i + j) ≤ T → LPNHard (2 ^ 2 ^ i) (η (2 ^ 2 ^ i)) (2 ^ T) (1 / (2 ^ T : ℕ)) → HasScale C η N (2 ^ bits) := by
  obtain ⟨r, hr⟩ := exists_nat_ge (C / β)
  refine ⟨r + (2 * C + 1), ?_⟩
  filter_upwards [eventually_at_dimension low, eventually_le_two_pow fun _ => C]
    with i low large N j bits T short above le strong hard
  rw [add_mul] at short
  refine ⟨i, j, Nat.two_pow_pos _, le_trans ?fits above, ?long, low.trans ?low, hard.of_le (by positivity) ?hard⟩
  case fits =>
    have h : (2 * C + 1) * (i + j + 1) ≤ 2 ^ i := by omega
    have h1 : i + j + 1 ≤ 2 ^ i := (Nat.le_mul_of_pos_left _ (by omega)).trans h
    have h2 : j + C ≤ (i + j + 1) + C * (i + j + 1) := Nat.add_le_add (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    calc _ = (i + j + 1) * (C * (i + j + 1)) + 2 ^ i * (j + C) := by ring
      _ ≤ 2 ^ i * (C * (i + j + 1)) + 2 ^ i * ((i + j + 1) + C * (i + j + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
      _ = 2 ^ i * ((2 * C + 1) * (i + j + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  case long =>
    rw [← pow_mul, pow_add 2 i j, mul_comm]
    exact Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul large le)
  case low =>
    have h : ((r * (i + j) : ℕ) : ℝ) ≤ (2 ^ i : ℕ) := Nat.cast_le.2 (by rw [mul_add r _ 1] at short; omega)
    rw [div_le_iff₀ pos] at hr
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
      ← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Nat.cast_mul] at h ⊢
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (i + j)), mul_le_mul_of_nonneg_right h pos.le]
  case hard =>
    rw [show 2 * i + j = i + j + i by omega, pow_add 2 _ i] at strong
    rw [← pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos ((Nat.mul_le_mul_left _ large).trans strong)

theorem le_two_pow_mul_self (i : ℕ) : i ≤ 2 ^ i * 2 ^ i := Nat.lt_two_pow_self.le.trans (Nat.le_mul_self _)

/-- **Lemma 9.18(b).** Some `j = O(lg lg N)` protects against the size `2 ^ (lg N) ^ c`. -/
theorem quasipolynomial_scale (C : ℕ) (pos : 0 < β) (low : ∀ᶠ K : ℕ in atTop, η K ≤ (K : ℝ) ^ (-β))
    (hard : DecisionLPN Quasipolynomially η) (c : ℕ) : ∀ᶠ N in atTop, HasScale C η N (2 ^ Nat.log 2 N ^ c) := by
  obtain ⟨r, tall⟩ := tall_scales C pos low
  refine eventually_between _ le_two_pow_mul_self ?_
  filter_upwards [tall, eventually_at_dimension (hard (4 * c + 2)), eventually_ge_atTop 1,
    eventually_le_two_pow fun i => r * (i + (i + 1 + (i + 1)) * c + 1)] with i tall hard large short N above below
  refine tall N _ _ _ short above ?_ ?_ hard
  · rw [pow_mul, pow_add]
    exact Nat.pow_le_pow_left below.le c
  · rw [Nat.log_pow Nat.one_lt_two, ← pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by linarith [Nat.mul_le_mul_right c large])

/-- Some `j = Ω(√(lg N))` protects against the size `2 ^ 2 ^ j`. -/
theorem tallest_scale (C : ℕ) (pos : 0 < β) (low : ∀ᶠ K : ℕ in atTop, η K ≤ (K : ℝ) ^ (-β))
    (hard : DecisionLPN Subexponentially η) :
    ∃ r, ∀ᶠ N in atTop, ∃ j, Nat.log 2 N < (r * j) ^ 2 ∧ HasScale C η N (2 ^ 2 ^ j) := by
  obtain ⟨r₀, tall⟩ := tall_scales C pos low
  obtain ⟨q, hard⟩ := Subexponentially.exists_root hard
  obtain ⟨r, hr₀, hq⟩ : ∃ r, r₀ < r ∧ 2 * q ≤ r := ⟨r₀ + 2 * q + 1, by omega, by omega⟩
  refine ⟨8 * r, eventually_between _ le_two_pow_mul_self ?_⟩
  filter_upwards [tall, eventually_at_dimension hard, eventually_le_two_pow fun i => 2 * r * (i + 1)]
    with i tall ⟨T, hard, root⟩ large N above below
  obtain ⟨j, down, up⟩ : ∃ j, 2 * r * j ≤ 2 ^ i ∧ 2 ^ i < 2 * r * (j + 1) :=
    ⟨2 ^ i / (2 * r), Nat.mul_div_le .., Nat.lt_mul_div_succ _ (by omega)⟩
  have short : r * (i + j + 1) ≤ 2 ^ i := by linarith
  have one : 1 ≤ j := by have := Nat.lt_of_mul_lt_mul_left (large.trans_lt up); omega
  have next : 2 ^ (i + 1) ≤ 8 * r * j := by rw [pow_succ]; linarith [Nat.mul_le_mul_left r one]
  refine ⟨j, below.trans_le (pow_two (8 * r * j) ▸ Nat.mul_le_mul next next),
    tall N j _ T ((Nat.mul_le_mul_right _ hr₀.le).trans short) above le_rfl (root _ ?_) hard⟩
  rw [← pow_mul]
  refine Nat.pow_le_pow_right Nat.two_pos (le_trans ?_ ((Nat.mul_le_mul_right _ hq).trans short))
  exact (Nat.mul_le_mul_right q (show 2 * i + j ≤ 2 * (i + j + 1) by omega)).trans (le_of_eq (by ring))

theorem floor_two_rpow_sqrt_le {n k j : ℕ} (pos : 0 < k) (short : n ≤ 2 ^ (k * j) ^ 2) :
    ⌊(2 : ℝ) ^ (1 / k * Real.sqrt (Real.logb 2 n))⌋₊ ≤ 2 ^ j := by
  have bits := Real.logb_natCast_le_logb_natCast (b := 2) one_le_two short
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_two_pow, Nat.cast_pow, Nat.cast_mul] at bits
  have root := (Real.sqrt_le_sqrt bits).trans (Real.sqrt_sq (by positivity)).le
  refine Nat.floor_le_of_le ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.2 pos)]; linarith)

/-- **Lemma 9.18(c).** On a block of `n = poly(N)` bits, this gives `2 ^ (c √(lg n))` bits of security. -/
theorem subexponential_scale (C : ℕ) (pos : 0 < β) (low : ∀ᶠ K : ℕ in atTop, η K ≤ (K : ℝ) ^ (-β))
    (hard : DecisionLPN Subexponentially η) {b : ℕ → ℕ} (short : PolyBounded b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, HasScale C η N (2 ^ ⌊(2 : ℝ) ^ (c * Real.sqrt (Real.logb 2 (4 * b N)))⌋₊) := by
  obtain ⟨r, scales⟩ := tallest_scale C pos low hard
  obtain ⟨a, short⟩ := polyBounded_iff_eventually.1 ((PolyBounded.const 4).mul short)
  obtain ⟨k, hk⟩ : ∃ k, r * a < k := ⟨_, Nat.lt_add_one _⟩
  refine ⟨1 / k, one_div_pos.2 (Nat.cast_pos.2 (by omega)), ?_⟩
  filter_upwards [scales, short] with N ⟨j, root, scale⟩ short
  have block : 4 * b N ≤ 2 ^ (k * j) ^ 2 :=
    calc _ ≤ (2 ^ (r * j) ^ 2) ^ a := short.trans (Nat.pow_le_pow_left (Nat.lt_pow_of_log_lt one_lt_two root).le a)
      _ ≤ (2 ^ (r * j) ^ 2) ^ (a * a) := Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_mul_self a)
      _ = 2 ^ (r * a * j) ^ 2 := by rw [← pow_mul]; exact congrArg (2 ^ ·) (by ring)
      _ ≤ _ := Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_left (Nat.mul_le_mul_right j hk.le) 2)
  have bits := floor_two_rpow_sqrt_le (by omega) block
  rw [Nat.cast_mul, Nat.cast_ofNat] at bits
  exact scale.mono (Nat.two_pow_pos _) (Nat.pow_le_pow_right Nat.two_pos bits)

end SpnFromLpn
