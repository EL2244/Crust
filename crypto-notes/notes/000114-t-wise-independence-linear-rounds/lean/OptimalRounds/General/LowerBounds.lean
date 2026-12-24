import OptimalRounds.General.Queries
import Shared.LinearAlgebra.Binomial

/-!
# About `t` rounds are necessary (Proposition 7.5)

On `t` given inputs, a cipher has at most as many tuples of outputs as it has keys. There are nearly `N ^ t` tuples of
distinct outputs, and `r` rounds have only `N ^ (r + 1)` keys.
-/

noncomputable section
namespace OptimalRounds
open Equiv Finset Function AESIndependence

variable {V K : Type} [Fintype V] [Finite K] [Nonempty K] {e : K → V → V} {n t r k : ℕ} {ε s : ℝ}

theorem exists_injective (ht : t ≤ Fintype.card V) : ∃ x : Fin t → V, Injective x :=
  (Embedding.nonempty_of_card_le ((Fintype.card_fin t).trans_le ht)).elim fun x => ⟨x, x.injective⟩

/-- If every tuple of distinct outputs can occur, then the keys give at least that many different maps. -/
theorem descFactorial_le_card (ht : t ≤ Fintype.card V) (hε : ε < 1) (h : SeparationAtMost (law e) t ε)
    (maps : Finset (V → V)) (covers : ∀ key, e key ∈ maps) : (Fintype.card V).descFactorial t ≤ #maps := by
  classical
  obtain ⟨x, hx⟩ := exists_injective ht
  rw [← card_injective]
  refine (card_le_card fun y hy => ?_).trans (card_image_le (s := maps) (f := (· ∘ x)))
  have occurs : 0 < sends (law e) x y :=
    (mul_pos (sub_pos.2 hε) (p₀_pos ht)).trans_le (separationAtMost_iff.1 h x y hx (mem_filter.1 hy).2)
  rw [sends, pr_law] at occurs
  obtain ⟨key, sent⟩ := Law.exists_of_pr_pos _ occurs
  exact mem_image.2 ⟨e key, covers key, funext sent⟩

theorem descFactorial_le_keys (ht : t ≤ Fintype.card V) (hε : ε < 1) (h : SeparationAtMost (law e) t ε) :
    (Fintype.card V).descFactorial t ≤ Nat.card K := by
  classical
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact (descFactorial_le_card ht hε h (univ.image e) fun key => mem_image_of_mem e (mem_univ key)).trans card_image_le

/-- `1 / p₀ ≥ (N / e) ^ t`. -/
theorem div_exp_pow_le_descFactorial {N : ℕ} (pos : 0 < t) (ht : t ≤ N) :
    (N / Real.exp 1) ^ t ≤ (N.descFactorial t : ℝ) :=
  calc (N / Real.exp 1 : ℝ) ^ t
    _ = (t / Real.exp 1) ^ t * (N / t) ^ t := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ t.factorial * N.choose t :=
      mul_le_mul (Nat.div_exp_one_pow_le_factorial t) (Nat.div_pow_le_choose ht) (by positivity) (by positivity)
    _ = N.descFactorial t := by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- `lg (1 / p₀) ≥ (n - 1.45) t`. -/
theorem bits_ge (pos : 0 < t) (ht : t ≤ 2 ^ n) (count : (2 ^ n).descFactorial t ≤ 2 ^ k) :
    (n - 1.45) * t ≤ (k : ℝ) := by
  have logs := Real.log_le_log (by positivity) ((div_exp_pow_le_descFactorial pos ht).trans (Nat.cast_le.2 count))
  push_cast at logs
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp] at logs
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  have lg_e : 1 ≤ 1.45 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left lg_e (Nat.cast_nonneg (α := ℝ) t)]

/-- The key must have nearly as many bits as the `t` outputs. -/
theorem key_bits_ge (card : Fintype.card V = 2 ^ n) (pos : 0 < t) (ht : t ≤ 2 ^ n) (hε : ε < 1)
    (h : SeparationAtMost (law e) t ε) (keys : Nat.card K ≤ 2 ^ k) : (n - 1.45) * t ≤ (k : ℝ) :=
  bits_ge pos ht (card ▸ (descFactorial_le_keys (card ▸ ht) hε h).trans keys)

/-- Against a uniform permutation, an attacker can test whether the outputs are those of some key. -/
theorem one_sub_le_keys_mul_p₀ (ht : t ≤ Fintype.card V) (h : StatisticallyClose (law e) t ε) :
    1 - ε ≤ Nat.card K * p₀ V t := by
  let _ := Fintype.ofFinite K
  obtain ⟨x, hx⟩ := exists_injective ht
  have close := (abs_le.1 (h x hx fun y => ∃ key, y = e key ∘ x)).2
  have real : (((law e).map (· ∘ x)).pr fun y => ∃ key, y = e key ∘ x) = 1 := by
    rw [Law.pr_map, pr_law]
    exact Law.pr_eq_one _ fun key => ⟨key, rfl⟩
  have ideal : (((uniformPermutation V).map (· ∘ x)).pr fun y => ∃ key, y = e key ∘ x) ≤ Fintype.card K * p₀ V t := by
    refine Law.pr_exists_le_card_mul_const _ fun key => ?_
    rw [← Law.mass_def, ← sends_eq_mass]
    by_cases hy : Injective (e key ∘ x)
    · rw [sends_uniform hx hy]
    · exact ((isRandomPerm_law Equiv.bijective).sends_eq_zero (by tauto)).trans_le p₀_nonneg
  rw [Nat.card_eq_fintype_card]
  linarith

variable [AddCommGroup V] {π : ℕ → Perm V}

/-- **Proposition 7.5(a).** -/
theorem rounds_ge_inputs (card : Fintype.card V = 2 ^ n) (two_le : 2 ≤ t) (ht : t ≤ 2 ^ n) (hε : ε < 1)
    (h : SeparationAtMost (withRandomKeys π r) t ε) : (1 - 1.45 / n) * t ≤ (r + 1 : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; omega))
  have bits := key_bits_ge (k := n * (r + 1)) card (by omega) ht hε h
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, card, pow_mul])
  rw [one_sub_div hn.ne', div_mul_eq_mul_div, div_le_iff₀' hn]
  exact bits.trans_eq (by push_cast; rfl)

/-- For statistical distance one half, the count is off by at most one bit. -/
theorem rounds_ge_inputs_of_statistical (card : Fintype.card V = 2 ^ n) (two_le : 2 ≤ t) (ht : t ≤ 2 ^ n)
    (h : StatisticallyClose (withRandomKeys π r) t (1 / 2)) : (1 - 1.45 / n) * t ≤ (r + 1 + 1 / n : ℝ) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; omega))
  have few : t ≤ Fintype.card V := card ▸ ht
  have keys := one_sub_le_keys_mul_p₀ few h
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, p₀, mul_one_div,
    le_div_iff₀ (descFactorial_pos few), card, ← pow_mul] at keys
  have bits := bits_ge (k := n * (r + 1) + 1) (by omega) ht <| (Nat.cast_le (α := ℝ)).1 <| by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  rw [one_sub_div hn.ne', div_mul_eq_mul_div, div_le_iff₀' hn]
  exact bits.trans_eq (by push_cast; field_simp)

/-- **Proposition 7.5(b).** A probability is a multiple of `N ^ (-(r + 1))`, and `p₀` is not. -/
theorem rounds_ge_precision (card : Fintype.card V = 2 ^ n) (two_le : 2 ≤ t) (ht : t + 2 ≤ 2 ^ n)
    (h : PointwiseClose (withRandomKeys π r) t (2 ^ (-s))) : s / n ≤ r := by
  classical
  have few : t ≤ Fintype.card V := by omega
  obtain ⟨x, hx⟩ := exists_injective few
  set N := Fintype.card V
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨hits, hhits⟩ : ∃ hits : ℕ, sends (withRandomKeys π r) x x = hits / (N : ℝ) ^ (r + 1) := by
    rw [sends, withRandomKeys, pr_law, pr_unif, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ : ∃ rest, N.descFactorial t = rest * (N - 1) * N :=
    ⟨(N - 2).descFactorial (t - 2), by rw [← Nat.descFactorial_mul_descFactorial two_le]; simp [mul_assoc]⟩
  have differ : hits * (rest * (N - 1)) ≠ N ^ r := fun same => by
    have coprime : (N - 1).Coprime (N - 1 + 1) := Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    rw [Nat.sub_add_cancel (by omega)] at coprime
    have := (coprime.pow_right r).eq_one_of_dvd ⟨hits * rest, by rw [← same]; ring⟩
    omega
  generalize rest * (N - 1) = q at hrest differ
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_mul_pos_right (hrest ▸ Nat.descFactorial_pos.2 few))
  have gap : (1 : ℝ) ≤ |hits * q - (N : ℝ) ^ r| := by
    exact_mod_cast Int.one_le_abs (z := (hits * q : ℕ) - (N ^ r : ℕ)) (sub_ne_zero.2 (Int.natCast_inj.not.2 differ))
  have close := pointwiseClose_iff.1 h x x hx hx
  have error : sends (withRandomKeys π r) x x - p₀ V t = (hits * q - (N : ℝ) ^ r) / N ^ r * p₀ V t := by
    rw [hhits, p₀, hrest, Nat.cast_mul, pow_succ]
    field_simp
  rw [error, abs_mul, abs_div, abs_of_pos (p₀_pos few), abs_of_pos (pow_pos hN r),
    mul_le_mul_iff_of_pos_right (p₀_pos few), div_le_iff₀ (pow_pos hN r)] at close
  have powers : (2 : ℝ) ^ (0 : ℝ) ≤ 2 ^ (-s + (n * r : ℕ)) := by
    rw [Real.rpow_zero, Real.rpow_add two_pos, Real.rpow_natCast, pow_mul]
    exact (gap.trans close).trans_eq (by rw [card, Nat.cast_pow, Nat.cast_ofNat])
  rw [Real.rpow_le_rpow_left_iff one_lt_two, Nat.cast_mul] at powers
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith)

/-- **Remark 11.3.** For `t ≤ √N`, fewer than `t - 1` rounds do not even resist `t` queries that are fixed in
advance. -/
theorem rounds_ge_queries (ht : t ^ 2 ≤ Fintype.card V) (h : StatisticallyClose (withRandomKeys π r) t (1 / 2)) :
    t ≤ r + 1 := by
  by_contra! fewer
  have few : t ≤ Fintype.card V := (Nat.le_self_pow two_ne_zero t).trans ht
  have keys := one_sub_le_keys_mul_p₀ few h
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, p₀, mul_one_div,
    le_div_iff₀ (descFactorial_pos few)] at keys
  have birthday := Nat.one_sub_le_descFactorial_div_pow (Fintype.card_pos (α := V)) t
  generalize Fintype.card V = N at *
  have two_le : (2 : ℝ) ≤ t := by exact_mod_cast (by omega : 2 ≤ t)
  have square : (t : ℝ) ^ 2 ≤ N := by exact_mod_cast ht
  have four_le : (4 : ℝ) ≤ N := by nlinarith
  have pairs : (t * (t - 1) / (2 * N) : ℝ) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; nlinarith
  have most : 1 / 2 < (N.descFactorial t / N ^ t : ℝ) := by linarith
  rw [lt_div_iff₀ (pow_pos (by linarith) t)] at most
  have more : (N : ℝ) ^ (r + 1) * 4 ≤ N ^ t :=
    calc (N : ℝ) ^ (r + 1) * 4 ≤ N ^ (r + 1) * N := by gcongr
      _ ≤ N ^ t := pow_succ (N : ℝ) (r + 1) ▸ pow_le_pow_right₀ (by linarith) fewer
  linarith

end OptimalRounds
