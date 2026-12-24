import PlainMinRank.Primitives.Hardness
import PlainMinRank.Cipher
import PlainMinRank.Cipher.Planted

/-!
# Planted systems and hinting circuits from any hard point with at most `n` matrices (Lemma 13.8)

The constructions are in `Cipher/Planted` and `Cipher`. This file chooses their sizes, and returns from tests to circuits.
-/

noncomputable section
namespace PlainMinRank
open Complexity Filter

variable {𝒞 : Circuits} {level : Growth} {x y μ γ : ℝ} {B : ℕ}

theorem unit_mul_pow_le (B c t : ℕ) : unit (B * c) t ^ c ≤ unit B t := by
  rw [unit, ← pow_mul, ← Nat.div_div_eq_div_mul]
  exact Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)

/-- The probability `2⁻ʳ` is negligible, for the rank `r = n ^ y` at any size from a small power of `t` on. -/
theorem Growth.small_at_rank (level : Growth) (hy : 0 < y) (hB : 0 < B) :
    ∀ᶠ b in level.budgets, ∀ n, unit B b.t ≤ n → 1 / 2 ^ power n y ≤ b.ε := by
  obtain ⟨c, hc⟩ := exists_nat_gt (1 / y)
  have pos : 0 < c := Nat.cast_pos.1 ((one_div_pos.2 hy).trans hc)
  rw [div_lt_iff₀ hy] at hc
  filter_upwards [level.small (Nat.mul_pos hB pos)] with b small n above
  refine (one_div_pow_le_one_div_pow_of_le one_le_two ?_).trans small
  exact (pow_one _).ge.trans <| (pow_le_power_pow (x := y) (n := c) (unit_pos _ _) (by push_cast; linarith)).trans <|
    Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 ((unit_mul_pow_le B c b.t).trans above)) hy.le)

/-- Lemma 13.4(a), against circuits. -/
theorem Tests.Near.hasPlantedSystem {l r t S : ℕ} {ε ε' : ℝ}
    (hard : (𝒞.tests (t ^ 4 * S)).Near ε (minRank (2 ^ (l - 1)) (2 ^ (l - 1)) (2 ^ (l - 1)) r) (unif _)) (pos : 0 < S)
    (below : 2 ^ (l - 1) ≤ t) (few : power (2 ^ l) μ + r + (2 ^ (l - 1) + 2 ^ (l - 1)) ≤ 2 ^ (l - 1) * 2 ^ (l - 1))
    (thin : (r + 2 : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ (μ - 1 - 2 * γ)) (loss : ε + 1 / 2 ^ r ≤ ε') : 𝒞.HasPlantedSystem μ γ l S ε' := by
  obtain ⟨P, near, solved⟩ := hard.exists_planted few
  refine ⟨P, (near.mono loss).indist (Nat.le_mul_of_pos_left _ (Nat.pow_pos ((Nat.two_pow_pos _).trans_le below))) ?_,
    fun H hH => (solved H hH).imp fun W h => ⟨h.1, h.2.1, le_trans (by exact_mod_cast h.2.2) (thin.trans_eq ?_)⟩⟩
  · simp only [len_fun, len_matrix, len_F2, Fintype.card_fin, mul_one]
    have square := Nat.mul_le_mul below below
    exact (Nat.mul_le_mul ((le_self_add.trans (le_self_add.trans few)).trans square) square).trans
      (le_trans (le_of_eq (by ring)) (Nat.le_mul_of_pos_right (t ^ 4) pos))
  · rw [mul_comm _ (l : ℝ), Real.rpow_natCast_mul two_pos.le, Nat.cast_pow, Nat.cast_ofNat]

/-- **Lemma 13.8, the planted systems.** -/
theorem HardAtPowersOfTwo.plantedSystems (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) (hx : x ≤ 1) (hy : 0 < y)
    (hμ : μ < 2) (hγ : 0 < γ) (rank : y < μ - 1 - 2 * γ) (hB : 0 < B) :
    ∀ᶠ b in level.budgets, ∀ l, Nat.log 2 b.t / B ≤ l → l ≤ Nat.log 2 b.t → 𝒞.HasPlantedSystem μ γ l b.S b.ε := by
  obtain ⟨n₀, sizes⟩ : ∃ n₀, ∀ n ≥ n₀, ⌈((2 * n : ℕ) : ℝ) ^ μ⌉₊ + ⌈(n : ℝ) ^ y⌉₊ + (n + n) ≤ n * n ∧
      (⌈(n : ℝ) ^ y⌉₊ + 2 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (μ - 1 - 2 * γ) := by
    have : 1 < μ := by linarith
    have : y < 1 := by linarith
    generalize μ - 1 - 2 * γ = κ at rank
    growth
  have pos : 0 < B * 2 := by omega
  refine Lossy.absorb 1 ?_
  filter_upwards [Lossy.enlarge 4 (hard.between hx pos), level.small_at_rank hy pos, Lossy.large_unit level.budgets pos n₀,
    Lossy.large_log level.budgets (B * 2), Lossy.large (f := level.budgets) 2, Lossy.pos (f := level.budgets)]
    with b hard small large large_log two positive l low high
  -- The instance has the side `2 ^ (l - 1)`.
  have one : 1 ≤ Nat.log 2 b.t / B / 2 := Nat.div_div_eq_div_mul _ _ _ ▸ Nat.div_pos large_log pos
  have above : unit (B * 2) b.t ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right two_pos (by rw [← Nat.div_div_eq_div_mul]; omega)
  have below : 2 ^ (l - 1) ≤ b.t := (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨few, thin⟩ := sizes _ (large.trans above)
  rw [← pow_succ', Nat.sub_add_cancel (by omega)] at few thin
  refine (hard _ above below).hasPlantedSystem positive.1 below few thin ?_
  rw [pow_one]
  linarith [small _ above, mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ b.t by exact_mod_cast two) positive.2.le]

/-- **Lemma 13.8, the hinting circuits,** with the paper's exponent `c = 8`. -/
theorem HardAtPowersOfTwo.hintingCircuits (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) (hx : x ≤ 1) (hy : y < 1)
    (hB : 0 < B) :
    ∀ᶠ b in level.budgets, ∃ M ≤ 2 ^ (Nat.log 2 b.t / B), 𝒞.HasHintingCircuits 8 M (Nat.log 2 b.t) b.S b.ε := by
  obtain ⟨h, hh, hints⟩ := hintsBelow_of_hardAt hx hy
  have pos := Nat.mul_pos hB hh
  -- An attacker has to read the circuit and its labels, which takes at most `t ^ 33` gates.
  have size : ∀ᶠ t : ℕ in atTop, 1 + 4 * ((2 * (t * t) ^ 8 + 1 + 3 * (t * t)) * (1 + t + (t * t) ^ 8)) ≤ t ^ 33 := by growth
  refine Lossy.absorb 3 ?_
  filter_upwards [Lossy.enlarge 33 (Circuits.eventually_regime.1 (hints _ (level.isRegime 𝒞 pos) (hard.hardAt pos))),
    Lossy.large_unit level.budgets pos 2, (Lossy.tendsto level.budgets).eventually size, Lossy.large (f := level.budgets) 1,
    Lossy.pos (f := level.budgets)] with b ⟨M, hM, square, hint⟩ large size one positive
  have two : 2 ≤ unit (B * h) b.t ^ h := large.trans (Nat.le_self_pow hh.ne' _)
  have small := unit_mul_pow_le B h b.t
  generalize unit (B * h) b.t ^ h = q at *
  have hq : q ≤ b.t := small.trans (unit_le B one)
  have inputs : 2 ≤ M := by by_contra! lt; interval_cases M <;> omega
  refine ⟨M, hM.trans small, inputs, fun k hk short => ?_⟩
  replace short : k ≤ b.t := short.trans (Nat.pow_log_le_self 2 (by omega))
  refine (hint k _ _ (by omega) ((Nat.le_div_iff_mul_le two_pos).2 ?_)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) positive.2.le)).hasHintingCircuit ?_
  · calc _ ≤ (M ^ 2) ^ 3 * k ^ 8 * M ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left square 3) (Nat.le_self_pow (by omega) k)) (two.trans square)
      _ = _ := by ring
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left hq 2) short
  · have labels := Nat.mul_le_mul (hM.trans hq) short
    have gates : (M * k) ^ 8 / 2 ≤ (b.t * b.t) ^ 8 := (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left labels 8)
    have : 1 + 4 * hintLength M ((M * k) ^ 8 / 2) k ≤ b.t ^ 33 :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))) 1) size
    linarith [Nat.mul_le_mul_right b.S this, Nat.le_mul_of_pos_right (hintLength M ((M * k) ^ 8 / 2) k) positive.1]

/-- The constants of Lemmas 13.4 and 13.8, for the rank exponent `y`. -/
def Constants.ofRank (ρ lam : ℕ) (pos : 0 < y) (lt : y < 1) : Constants :=
  ⟨ρ + 1, lam + 1, 8, (3 + y) / 2, (1 - y) / 8, by omega, by omega, by omega, by linarith, by linarith, by linarith⟩

end PlainMinRank
