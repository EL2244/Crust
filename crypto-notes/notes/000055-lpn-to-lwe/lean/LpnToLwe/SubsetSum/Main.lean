import LpnToLwe.SubsetSum.Ingredients
import LpnToLwe.LPN.Hardness
import LpnToLwe.Reduction.Matrix
import LpnToLwe.Relation.Main
import LpnToLwe.Shares.Halving
import LpnToLwe.SubsetSum.Shares

/-!
# Sparse subset sum modulo a power of two

Proposition 18.3, in five steps. Each holds for every size `n ^ c` of the attacker and every small `ζ > 0`.

1. A garbled machine that runs the generator is a pseudorandom matrix with a relation among `n ^ ζ` of its columns
   (`sparse_relation`).
2. These columns are the shares of an instance without errors (`few_shares`).
3. The generator reduces the number of shares to 128, each of weight `n ^ ζ` (`constant_shares`).
4. With those, the record of a decryption is a sparse solution of a system with a uniform matrix (`sparse_system`).
5. Sorting its columns into lists gives subset sum (`subsetSum_hard`).

The constructions are in other files. Here we only choose their parameters.
-/

noncomputable section
namespace LpnToLwe
open Cryptography Filter Real

variable {ζ : ℝ}

/-- With `n ^ (1 / A)` shares and seeds of `B` words, halving costs a factor `n ^ O(log A / A)`. For a large constant
`A` this is below `n ^ ζ`. The numbers `t` and `x` are those of `HasInstance.halving`. -/
theorem exists_cheap_halving {B : ℕ} (hB : 0 < B) (ζ0 : 0 < ζ) : ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 / 4 ∧ ∀ᶠ n : ℕ in atTop,
    ∃ t x : ℕ, ⌈(n : ℝ) ^ ξ⌉₊ ≤ 2 ^ t ∧ 8 ≤ t ∧ B * word n ≤ t * x ∧ (2048 * x) ^ (18 * t) ≤ ⌈(n : ℝ) ^ ζ⌉₊ := by
  obtain ⟨A, hA, cheap⟩ : ∃ A : ℕ, 4 ≤ A ∧ (2048 * (B * A) : ℝ) ^ 18 ≤ (2 : ℝ) ^ (A * (ζ / 4)) :=
    Eventually.exists (f := atTop) (by growth)
  have A4 : (4 : ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨(A : ℝ)⁻¹, by positivity, by rw [one_div]; gcongr, ?_⟩
  filter_upwards [show ∀ᶠ n : ℕ in atTop, 8 * A ≤ word n by growth, eventually_ge_atTop (2 ^ A), word_bounds]
    with n words large ⟨long, _, short⟩
  obtain ⟨t, above, below⟩ : ∃ t, word n ≤ A * t ∧ A * t ≤ word n + A :=
    ⟨word n / A + 1, (Nat.lt_mul_div_succ _ (by omega)).le, Nat.add_le_add_right (Nat.mul_div_le _ _) A⟩
  refine ⟨t, B * A, ?_, Nat.le_of_mul_le_mul_left (c := A) (by omega) (by omega),
    (Nat.mul_le_mul_left B above).trans_eq (by ring), (Nat.cast_le (α := ℝ)).1 (le_trans ?_ (Nat.le_ceil _))⟩
  · rw [Nat.ceil_le, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity), rpow_natCast]
    exact_mod_cast long.trans ((Nat.pow_le_pow_right two_pos above).trans (pow_mul' 2 A t).le)
  · have : 2 ^ (A * t) ≤ n ^ 4 :=
      (Nat.pow_le_pow_right two_pos below).trans ((pow_add _ _ _).trans_le (Nat.mul_le_mul short large))
    calc _ ≤ ((2 : ℝ) ^ (A * (ζ / 4))) ^ t := by push_cast; rw [pow_mul]; gcongr
      _ = (2 : ℝ) ^ ((A * t : ℕ) * (ζ / 4)) := by
        rw [← rpow_natCast, ← rpow_mul zero_le_two]; exact congrArg _ (by push_cast; ring)
      _ ≤ _ := (two_rpow_le_rpow this (by positivity)).trans_eq (congrArg _ (by push_cast; ring))

variable (hard : LPNHardAtEveryRate) (oneWay : WeakLinearSpaceOneWay) (ζ0 : 0 < ζ)
include hard oneWay ζ0

/-- **Proposition 18.5.** There is a pseudorandom pair `(G, z)` in which, half the time, `z` is a sum of `n ^ ζ` columns
of `G`. -/
theorem sparse_relation (ζ1 : ζ ≤ 1 / 4) (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ J ≤ word n ^ 2,
    HasRelation (2 ^ J) (Fin (5 * n)) (n ^ c) (1 / (n : ℝ) ^ c) (n ^ 19) ⌈(n : ℝ) ^ ζ⌉₊ (1 / 2) := by
  obtain ⟨B, hB, generators⟩ := oneWay.generators (c := c + 21) (by omega)
  -- The time of the generator and the number of symbols in a key are about `X = n ^ ξ`.
  obtain ⟨E, hE⟩ : ∃ E, E = 21 + 21 * B := ⟨_, rfl⟩
  obtain ⟨ξ, ξ0, hξ⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ξ * E + ξ = ζ := ⟨ζ / (E + 1), by positivity, by field_simp⟩
  have ξ1 : ξ < 1 := by linarith [show 0 ≤ ξ * E by positivity]
  have sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ word n ∧ (B + 1) * word n + 1 ≤ ⌈(n : ℝ) ^ ξ⌉₊ ∧
    (4 * ⌈(n : ℝ) ^ ξ⌉₊) ^ E ≤ ⌈(n : ℝ) ^ ζ⌉₊ ∧ ⌈(n : ℝ) ^ ζ⌉₊ ≤ n ∧ 5 * n * n ^ 19 ≤ n ^ (c + 21) := by growth
  have rates : ∀ᶠ n : ℕ in atTop, (5 * n : ℕ) * ⌈(n : ℝ) ^ ζ⌉₊ * (n : ℝ) ^ (-(4 / 3) : ℝ) ≤ 1 / 2 ∧
    (n ^ 19 : ℕ) * (1 / (n : ℝ) ^ (c + 21)) ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [generators ξ ξ0 ξ1, rare_pads hard ξ0 ξ1 (c + 21), sizes, rates, word_bounds, eventually_gt_atTop 0]
    with n generator pads ⟨hb, space, total, few, samples⟩ ⟨silent, loss⟩ ⟨_, _, short⟩ hn J hJ
  generalize ⌈(n : ℝ) ^ ξ⌉₊ = X at generator pads space total
  have odd : IsUnit ((2 * X + 1 : ℕ) : ZMod (2 ^ J)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (.pow_right J (by simp [Nat.Coprime]))
  have selected : (B * word n + X + (2 * X + 1) + word n) ^ 21 * (2 * X + 1) ^ (21 * B) ≤ ⌈(n : ℝ) ^ ζ⌉₊ :=
    le_trans (by rw [Nat.succ_mul] at space; rw [hE, pow_add]; gcongr <;> omega) total
  have columns : (B * word n + X + (2 * X + 1) + word n) ^ 21 * (2 ^ word n) ^ 6 ≤ n ^ 19 :=
    (Nat.mul_le_mul (((Nat.le_mul_of_pos_right _ (by positivity)).trans selected).trans few)
      (Nat.pow_le_pow_left short 6)).trans_eq (by ring)
  have relation := hasRelation (Fin (5 * n)) (L := n ^ 19) (W := ⌈(n : ℝ) ^ ζ⌉₊)
    ((pads J hJ (2 * X + 1) (by omega)).mono le_rfl le_rfl (by rwa [Fintype.card_fin]) le_rfl)
    (fun κ _ h => generator κ (h.trans (Nat.pow_le_pow_right hn (by omega)))) odd (by omega) hb (by positivity)
    (by positivity) columns (by rwa [Nat.mul_div_cancel _ hb])
  exact relation.mono (Nat.pow_le_pow_right hn (by omega)) loss (by rwa [Fintype.card_fin])

/-- **Lemma 18.6.** There is an instance without errors that has `n ^ ζ` shares, each of them one column. -/
theorem few_shares (ζ1 : ζ ≤ 1 / 4) (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ J ≤ word n ^ 2,
    HasInstance (2 ^ J) (Fin (2 * n)) (n ^ c) (1 / (n : ℝ) ^ c) ⌈(n : ℝ) ^ ζ⌉₊ 1 (n ^ 19) 0 1 := by
  have large : ∀ᶠ n : ℕ in atTop, 2 * n ^ c + 1 ≤ n ^ (2 * c + 1) ∧
    48 * (1 / (n : ℝ) ^ (2 * c + 1) + 1 / 2 ^ n) ≤ (1 / (n : ℝ) ^ c) ^ 2 := by growth
  filter_upwards [sparse_relation hard oneWay ζ0 ζ1 (2 * c + 1), large, eventually_gt_atTop 0]
    with n relation ⟨size, loss⟩ hn J hJ
  have spare : (2 : ℝ) ^ (2 * (2 * n)) / 2 ^ (5 * n) = 1 / 2 ^ n := by field_simp; ring
  exact ((relation J hJ).mono size le_rfl le_rfl).hasInstance (Nat.pow_pos hn) (by positivity)
    (by rwa [Fintype.card_fin, Fintype.card_fin, spare])

/-- Halving (Proposition 15.5) turns this into an instance with 128 shares of weight `n ^ ζ`. -/
theorem constant_shares (ζ1 : ζ < 1) {c : ℕ} (hc : 3 ≤ c) : ∀ᶠ n : ℕ in atTop, ∀ J ≤ word n ^ 2,
    HasInstance (2 ^ J) (Fin (2 * n)) (n ^ c) (1 / (n : ℝ) ^ c) 128 1 (n ^ 23) 0 ⌈(n : ℝ) ^ ζ⌉₊ := by
  obtain ⟨B, hB, generators⟩ := oneWay.generators hc
  obtain ⟨ξ, ξ0, ξ1, cheap⟩ := exists_cheap_halving hB (half_pos ζ0)
  have sizes : ∀ᶠ n : ℕ in atTop, 16 ≤ word n ∧ ⌈(n : ℝ) ^ ζ⌉₊ ≤ n ∧ 2 * n ≤ n ^ 2 ∧
    (⌈(n : ℝ) ^ (ζ / 32)⌉₊ + 1) ^ 7 * ⌈(n : ℝ) ^ (ζ / 2)⌉₊ * ⌈(n : ℝ) ^ (ζ / 32)⌉₊ ≤ ⌈(n : ℝ) ^ ζ⌉₊ := by growth
  filter_upwards [few_shares hard oneWay ξ0 ξ1 c, generators (ζ / 32) (by linarith) (by linarith),
    noiseless_pads hard (ζ := ζ / 32) (by linarith) (by linarith) c, cheap, sizes, word_bounds, eventually_gt_atTop 0]
    with n base generator pads ⟨t, x, shares, ht, space, factor⟩ ⟨long, few, rows, total⟩ ⟨_, _, short⟩ hn J hJ
  have words : word n ≤ B * word n := Nat.le_mul_of_pos_left _ hB
  have halved := (base J hJ).halving (pads J hJ _ le_rfl _ rows).hasPad generator (by positivity) le_rfl le_rfl
    (Nat.pow_pos hn) le_rfl (Nat.ceil_pos.2 (by positivity)) words (long.trans words) shares ht space
    (Nat.mul_le_mul_left _ factor) ((total.trans few).trans (Nat.le_self_pow (by omega) n))
  refine halved.mono (by positivity) le_rfl ?_ (by simp) (by rw [mul_one]; exact_mod_cast total)
  simp only [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (total.trans few) short)).trans_eq (by ring)

/-- The reduction (Proposition 15.6) then gives a hard system without errors whose secret has weight `n ^ ζ`. -/
theorem sparse_system (ζ1 : ζ < 1) {c : ℕ} (hc : 27 ≤ c) : ∀ᶠ n : ℕ in atTop, ∀ J, 2 ^ J ≤ n ^ c →
    HasHardSystem (2 ^ J) (Fin (2 * n)) (n ^ c) (1 / (n : ℝ) ^ c) (n ^ 27) 0 ⌈(n : ℝ) ^ ζ⌉₊ := by
  -- The LPN secret, the keys and the weight of the shares all have the size `k = n ^ ξ`.
  obtain ⟨ξ, rfl⟩ : ∃ ξ, ζ = 107 * ξ := ⟨ζ / 107, by ring⟩
  have ⟨ξ0, ξ1⟩ : 0 < ξ ∧ ξ < 1 := by constructor <;> linarith
  have sizes : ∀ᶠ n : ℕ in atTop, 128 ≤ ⌈(n : ℝ) ^ ξ⌉₊ ∧ c ≤ word n ∧ word n ≤ ⌈(n : ℝ) ^ ξ⌉₊ ∧ 2 * n ≤ n ^ 2 ∧
    ⌈(n : ℝ) ^ ξ⌉₊ ^ 105 ≤ n ∧ ⌈(n : ℝ) ^ ξ⌉₊ ^ 106 ≤ ⌈(n : ℝ) ^ (107 * ξ)⌉₊ := by growth
  have rates : ∀ᶠ n : ℕ in atTop, (⌈(n : ℝ) ^ ξ⌉₊ : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 16 ∧
    (1 / 2 : ℝ) ^ ⌈(n : ℝ) ^ ξ⌉₊ ≤ 1 / (n : ℝ) ^ (c * 6) ∧
    (n ^ c : ℕ) * (1 / (n : ℝ) ^ (c * 6)) ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [constant_shares hard oneWay ξ0 ξ1 (c := c * 6) (by omega), noiseless_pads hard ξ0 ξ1 (c * 6),
    (hard (1 / 2) (by norm_num) (by norm_num)).eventually ξ0 (c * 6), sizes, rates, word_bounds, eventually_gt_atTop 0]
    with n shares pads lpn ⟨hk, hw, hb, rows, small, light⟩ ⟨rate, decrypts, loss⟩ ⟨long, _, short⟩ hn J hQ
  have power {i j : ℕ} (h : i ≤ j) : n ^ i ≤ n ^ j := Nat.pow_le_pow_right hn h
  have hJ : J ≤ word n ^ 2 := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc _ ≤ (2 ^ word n) ^ c := hQ.trans (Nat.pow_le_pow_left long c)
      _ ≤ _ := by rw [sq, pow_mul]; exact Nat.pow_le_pow_right (by positivity) hw
  replace lpn := (lpn _ (Nat.le_ceil _)).fewer (power (i := c) (by omega))
  generalize ⌈(n : ℝ) ^ ξ⌉₊ = k at *
  have length : k ^ 104 * k * 2 ^ word n * n ^ 23 ≤ n ^ 27 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul small short)).trans_eq (by ring)
  rw [Nat.pow_mul] at shares pads lpn
  have system := hasHardSystem lpn (pads J hJ k le_rfl _ rows).hasPad (shares J hJ) (by positivity) rate hk decrypts
    (by omega) hb (Nat.pow_pos hn) (by norm_cast; omega) le_rfl le_rfl
    ((Fintype.card_fin _).trans_le (rows.trans (power (by omega)))) hQ (length.trans (power hc))
  exact system.mono loss length (by simp) (by rw [← Nat.cast_mul]; exact Nat.cast_le.2 light)

/-- **Proposition 18.3.** Subset sum modulo `2 ^ J` is hard with `n` rows and `n ^ ζ` lists of a fixed polynomial
length. The companion paper (note 000056) can start from any exponent, so we are content with 28 where the paper has 11. -/
theorem subsetSum_hard (ζ1 : ζ < 1) (c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ J, 2 ^ J ≤ n ^ c →
    ∀ (V : Type) [AddCommGroup V] [Fintype V], n ^ 28 ≤ Fintype.card V →
      subsetSum (Fin n → ZMod (2 ^ J)) (Fin ⌈(n : ℝ) ^ ζ⌉₊) V ≋[n ^ c, 1 / (n : ℝ) ^ c] unif _ := by
  have large : ∀ᶠ n : ℕ in atTop, 2 * n ^ c + 1 ≤ n ^ (2 * c + 27) ∧ 2 * ⌈(n : ℝ) ^ (ζ / 3)⌉₊ ^ 2 ≤ ⌈(n : ℝ) ^ ζ⌉₊ ∧
    n ^ 27 < n ^ 28 ∧ 6 * (1 / (n : ℝ) ^ (2 * c + 27)) ≤ (1 / (n : ℝ) ^ c) ^ 2 := by growth
  filter_upwards [sparse_system hard oneWay (ζ := ζ / 3) (by linarith) (by linarith) (c := 2 * c + 27) (by omega),
    large, eventually_gt_atTop 0] with n system ⟨size, lists, longer, loss⟩ hn J hQ V _ _ long
  have : NeZero ⌈(n : ℝ) ^ ζ⌉₊ := .of_pos (Nat.ceil_pos.2 (by positivity))
  exact (system J (hQ.trans (Nat.pow_le_pow_right hn (by omega)))).subsetSum size (by simp) (by simpa using lists)
    (longer.trans_le long) (by positivity) loss

end LpnToLwe
