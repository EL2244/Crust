import LpnToLwe.Generator.Definition
import LpnToLwe.SubsetSum.Binary
import LpnToLwe.SubsetSum.Pads
import Shared.LinearAlgebra.GrowthTactic
import LpnToLwe.Generator.FromOneWay
import LpnToLwe.LPN.Hardness

/-!
# The generator and the pads for Theorem 1.3

We fix the attacker's size `n ^ c` before we choose the parameters. Then seeds of `O(log n)` bits are long enough, so
the generator works in a constant number of words. The paper instead lets its parameters vary slowly with `n`.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Real

variable {ζ : ℝ}

/-- The number `b` of bits in a word, that is, in a symbol of a key or a cell of the tape. -/
def word (n : ℕ) : ℕ := Nat.log 2 (n ^ 3)

theorem word_bounds : ∀ᶠ n in atTop, n ≤ 2 ^ word n ∧ n ^ 2 ≤ 2 ^ word n ∧ 2 ^ word n ≤ n ^ 3 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have : n ^ 2 * 2 < 2 ^ word n * 2 :=
    (Nat.mul_le_mul_left _ hn).trans_lt (Nat.lt_pow_succ_log_self one_lt_two (n ^ 3))
  have := Nat.le_self_pow two_ne_zero n
  exact ⟨by omega, by omega, Nat.pow_log_le_self 2 (by positivity)⟩

theorem two_rpow_le_rpow {n k e : ℕ} (h : 2 ^ k ≤ n ^ e) (hζ : 0 ≤ ζ) : (2 : ℝ) ^ (k * ζ) ≤ (n : ℝ) ^ (e * ζ) := by
  rw [rpow_mul zero_le_two, rpow_mul n.cast_nonneg, rpow_natCast, rpow_natCast]
  exact rpow_le_rpow (by positivity) (by exact_mod_cast h) hζ

/-! ## The generator -/

/-- Any polynomial hardness is reached in a constant number of words of space, and in time `n ^ o(1)`. -/
theorem WeakLinearSpaceOneWay.goodLengths (h : WeakLinearSpaceOneWay) (A : ℕ) : ∃ K : ℕ, ∀ ζ : ℝ, 0 < ζ →
    ∀ᶠ n : ℕ in atTop, ∃ ℓ, GoodLength ℓ (word n * A : ℕ) (K * word n : ℕ) ⌈(n : ℝ) ^ ζ⌉₊ := by
  obtain ⟨a, β, o, ha, slow, oneWay⟩ := h
  -- The input has between `M` and `2 M` words.
  obtain ⟨M, hM⟩ := exists_nat_gt (A / a)
  have M0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  rw [div_lt_iff₀ ha] at hM
  refine ⟨⌈β⌉₊ * (2 * M), fun ζ hζ => ?_⟩
  have long : Tendsto (fun n => M * word n) atTop atTop := by have := Nat.cast_pos.1 M0; growth
  have fast := eventually_forall_ge_atTop.2 (slow.eventually_le_const (show 0 < ζ / (6 * M) by positivity))
  filter_upwards [long.eventually (Eventually.and oneWay fast), word_bounds]
    with n ⟨⟨ℓ, above, below, good⟩, fast⟩ ⟨_, _, short⟩
  replace fast := fast ℓ above
  replace above : (M * word n : ℝ) ≤ ℓ := by exact_mod_cast above
  replace below : (ℓ : ℝ) ≤ 2 * (M * word n) := by exact_mod_cast below
  refine ⟨ℓ, good.mono ?hardness ?space ?time⟩
  case hardness =>
    calc _ ≤ word n * (M * a) := by push_cast; gcongr
      _ = a * (M * word n) := by ring
      _ ≤ a * ℓ := by gcongr
  case space =>
    calc _ ≤ ⌈β⌉₊ * (2 * (M * word n) : ℝ) := mul_le_mul (Nat.le_ceil β) below ℓ.cast_nonneg (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  case time =>
    calc _ ≤ (2 : ℝ) ^ (word n * (ζ / 3)) := rpow_le_rpow_of_exponent_le one_le_two <|
          (mul_le_mul fast below ℓ.cast_nonneg (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ (n : ℝ) ^ ζ := (two_rpow_le_rpow short (by positivity)).trans_eq (congrArg _ (by push_cast; ring))
      _ ≤ _ := Nat.le_ceil _

/-- The one-way function gives a generator that runs in `B` words of space and in time `n ^ o(1)`. -/
theorem WeakLinearSpaceOneWay.generators (h : WeakLinearSpaceOneWay) {c : ℕ} (hc : 3 ≤ c) :
    ∃ B : ℕ, 0 < B ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 → ∀ᶠ n : ℕ in atTop,
      HasGenerator (n ^ c) (1 / (n : ℝ) ^ c) (n ^ c) (word n) (B * word n) ⌈(n : ℝ) ^ ζ⌉₊ := by
  obtain ⟨C, generator⟩ := generator_of_goodLength
  obtain ⟨K, lengths⟩ := h.goodLengths ((c + 2) * C)
  refine ⟨C * K + 1, by omega, fun ζ ζ0 ζ1 => ?_⟩
  obtain ⟨ξ, ξ0, rfl⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ζ = ξ * C + ξ := ⟨ζ / (C + 1), by positivity, by field_simp⟩
  have ξ1 : ξ < 1 := by linarith [show 0 ≤ ξ * C by positivity]
  have large : ∀ᶠ n : ℕ in atTop, K * word n ≤ ⌈(n : ℝ) ^ ξ⌉₊ ∧ ⌈(n : ℝ) ^ ξ⌉₊ ≤ n ∧
    2 * n + n ^ c + 2 ≤ n ^ (c + 2) ∧ (2 * ⌈(n : ℝ) ^ ξ⌉₊) ^ C ≤ ⌈(n : ℝ) ^ (ξ * C + ξ)⌉₊ := by growth
  filter_upwards [lengths ξ ξ0, large, word_bounds, eventually_gt_atTop 0]
    with n ⟨ℓ, good⟩ ⟨space, time, size, total⟩ ⟨long, _, short⟩ hn
  rw [← Nat.cast_pow]
  refine generator ℓ _ _ (n ^ c) (word n) _ good ?_ (short.trans (Nat.pow_le_pow_right hn hc)) _
    (by rw [← mul_assoc]; gcongr; omega) _ (le_trans (Nat.pow_le_pow_left (by omega) C) total)
  rw [rpow_natCast, pow_mul, pow_mul]
  exact_mod_cast Nat.pow_le_pow_left (le_trans (by omega) (Nat.pow_le_pow_left long (c + 2))) C

/-! ## The pads

The bound `J ≤ word n ^ 2` covers all polynomial moduli `2 ^ J`. -/

/-- **Lemma 18.4 (a).** LPN at every rate gives pads without noise that have `n²` rows and only `n ^ ζ` symbols. -/
theorem noiseless_pads (hard : LPNHardAtEveryRate) (ζ0 : 0 < ζ) (ζ1 : ζ < 1) (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ J ≤ word n ^ 2, ∀ d ≥ ⌈(n : ℝ) ^ ζ⌉₊, ∀ r ≤ n ^ 2,
      HasNoiselessPad (2 ^ J) (Fin r) (n ^ c) (1 / (n : ℝ) ^ c) d (word n) := by
  have square : Tendsto (fun n : ℕ => n ^ 2) atTop atTop := by growth
  have large : ∀ᶠ n : ℕ in atTop, ((n ^ 2 : ℕ) : ℝ) ^ (ζ / 8) ≤ ⌈(n : ℝ) ^ (ζ / 2)⌉₊ ∧ ⌈(n : ℝ) ^ (ζ / 2)⌉₊ ≤ n ∧
    word n ^ 2 * ⌈(n : ℝ) ^ (ζ / 2)⌉₊ ≤ ⌈(n : ℝ) ^ ζ⌉₊ ∧
    n ^ c + n ^ 2 * (n * n ^ 3 + 1) * (n ^ c + 4) ≤ (n ^ 2) ^ (c + 4) ∧
    (word n ^ 2 : ℕ) * (1 / ((n ^ 2 : ℕ) : ℝ) ^ (c + 4)) ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [square.eventually (binary_subsetSum_hard hard (δ := ζ / 8) (by linarith) (by linarith) (c + 4)),
    large, word_bounds] with n binary ⟨enough, few, symbols, size, small⟩ ⟨_, long, short⟩ J hJ d hd r hr
  generalize ⌈(n : ℝ) ^ (ζ / 2)⌉₊ = w at enough few symbols
  exact (HasNoiselessPad.of_subsetSum (binary w enough (Str (word n)) (by simpa using long) r hr)
    (le_trans (by gcongr) size) (le_trans (by gcongr) (symbols.trans hd))).le (le_trans (by gcongr) small)

/-- **Lemma 18.4 (b).** It also gives pads with any polynomial number of rows, in whose noise each entry is non-zero
with a probability well below `1 / n`. -/
theorem rare_pads (hard : LPNHardAtEveryRate) (ζ0 : 0 < ζ) (ζ1 : ζ < 1) (c : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ J ≤ word n ^ 2, ∀ d ≥ ⌈(n : ℝ) ^ ζ⌉₊,
      HasRarePads (2 ^ J) (n ^ c) (1 / (n : ℝ) ^ c) (n ^ c) d (word n) ((n : ℝ) ^ (-(4 / 3) : ℝ)) := by
  have rates : ∀ᶠ n : ℕ in atTop, ((n ^ 2 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) ≤ 1 ∧
    (word n ^ 2 : ℕ) * ((n ^ 2 : ℕ) : ℝ) ^ (-(3 / 4) : ℝ) ≤ (n : ℝ) ^ (-(4 / 3) : ℝ) ∧
    1 / (n : ℝ) ^ (c + 1) + (word n ^ 2 : ℕ) * (1 / (n : ℝ) ^ (c + 1)) ≤ 1 / (n : ℝ) ^ c := by growth
  filter_upwards [noiseless_pads hard ζ0 ζ1 (c + 1), rates, eventually_gt_atTop 0,
    (hard (3 / 4) (by norm_num) (by norm_num)).eventually one_pos (c + 1)] with n pads ⟨η1, rare, loss⟩ hn lpn J hJ d hd
  replace lpn := lpn (n ^ 2) (by rw [rpow_one]; exact Nat.cast_le.2 (Nat.le_self_pow two_ne_zero n))
  have size : n ^ c ≤ n ^ (c + 1) := Nat.pow_le_pow_right hn c.le_succ
  exact ((pads J hJ d hd _ le_rfl).hasRarePads lpn (by positivity) η1).mono size (le_trans (by gcongr) loss) size
    (le_trans (by gcongr) rare)

end LpnToLwe
