import NoisyXor.Shallow.Encryption
import NoisyXor.Shallow.WeakPrf
import Shared.LinearAlgebra.GrowthTactic

/-! # The shallow cipher (Section 7)

A message bit is encrypted under many rows of a noisy lookup matrix, and the receiver corrects the rare errors by a
majority. The words have to be short, since decryption sums over all their values. So the errors are only polynomially
rare, with a small exponent. But a constant number of votes makes up for that, and the depth grows only with its logarithm.

Unlike the paper, we write decryption as one formula, which is both a circuit of quadratic layers and a branching program. -/

-- Keys are deeply nested tuples, so their instances of `Bits` are large.
set_option synthInstance.maxSize 4096

noncomputable section
namespace NoisyXor
open Complexity Cryptography Filter Shallow
open LpnObfuscation.Quoted (ShallowWeakPrf)

/-- **Lemma 7.2.** A matrix with `2 ^ a` lookups in a product and errors of probability `2 ^ -q` gives a shallow
generalized weak PRF. We use `L + 2` groups of `2 ^ (ρ + 1)` rows. -/
theorem NoisyMatrix.Secure.weakPrf {G : GateSet} {n l a ν H L L' q ρ b w d : ℕ} {δ : ℝ}
    {M : NoisyMatrix (4 * n + 3) l (2 ^ a) ν H} (secure : M.Secure G L' δ) (rare : δ ≤ 1 / 2 ^ q)
    (votes : 4 * n + 3 + 2 * 2 ^ ρ + 1 ≤ q * 2 ^ ρ) (groups : L + 2 ≤ 2 ^ b) (copies : ν ≤ 2 ^ b)
    (level : L + l + ρ + 3 ≤ L') (width : 2 * b + H + l + a + (ρ + 3) ^ 2 + 9 ≤ w) (depth : a + ρ + 3 ≤ d) :
    ShallowWeakPrf G n w d L := by
  have le {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right two_pos h
  have right := decrypts (g := L + 2) secure rare votes
  have hidden : Conceals G (2 ^ L) (1 / 2 ^ L' + 1 / 2 ^ L') (coins M (L + 2) (2 * 2 ^ ρ)) (ciphertext M) Prod.fst := by
    refine messages_hidden secure ?rows ?size
    case rows =>
      calc _ ≤ 2 ^ (L + 2) * (2 * 2 ^ ρ) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (L + ρ + 3) := by ring
        _ ≤ _ := le (by omega)
    case size =>
      calc _ ≤ 4 * 2 ^ L * (l + 1) := by nlinarith [Nat.two_pow_pos L, Nat.mul_le_mul_right l (Nat.two_pow_pos L)]
        _ ≤ 4 * 2 ^ L * 2 ^ l := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
        _ = 2 ^ (L + l + 2) := by ring
        _ ≤ _ := le (by omega)
  have shallow := formula_decrypt (l := l) (a := a) (H := H) groups copies (pow_succ' 2 ρ).ge
  have short := len_key_add_len_ciphertext (l := l) (a := a) (H := H) groups copies (pow_succ' 2 ρ).ge
  have square : ρ + 3 ≤ (ρ + 3) ^ 2 := Nat.le_self_pow two_ne_zero _
  refine weakPrf_of_cipher (key := Shallow.key M) (binEquiv _) (shallow.mono le_rfl (by omega))
    (le_trans (le_of_eq (by ring)) (le width)) (short.trans (le (by omega)))
    (IndistWith.mono (hidden.of_rarely_ne right) le_rfl ?_)
  have small : (1 / 2 ^ L' : ℝ) ≤ 1 / 2 ^ (L + 3) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  calc _ ≤ (1 / 2 ^ (L + 2) + (1 / 2 ^ (L + 3) + 1 / 2 ^ (L + 3)) : ℝ) := by linarith
    _ = _ := by simp only [pow_add]; field_simp; norm_num

/-- **(Shallow)** in Proposition 8.1, for tables with `2 ^ e * z` coordinates. The depth `W` is only linear in `e`. -/
theorem shallow_of_matrices (x : ℕ) : ∃ c, ∀ e W, c * (e + 1) ≤ W → ∀ G,
    Gives (NoisyMatrices G x (8 * 2 ^ e)) fun z => LpnObfuscation.Quoted.ShallowWeakPrf G (2 ^ e * z) (W * z) W := by
  refine ⟨8 * x + 8, fun e W hW G => ?_⟩
  -- The pointers have `z` bits, so a product has `K = 2 ^ a` lookups.
  obtain ⟨a, ha⟩ : ∃ a, a = x * (e + 3 + 1) := ⟨_, rfl⟩
  have depth : 2 * a + e + 8 ≤ W := by nlinarith [Nat.zero_le (x * e)]
  obtain ⟨F, hF⟩ : ∃ F, F = 4 * 2 ^ a := ⟨_, rfl⟩
  have large : 4 ≤ F := by have := Nat.two_pow_pos a; omega
  refine ⟨F, by omega, ?_⟩
  obtain ⟨y₀, grows⟩ := eventually_atTop.1
    (show ∀ᶠ y : ℕ in atTop, 12 * (2 ^ e * (F * (y + 1))) * 2 ^ a ≤ 2 ^ y by generalize 2 ^ e = U, 2 ^ a = K; growth)
  filter_upwards [eventually_ge_atTop ((y₀ + 3) * F), eventually_ge_atTop (a + (e + a + 5 + 3) ^ 2 + e + 9)]
    with z hy hz L hL matrices
  -- The words have `4 y` bits, so that `K` of them fit into `z` bits.
  have y_large : y₀ + 3 ≤ z / F := (Nat.le_div_iff_mul_le (by omega)).2 hy
  have y_le : F * (z / F) ≤ z := Nat.mul_div_le z F
  have y_gt : z < F * (z / F + 1) := Nat.lt_mul_div_succ z (by omega)
  generalize z / F = y at *
  have words : 4 * y ≤ z := (Nat.mul_le_mul_right y large).trans y_le
  have z_le : z ≤ 2 ^ e * z := Nat.le_mul_of_pos_left z (Nat.two_pow_pos e)
  have n_le : 2 ^ e * z ≤ 2 ^ e * (F * (y + 1)) := Nat.mul_le_mul_left _ y_gt.le
  have eight : 2 ^ (e + 3) = 8 * 2 ^ e := by ring
  have matrix := matrices z (by omega) (L + 2 * z) (le_trans (by omega) (Nat.mul_le_mul_right _ large))
    (e + 3) z (4 * (2 ^ e * z) + 3) (4 * y) eight.le le_rfl (by omega) (by rw [eight, mul_assoc]; omega)
    (by rw [mul_assoc]; omega) (by omega) (by rw [mul_assoc]; omega)
  rw [← ha] at matrix
  obtain ⟨M, secure⟩ := matrix
  -- There are so few copies that the error stays below `2 ^ (-2 y)`.
  have copies : (2 * (L + 2 * z) + (4 * (2 ^ e * z) + 3) + 3) * 2 ^ a ≤ 2 ^ (2 * y) :=
    calc _ ≤ 2 ^ y * (12 * (2 ^ e * z)) * 2 ^ a := Nat.mul_le_mul_right _ <| by
          have := Nat.le_mul_of_pos_left (2 ^ e * z) (Nat.two_pow_pos y)
          have := Nat.le_mul_of_pos_right (2 ^ y) (show 0 < 2 ^ e * z by omega)
          rw [mul_left_comm (2 ^ y)]; omega
      _ ≤ 2 ^ y * (12 * (2 ^ e * (F * (y + 1))) * 2 ^ a) := by rw [mul_assoc]; gcongr
      _ ≤ 2 ^ y * 2 ^ y := Nat.mul_le_mul_left _ (grows y (by omega))
      _ = _ := by ring
  have few := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans copies
  refine secure.weakPrf (q := 2 * y) (ρ := e + a + 5) (b := 2 * y) ?rare ?votes (by omega) few (by omega) ?width (by omega)
  case rare =>
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (Nat.mul_le_mul_right (2 ^ (2 * y)) copies).trans_eq (show _ = 2 ^ (4 * y) by ring)
  case votes =>
    rw [show 2 ^ (e + a + 5) = 8 * (2 ^ e * F) by rw [hF]; ring]
    nlinarith [Nat.mul_le_mul_left (2 ^ e * F) (show 3 ≤ y by omega), show 1 ≤ 2 ^ e * z by omega]
  case width =>
    have tables : 2 ^ a * (4 * y) = F * y := by rw [hF]; ring
    have := Nat.mul_le_mul_right z (show 4 ≤ W by omega)
    omega

end NoisyXor
