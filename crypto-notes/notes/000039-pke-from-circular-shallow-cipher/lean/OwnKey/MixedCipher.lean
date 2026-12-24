import OwnKey.Background.Lengths
import OwnKey.MixedCipher.Consequences
import OwnKey.MixedCipher.OneWay
import OwnKey.MixedCipher.Reduction

/-! # The mixed cipher (Sections 4 and 9)

From key recovery to a scheme that can encrypt the bits of its own key:

* `Gate`: the carry of the addition gives an AND gate on labels, at the price of four known plaintexts.
* `KnownPairs`, `Garbling`: so known plaintexts let us run any circuit on labels, if k' is small.
* `Construction`, `Reduction`: running a pseudorandom function on labels imitates the encryptions of zero of a scheme
  that looks like LPN, under a key that contains k. Hence that key is hard to find.
* `SearchToDecision`: such a scheme is then affine-KDM secure.
* `OneWay`: the pseudorandom function needs no further assumption.

From pseudorandomness to hard key recovery and to a shallow pseudorandom function: `Amplification` and `Consequences`.

Those files work at one block length. This one puts them together and lets the length grow. -/

noncomputable section
namespace OwnKey
open Complexity Cryptography Filter

/-! ## Hard key recovery gives affine-KDM security -/

/-- **Theorem 1.3 at one block length.** -/
theorem kdm_at_one_length : ∃ c > 0, ∃ d, ∀ {n T Z : ℕ} {P : Equiv.Perm (Str n)}, HasSize P T → T ^ d ≤ Z →
    KeyRecoveryIsHard P (Z ^ c) → ∃ S : SecretKeyScheme (T ^ d), S.AffineKDMSecure Z := by
  obtain ⟨a, a_pos, e, e_pos, function⟩ := weakPRF_from_key_recovery
  obtain ⟨b, b_pos, secure⟩ := Construction.scheme_is_secure
  refine ⟨b * a, by positivity, e * 20, fun {n T Z P} size large hard => ?_⟩
  rw [pow_mul] at large hard ⊢
  replace large : T ^ e ≤ Z := (Nat.le_self_pow (by omega) _).trans large
  have grows : Z ≤ Z ^ b := Nat.le_self_pow b_pos.ne' Z
  -- Take the weak pseudorandom function that the cipher gives, and build the scheme on it.
  obtain ⟨_, _, f, short_seed, short_points, f_size, prf⟩ := function size (large.trans grows) hard
  obtain ⟨C⟩ := Construction.nonempty (size.mono (Nat.le_self_pow e_pos.ne' T)) short_seed short_points f_size
  exact ⟨C.scheme, secure C large prf (hard.mono (by linarith [C.size.two_le]) (Nat.le_self_pow a_pos.ne' _))⟩

/-- **Theorem 1.3.** -/
theorem kdm_from_key_recovery : Statements.KDMFromKeyRecovery := by
  intro N P c Z superpolynomial size hard
  obtain ⟨a, a_pos, d, one_length⟩ := kdm_at_one_length
  refine ⟨(c + 1) * d, (a : ℝ)⁻¹, by positivity, ?_⟩
  filter_upwards [size, hard, N.eventually (superpolynomial ((c + 1) * d * a)), N.eventually (eventually_ge_atTop 2)]
    with n ⟨forward, backward⟩ hard large two_le
  have le_root (x : ℕ) : x ≤ ⌊(Z n : ℝ) ^ (a : ℝ)⁻¹⌋₊ ↔ x ^ a ≤ Z n := by
    rw [Nat.le_floor_iff (by positivity), Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have le_succ : n ^ c ≤ n ^ (c + 1) := Nat.pow_le_pow_right (by omega) c.le_succ
  have length_le : n ≤ n ^ (c + 1) := Nat.le_self_pow c.succ_ne_zero n
  rw [pow_mul, ← le_root, pow_mul] at large
  rw [pow_mul]
  exact one_length ⟨two_le.trans length_le, length_le, forward.mono le_succ, backward.mono le_succ⟩ large
    (hard.mono (Nat.pow_pos (lt_of_lt_of_le (by positivity) large)) ((le_root _).1 le_rfl))

/-! ## A pseudorandom mixed cipher meets the hypotheses of Corollary 9.5 -/

variable {N : BlockLengths} {P : (n : ℕ) → Str n → Str n} {c : ℕ} {s : ℝ}

/-- The advantage 1/3 can be lowered to the inverse of a subexponential size. -/
theorem ciphertexts_look_random (pos : 0 < s)
    (secure : ∀ᶠ n in N.large, MixedCipherIsPseudorandom (P n) (subexponential s n)) :
    ∃ s' > 0, ∀ᶠ n in N.large, CiphertextsLookRandom (P n) (subexponential s' n) := by
  obtain ⟨s', s'_pos, lt⟩ := exists_between (lt_min pos one_pos)
  obtain ⟨lt_s, lt_one⟩ := lt_min_iff.1 lt
  have room : ∀ᶠ n in atTop, 2 ≤ subexponential s' n ∧ n ≤ subexponential s' n ∧
      subexponential s' n ^ 32 ≤ subexponential s n ∧ subexponential s' n ^ 18 ≤ 2 ^ n := by growth
  refine ⟨s', s'_pos, ?_⟩
  filter_upwards [secure, N.eventually room] with n secure ⟨two_le, length_le, small, below_birthday⟩
  exact secure.ciphertextsLookRandom two_le length_le small below_birthday

/-- The low bit of the cipher is a shallow pseudorandom function. -/
theorem low_bit_is_pseudorandom (pos : 0 < s)
    (random : ∀ᶠ n in N.large, CiphertextsLookRandom (P n) (subexponential s n))
    (shallow : ∀ᶠ n in N.large, ∀ pos : 0 < n, HasDepth (fun x => P n x ⟨0, pos⟩) (c * n.log2)) :
    ShallowPseudorandomFunctionExists := by
  have room : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ n.log2 ∧ 3 ≤ subexponential s n ∧
      2 * subexponential (s / 2) n + 1 ≤ subexponential s n := by growth
  refine ⟨N, c + 2, s / 2, half_pos pos, ?_⟩
  filter_upwards [random, shallow, N.eventually room] with n random shallow ⟨n_pos, log_pos, three_le, small⟩
  refine ⟨_, fun f member => ?_, Indist.mono (random.bit small ⟨0, n_pos⟩) le_rfl (by gcongr; exact_mod_cast three_le)⟩
  obtain ⟨key, rfl⟩ := mem_support_law.1 member
  exact (hasDepth_low_bit (shallow n_pos) key).mono (by linarith)

/-- Key recovery is hard for every quasi-polynomial size. -/
theorem key_recovery_is_hard (pos : 0 < s) (random : ∀ᶠ n in N.large, CiphertextsLookRandom (P n) (subexponential s n))
    (size : ∀ᶠ n in N.large, HasCirc (P n) (n ^ c)) {γ : ℝ} (one_lt : 1 < γ) :
    ∀ᶠ n in N.large, KeyRecoveryIsHard (P n) (quasiPolynomial γ n) := by
  have room : ∀ᶠ n in atTop, n ^ c ≤ quasiPolynomial γ n ∧ 0 < quasiPolynomial γ n ∧
      2 * quasiPolynomial γ n + 8 * n < subexponential s n ∧
      ((quasiPolynomial γ n + 1) ^ 2 + 1) * (2 * quasiPolynomial γ n) ≤ 2 ^ n := by growth
  filter_upwards [random, size, N.eventually room] with n random size ⟨polynomial, pos, fits, below_birthday⟩
  exact random.keyRecoveryIsHard (size.mono polynomial) pos fits below_birthday

end OwnKey
