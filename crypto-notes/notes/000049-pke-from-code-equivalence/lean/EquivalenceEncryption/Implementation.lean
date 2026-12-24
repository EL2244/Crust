import EquivalenceEncryption.Statements
import EquivalenceEncryption.Implementation.Decryption
import EquivalenceEncryption.Implementation.Encryption
import EquivalenceEncryption.Implementation.Keys

/-! # The construction runs in polynomial time (Sections 8.3 and 9.4)

Keys and tables can be sampled to any precision, and the mean cosine can be computed to any precision, in time polynomial in `n`,
`B`, `t` and `log p`. The size of the primes enters only in the fact that `t` is polynomial. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography

/-! ## Sampling -/

theorem nearlySamplable_of_papprox {α : Type} [Coded α] {Y : α → Type} [∀ a, Coded (Y a)] {μ : ∀ a, Law (Y a)}
    (h : PApprox enc μ) : NearlySamplable μ :=
  let ⟨ρ, fast, close⟩ := h
  ⟨fun a j => ρ ⟨a, j⟩, ppt_iff.2 fast, fun a j => close ⟨a, j⟩⟩

/-- **Lemma 8.5.** -/
theorem noise_and_codes_can_be_sampled : NoiseAndCodesCanBeSampled :=
  ⟨nearlySamplable_of_papprox (papprox_noise Parameters.below_half (by polytime) (by polytime)),
    nearlySamplable_of_papprox (papprox_uniformSelfDual (by polytime) (by polytime) fun _ => dvd_mul_right ..)⟩

theorem challenges_can_be_sampled : ChallengesCanBeSampled := by
  refine nearlySamplable_of_papprox (papprox_encryptOverwritten (fun x => x.1.below_half) ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> polytime

/-! ## The three algorithms -/

namespace LargePrimes
variable {p : ℕ → OddPrime}

/-- The tables for one bit at the length `4 k`. -/
abbrev Tables (p : ℕ → OddPrime) (k : ℕ) : Type := Fin (tableCount (4 * k) (entryBound (p k) (4 * k))) → Table (p k) (4 * k)

theorem exists_keyGeneration (hp : LargePrimes p) (G : Symmetry) :
    ∃ gen : ∀ k, Law (Instance (p k) (4 * k) × Table (p k) (4 * k)), Samplable gen ∧
      ∀ k, Close (1 / 4 ^ (4 * k)) (gen k) (randomInstance G (p k) (4 * k)) := by
  obtain ⟨gen, fast, close⟩ := (papprox_randomInstance (n := fun k => 4 * k) G hp.computable.ptime (by polytime)
    fun _ => dvd_mul_right ..).exists_sample (k := fun k => 2 * (4 * k)) (by polytime)
  exact ⟨gen, samplable_iff.2 fast, fun k => (close k).mono (by rw [pow_mul]; norm_num)⟩

theorem exists_encryption (hp : LargePrimes p) :
    ∃ algorithm : ∀ k, Instance (p k) (4 * k) → List Bool → Law (List (Tables p k)), (PPT fun k => (algorithm k).uncurry) ∧
      ∀ k I m, Close (m.length / 4 ^ (4 * k)) (algorithm k I m) (encrypt (entryBound (p k) (4 * k)) _ I m) := by
  obtain ⟨ρ, fast, close⟩ := exists_ciphertext (e := ext enc fun k => Instance (p k) (4 * k) × List Bool)
    (I := fun x => x.2.1) (m := fun x => x.2.2) (fun x => two_mul_entryBound_lt (p x.1) (4 * x.1)) hp.computable.ptime.weaken
    (by polytime) hp.polyTime_entryBound.ptime.weaken hp.polyTime_tableCount.ptime.weaken (by polytime) (by polytime)
  exact ⟨fun k I m => ρ ⟨k, I, m⟩, ppt_iff.2 fast, fun k I m => close ⟨k, I, m⟩⟩

theorem exists_decryption (hp : LargePrimes p) :
    ∃ algorithm : ∀ k, Table (p k) (4 * k) → Tables p k → Bool, (Efficient fun k => (algorithm k).uncurry) ∧
      ∀ k M U, MayDecryptTo (entryBound (p k) (4 * k)) M U (algorithm k M U) := by
  obtain ⟨bit, fast, allowed⟩ := exists_decryptedBit (e := ext enc fun k => Table (p k) (4 * k) × Tables p k)
    (M := fun x => x.2.1) (U := fun x => x.2.2) hp.computable.ptime.weaken (by polytime) hp.polyTime_entryBound.ptime.weaken
    hp.polyTime_tableCount.ptime.weaken (by polytime) (by polytime)
  exact ⟨fun k M U => bit ⟨k, M, U⟩, efficient_iff.2 fast, fun k M U => allowed ⟨k, M, U⟩⟩

end LargePrimes

/-- **The construction can be implemented in polynomial time.** -/
theorem exists_implementation (G : Symmetry) {p : ℕ → OddPrime} (hp : LargePrimes p) : ∃ E : Schemes p, IsImplementation G E := by
  obtain ⟨generate, fastKeys, closeKeys⟩ := hp.exists_keyGeneration G
  obtain ⟨encrypt, fastEncryption, closeCiphertexts⟩ := hp.exists_encryption
  obtain ⟨decrypt, fastDecryption, allowed⟩ := hp.exists_decryption
  refine ⟨fun k => ⟨generate k, encrypt k, fun M c => some (c.map (decrypt k M))⟩,
    ⟨fastKeys, fastEncryption, by efficient [fastDecryption.call₂]⟩, .of_forall fun k => ⟨closeKeys k, closeCiphertexts k, ?_⟩⟩
  exact fun M c => ⟨_, rfl, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun U _ => allowed k M U)⟩

/-! ## The size of a ciphertext -/

/-- Since `h ≥ 1`, there are at least `128 n` tables. -/
theorem le_tableCount (n : ℕ) {B : ℕ} (pos : 1 ≤ B) : 128 * n ≤ tableCount n B := by
  obtain rfl | long := n.eq_zero_or_pos
  · exact Nat.zero_le _
  calc 128 * n = 32 * n * 4 ^ 1 := by ring
    _ ≤ tableCount n B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ((lt_biasExponent_iff pos).2 (by omega)))

/-- If `p ≥ 2²³ n²`, then `B` exceeds `√(10 n)`, and so `h = 1`. -/
theorem tableCount_of_large_prime {p : OddPrime} {n : ℕ} (long : 2 ^ 11 ≤ n) (large : 2 ^ 23 * n ^ 2 ≤ p.val) :
    tableCount n (entryBound p n) = 128 * n := by
  obtain ⟨s, below, above⟩ : ∃ s, s ^ 2 ≤ 10 * n ∧ 10 * n < (s + 1) ^ 2 := ⟨_, Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
  have narrow : 4 * s ≤ n := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by linarith [Nat.mul_le_mul_left n long])
  have square : (16 * (s + 1) + 4) ^ 2 ≤ 2896 * n := by linarith
  have wide : s + 1 ≤ entryBound p n := le_entryBound (by omega) <| calc
    (16 * (s + 1) + 4) ^ 4 = ((16 * (s + 1) + 4) ^ 2) ^ 2 := by ring
    _ ≤ (2896 * n) ^ 2 := Nat.pow_le_pow_left square 2
    _ ≤ p.val := by linarith [Nat.zero_le (n ^ 2)]
  have one : biasExponent n (entryBound p n) ≤ 1 := (biasExponent_le_iff (by omega)).2 (by linarith [Nat.pow_le_pow_left wide 2])
  exact le_antisymm ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) one)).trans_eq (by ring)) (le_tableCount n (by omega))

/-- If `p ≤ n²`, then `B² < n / 256`, and so `h > 2560`. -/
theorem biasExponent_of_small_prime {p : OddPrime} {n B : ℕ} (pos : 1 ≤ B) (large : (16 * B + 4) ^ 4 ≤ p.val)
    (small : p.val ≤ n ^ 2) : 2560 < biasExponent n B := by
  have square : (16 * B + 4) ^ 2 ≤ n := (Nat.pow_le_pow_iff_left two_ne_zero).1 (by rw [← pow_mul]; exact large.trans small)
  exact (lt_biasExponent_iff pos).2 (by linarith)

theorem two_pow_mul_le_tableCount {n B j : ℕ} (h : j ≤ 2 * biasExponent n B) : 2 ^ j * n ≤ tableCount n B := by
  rw [tableCount, mul_comm]
  exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_right two_pos h).trans_eq (pow_mul ..))

/-- Since `256 B² ≤ √p`, the exponent is at least `2560 n / √p`. -/
theorem le_biasExponent {p : OddPrime} (n : ℕ) {B : ℕ} (pos : 1 ≤ B) (large : (16 * B + 4) ^ 4 ≤ p.val) :
    2560 * n / √p.val ≤ biasExponent n B := by
  have square : (256 * B ^ 2) ^ 2 ≤ p.val := calc
    _ = (16 * B) ^ 4 := by ring
    _ ≤ _ := (Nat.pow_le_pow_left (Nat.le_add_right _ 4) 4).trans large
  have root : (256 * B ^ 2 : ℝ) ≤ √p.val := Real.le_sqrt_of_sq_le (by exact_mod_cast square)
  calc _ ≤ (2560 * n / (256 * B ^ 2) : ℝ) := by gcongr
    _ = 10 * n / B ^ 2 := by ring
    _ ≤ _ := Nat.le_ceil _

/-- Either `B = n` and `h = 1`, or `B + 1` is too large for the prime and `√p ≤ 441 B²`. -/
theorem biasExponent_le {p : OddPrime} {n : ℕ} (long : 10 ≤ n) (wide : 4 ≤ entryBound p n) :
    biasExponent n (entryBound p n) ≤ 1 + 4410 * n / √p.val := by
  obtain whole | narrow := le_or_gt n (entryBound p n)
  · have one : biasExponent n (entryBound p n) ≤ 1 := (biasExponent_le_iff (by omega)).2 (by nlinarith)
    exact (Nat.cast_le.2 one).trans (by rw [Nat.cast_one]; exact le_add_of_nonneg_right (by positivity))
  have next : p.val < (16 * (entryBound p n + 1) + 4) ^ 4 := not_le.1 fun le => absurd (le_entryBound narrow le) (by omega)
  generalize entryBound p n = B at wide next
  have square : p.val ≤ (441 * B ^ 2) ^ 2 := calc
    _ ≤ (21 * B) ^ 4 := next.le.trans (Nat.pow_le_pow_left (by omega) 4)
    _ = _ := by ring
  have root : √p.val ≤ 441 * B ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast square⟩
  have pos : 0 < √p.val := Real.sqrt_pos.2 (by exact_mod_cast p.prime.pos)
  calc _ ≤ (10 * n / B ^ 2 + 1 : ℝ) := (Nat.ceil_lt_add_one (by positivity)).le
    _ = 1 + 4410 * n / (441 * B ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem size_of_a_ciphertext : SizeOfACiphertext :=
  ⟨fun n _ => le_tableCount n, fun _ _ => tableCount_of_large_prime, fun _ _ _ pos large small =>
    two_pow_mul_le_tableCount (by have := biasExponent_of_small_prime pos large small; omega),
    fun _ n long wide => ⟨le_biasExponent n (by omega) (entryBound_spec (by omega)), biasExponent_le long wide⟩⟩

end EquivalenceEncryption
