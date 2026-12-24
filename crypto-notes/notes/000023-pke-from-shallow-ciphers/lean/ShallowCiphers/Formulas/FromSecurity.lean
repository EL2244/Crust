import ShallowCiphers.Background.Depth
import Shared.Probability.Birthday

/-! # The table of a secure function or cipher on a few input bits

Fix the key and set all but μ of the n input bits to zero, as `resize μ n` does. What remains is no deeper than before, and
its table still looks random. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

variable {μ n l e Z : ℕ} {ε : ℝ} {E : Str l → Str n → Str n} {keys : Law (Str l)}

theorem CanLookRandom.fewer_variables (h : CanLookRandom n (HasDepth · e) Z ε) (le : μ ≤ n) :
    CanLookRandom μ (HasDepth · e) Z ε := by
  obtain ⟨D, shallow, secure⟩ := h
  refine ⟨D.map fun f x => f (resize μ n x), fun _ drawn => ?_,
    secure.map_proj (by fun_prop) (law_restrict (resize_injective le))⟩
  obtain ⟨f, whole, rfl⟩ := Law.mem_support_map.1 drawn
  exact (shallow f whole).comp_proj isProj_resize

/-- On 2^μ plaintexts, well below the birthday bound, a random permutation is close to a random function. -/
theorem randomPermutation_close (room : 2 * μ + 4 ≤ n) :
    Close (1 / 16) ((randomPermutation n).map fun π x => π (resize μ n x)) (unif (Str μ → Str n)) := by
  refine (close_perm_comp (resize_injective (by omega : μ ≤ n))).mono ?_
  have pairs : (2 ^ μ).choose 2 * 16 ≤ 2 ^ n :=
    calc _ ≤ (2 ^ μ) ^ 2 * 16 := Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)
      _ = 2 ^ (2 * μ + 4) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos room
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  exact_mod_cast pairs

/-- One bit of the ciphertext looks random as μ bits of the plaintext vary. -/
theorem cipher_table_looks_random (room : 2 * μ + 4 ≤ n) (j : Fin n) (secure : keys.map E ≈[Z, ε] randomPermutation n) :
    Pseudorandom (keys.map fun k (x : Str μ) => E k (resize μ n x) j) Z (ε + 1 / 16) :=
  have blocks : Pseudorandom (keys.map fun k (x : Str μ) => E k (resize μ n x)) Z (ε + 1 / 16) :=
    (secure.map_proj (f := fun π x => π (resize μ n x)) (by fun_prop)).trans (randomPermutation_close room).indist
  blocks.map_proj (f := fun y x => y x j) (by fun_prop) (law_pi_unif (X := fun _ (y : Str n) => y j) fun _ => law_apply j)

theorem canLookRandom_of_cipher (room : 2 * μ + 4 ≤ n) (shallow : ∀ k j, HasDepth (fun x => E k x j) e)
    (secure : keys.map E ≈[Z, ε] randomPermutation n) : CanLookRandom μ (HasDepth · e) Z (ε + 1 / 16) := by
  have j : Fin n := ⟨0, by omega⟩
  refine ⟨_, fun _ drawn => ?_, cipher_table_looks_random room j secure⟩
  obtain ⟨k, -, rfl⟩ := Law.mem_support_map.1 drawn
  exact (shallow k j).comp_proj isProj_resize

/-- If n is about μ^k for a large constant k, then an adversary of size 2^(n^s) can read 2^μ bits, and a depth of
O(log n) is O(log μ). -/
theorem exists_block_length {s : ℝ} (pos : 0 < s) (c : ℕ) : ∃ k ≠ 0, ∃ d, ∀ᶠ μ : ℕ in atTop,
    ∀ n, μ ^ k ≤ n → n ≤ 2 * μ ^ k → 2 * μ + 4 ≤ n ∧ 2 ^ μ ≤ expSize s n ∧ c * n.log2 ≤ d * μ.log2 := by
  obtain ⟨k, above_one, enough⟩ := (show ∀ᶠ k : ℕ in atTop, 1 < k ∧ 1 < k * s by growth).exists
  have large : ∀ᶠ μ : ℕ in atTop,
    2 * μ + 4 ≤ μ ^ k ∧ 2 ^ μ ≤ expSize s (μ ^ k) ∧ (2 * μ ^ k).log2 ≤ (k + 1) * μ.log2 := by growth
  refine ⟨k, by omega, c * (k + 1), large.mono fun μ ⟨room, readable, logarithm⟩ n lower upper =>
    ⟨room.trans lower, readable.trans (by unfold expSize; gcongr), ?_⟩⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left c ((log2_mono upper).trans logarithm)

end ShallowCiphers
