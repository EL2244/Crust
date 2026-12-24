import OwnKey.Background.Blocks
import Shared.Probability.Birthday
import Shared.Probability.Triangular

/-! # From a test on the low bits to a distinguisher

The attack reads only the least significant bit of each ciphertext. No carry enters this bit, so the addition of k'
changes it only by one unknown XOR. -/

namespace OwnKey
open Complexity Cryptography
open Fintype (card)

variable {ι : Type} [Fintype ι] {n S : ℕ} {x : ι → Str n} {ε : ℝ}

/-- At q distinct points, a given output bit of a random permutation is within q²/2^n of uniform. -/
theorem randomPermutation_bit_close (distinct : Function.Injective x) (j : Fin n) :
    Close (card ι ^ 2 / 2 ^ n) ((randomPermutation n).map fun π i => π (x i) j) (unif (ι → F2)) := by
  rw [← law_pi_unif (X := fun (_ : ι) (y : Str n) => y j) fun _ => law_apply j]
  exact (close_permutation_values distinct le_rfl).map fun y i => y i j

/-- Suppose that a small test accepts the low bits of the ciphertexts of the xᵢ whenever k is none of the xᵢ. If the
mixed cipher is secure, then this test must accept most uniform strings too. -/
theorem low_bit_test {P : Str n → Str n} (secure : law (mixedCipher P) ≈[S, ε] randomPermutation n) (pos : 0 < n)
    (distinct : Function.Injective x) {test : (ι → F2) → F2} (size : HasCirc test S)
    (accepts : ∀ k b, (∀ i, k ≠ x i) → test (fun i => P (x i + k) ⟨0, pos⟩ + b) = 1) :
    1 - ε ≤ (unif (ι → F2)).pr (test · = 1) + card ι / 2 ^ n + card ι ^ 2 / 2 ^ n := by
  let lowBits (table : Str n → Str n) (i : ι) : F2 := table (x i) ⟨0, pos⟩
  have random : (law (mixedCipher P)).map lowBits ≈[S, ε + card ι ^ 2 / 2 ^ n] unif (ι → F2) :=
    (secure.map_proj (by unfold lowBits; fun_prop)).trans (randomPermutation_bit_close distinct _).indist
  have excluded : ((unif (Str n × Str n)).pr fun key => ∃ i, key.1 = x i) ≤ card ι / 2 ^ n :=
    (Law.pr_exists_le_card_mul_const _ fun i => ((pr_unif_fst (· = x i)).trans (pr_block_eq (x i))).le).trans_eq
      (mul_one_div ..)
  have accepted : 1 - ((unif (Str n × Str n)).pr fun key => ∃ i, key.1 = x i) ≤
      ((law (mixedCipher P)).map lowBits).pr (test · = 1) := by
    rw [law_map, pr_law, ← Law.pr_not]
    exact Law.pr_mono _ fun key outside => by
      simpa only [lowBits, mixedCipher, addMod_low] using accepts key.1 _ (not_exists.1 outside)
  linarith [(abs_le.1 (random test size)).2]

end OwnKey
