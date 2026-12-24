import DecodingToLWE.BinaryProblems
import DecodingToLWE.Encryption
import DecodingToLWE.GaussianErrors
import DecodingToLWE.LongLists
import DecodingToLWE.OtherModuli
import DecodingToLWE.Preliminaries
import DecodingToLWE.Rounding
import DecodingToLWE.ShortLists
import DecodingToLWE.ShortVectors
import DecodingToLWE.SmallErrors
import DecodingToLWE.Tools
import DecodingToLWE.Translation

/-! # Hard decoding implies high-noise LWE

Decoding gives LPN, and LPN lifts to a larger modulus with errors that are few and large. Put an unknown on every line of a grid
of equations, and one large error is explained equally well as many small ones (`SmallErrors/Lines.lean`). The lines show in the
matrix, and hiding them needs sparse subset sum to be hard. That comes from decoding too, by way of a garbled program.

                        ┌────────────────── LPN ──────────────────────┐
                        │                                             ▼
    decoding ──► BinaryProblems ──► LongLists ──► ShortLists ──► SmallErrors ──► GaussianErrors ──► OtherModuli
                                                      │               │                 │
                                                ShortVectors       Rounding         Encryption

Each of these steps is a file, which explains the folder of the same name. Each holds for any kind of attackers `𝒜`, and this file
joins them. Theorem 1.1 needs one more step, from the companion note 000057, and is in `Companion.lean`.

The other folders serve several steps.
* `Preliminaries`: the programs in which the reductions up to `SmallErrors` are written.
* `Attackers`: these programs compile to Boolean or quantum circuits (Section 13).
* `Translation`: so the assumptions and the stages can be restated for programs, and back.
* `Tools`: the lemmas of Section 7.
* `Gaussians`, `Samples`: facts on Gaussians (Section 11.2), and reductions that treat one sample at a time. -/

namespace DecodingToLWE
open Cryptography Filter
variable {𝒜 : Attackers}

/-- The decoding assumption gives LPN at every noise rate, and sparse subset sum modulo 2 (Section 8). -/
theorem DecodingAssumption.binary (h : DecodingAssumption 𝒜) : AllRatesLPN 𝒜 ∧ BinaryLists 𝒜 :=
  binary_problems (h.symm.imp_left And.right)

/-- **Sparse subset sum is hard.** A garbled program gives long lists (Section 9), and more rows make them short (Section 10). -/
theorem DecodingAssumption.shortLists (h : DecodingAssumption 𝒜) : ShortLists 𝒜 :=
  have ⟨lpn, binary⟩ := h.binary
  short_lists lpn binary (long_lists h)

/-- **From there to LWE.** Draw the lines and hide them (Section 11.1). Everything else follows from the small errors. -/
theorem conclusions (lpn : AllRatesLPN 𝒜) (lists : ShortLists 𝒜) : Conclusions 𝒜 :=
  have small : SmallErrorsAreHard 𝒜 := small_errors lpn lists
  have gaussian : LWEModuloPowersOfTwo 𝒜 := lwe_modulo_powers_of_two small
  { subsetSum := lists
    powersOfTwo := gaussian
    anyModulus := lwe_with_any_modulus small
    rounding := rounding_is_hard small
    shortVectors := short_vectors lists
    shortestVector := shortest_vector lists
    encryption := fun p => p.secure_of_powersOfTwo gaussian }

/-- **Theorem 6.4 and Proposition 13.2,** with the hardness of the lattice problems and the first security proof of the scheme.
The rest of Corollary 12.2 is `lattice_gap`, in `ShortVectors.lean`. -/
theorem main_theorem : MainTheorem := fun _ h => conclusions h.binary.1 h.shortLists

/-- **Section 6.5.** -/
theorem four_implications : FourImplications := fun _ => ⟨binary_problems, long_lists, fun _ => short_lists, conclusions⟩

/-- **Correctness in Theorem 12.4.** -/
theorem scheme_is_correct : SchemeIsCorrect := fun p => p.correct

/-- **The second security proof in Theorem 12.4.** -/
theorem encryption_from_lwe : EncryptionFromLWE := fun _ p => p.secure_of_small_dimension

/-- Parts (b) and (c), with ε / 2, cover the range of the introduction. Either the width is at least n ^ (ε / 2), or the modulus
is a power of two below n ^ (1/2 - ε / 2). -/
theorem Conclusions.highNoiseLWE (h : Conclusions 𝒜) : HighNoiseLWE 𝒜 := fun ε pos c j => by
  filter_upwards [h.powersOfTwo (ε / 2) (half_pos pos) c j, h.anyModulus (ε / 2) (half_pos pos) c j, eventually_ge_atTop 1]
    with n powersOfTwo anyModulus large q m _ s hq hm ratio width
  have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 large
  rcases le_or_gt ((n : ℝ) ^ (ε / 2)) s with wide | narrow
  · exact anyModulus q m s hq hm (ratio.trans (Real.rpow_le_rpow_of_exponent_le one (by linarith))) wide
  obtain ⟨hs, J, rfl⟩ := width.resolve_left (not_le.2 (narrow.trans_le (Real.rpow_le_rpow_of_exponent_le one (by linarith))))
  refine (powersOfTwo J m s ?_ hm hs).1
  rw [div_le_iff₀ (by linarith), Nat.cast_pow, Nat.cast_ofNat] at ratio
  rw [show 1 / 2 - ε / 2 = 1 / 2 - ε + ε / 2 by ring, Real.rpow_add (by linarith)]
  exact ratio.trans (mul_le_mul_of_nonneg_left narrow.le (by positivity))

/-- **Section 5.** The case κ = 3 and α = 0.7 of Polylog-Decoding. -/
theorem few_errors_imply_lwe : FewErrorsImplyLWE := fun 𝒜 h => by
  refine (main_theorem 𝒜 (.inl ⟨7 / 10, ⟨by norm_num, by norm_num⟩, (3 : ℕ), by norm_num, ?_⟩)).highNoiseLWE
  simp only [← Real.rpow_natCast (Real.logb 2 _) 3] at h
  exact h

end DecodingToLWE
