import ShannonKEM.Specification
import ShannonKEM.DecryptionFailures
import ShannonKEM.ClassicalSecurity
import ShannonKEM.DecryptionFailures.Certificates.Level3.Ranges
import ShannonKEM.ClassicalSecurity.LocatingErrors.Certificates.Level3
/-!
# The theorems for ShannonKEM-3

The lemmas of the three sections, applied to the certificates of this parameter set. Each
`decide +kernel` is a list of inequalities between rational numbers, which the kernel evaluates.
-/
namespace ShannonKEM.MainTheorems
open Scheme Slots.Level3 Specification DecryptionFailures ClassicalSecurity
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option synthInstance.maxSize 2000

/-- The ranges of total overlap give a bound for each of the three classes of keys. -/
theorem level3_decodable : level3.MessagesAreDecodable :=
  messages_are_decodable level3
    (every_key code_fits passing_ranges (by decide))
    (every_key code_fits middle_ranges (by decide))
    (every_key code_fits inner_ranges (by decide))
    middle_class inner_class rejection (by decide +kernel) (by decide +kernel)

theorem level3_theorems : Statements.Level3 := by
  have sampler : SamplerFits level3 (1 / 170) := by decide +kernel
  have worst : WorstKeysFit level3 level3.constants (1 / 170) := by decide +kernel
  -- Decryption almost never fails, and the overlap test hardly changes the distribution of keys.
  have rare : level3.FailuresAreRare :=
    failures_are_rare level3_decodable rejection sampler worst (by decide +kernel)
  have real [C : Coding] (admissible : level3.Admits C) :=
    (real_keys (decoder_finds_message admissible level3_decodable sampler (by decide))
      rejection sampler worst).2
  -- The square-root bounds for the syndromes of a key and of a ciphertext.
  have keys : Search.RootBound _ _ _ _ _ _ := square_root_bound solver_constants.1
  have ciphertexts : Search.RootBound _ _ _ _ _ _ := square_root_bound solver_constants.2
  -- The fractions of the advantage allowed for decoding a key, decoding a ciphertext and guessing a
  -- message, and σ = √(2^20).
  let fractions : Weights := ⟨171 / 1000, 824 / 1000, 5 / 1000, 1024, by decide +kernel⟩
  exact {
    messages_are_decodable := level3_decodable
    failures_are_rare := rare
    matches_key_search := fun admissible =>
      one_ciphertext ⟨51 / 100, 48 / 100, 1 / 100, 1, by decide +kernel⟩ (real admissible)
        keys ciphertexts (by decide +kernel) (by decide +kernel)
    secure := fun admissible =>
      classical_security fractions (real admissible) keys ciphertexts
        (by decide +kernel) (by decide +kernel)
    secure_with_corruptions := fun admissible =>
      classical_security_with_corruptions fractions (real admissible) keys ciphertexts
        (by decide +kernel) (by unfold Corruptions.KeysCanBeWritten; decide +kernel)
        (by decide +kernel)
    encryption_circuit := encryption_circuit (by decide +kernel) (by decide +kernel)
    decoder := decoder_circuit code_fits rare (by decide +kernel) (by decide +kernel) }

/-- The failure bounds before they are rounded. `errs8` is the lemma behind `messages_are_decodable`. -/
theorem level3_unrounded : code3.FailureBounds 108288 332 332 208 ⟨258866, 211, 49⟩
    (7401 / 2 ^ 211) (6246 / 2 ^ 205) (7619 / 2 ^ 210) (5375 / 2 ^ 54) :=
  Slots.errs8
    (every_key code_fits passing_ranges (by decide))
    (every_key code_fits middle_ranges (by decide))
    (every_key code_fits inner_ranges (by decide))
    middle_class inner_class rejection (by decide) (by decide +kernel)

end ShannonKEM.MainTheorems
