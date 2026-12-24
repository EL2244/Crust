import ShannonKEM.Specification
import ShannonKEM.DecryptionFailures
import ShannonKEM.ClassicalSecurity
import ShannonKEM.DecryptionFailures.Certificates.Level1.Ranges
import ShannonKEM.ClassicalSecurity.LocatingErrors.Certificates.Level1
/-!
# The theorems for ShannonKEM-1

The lemmas of the three sections, applied to the certificates of this parameter set. Each
`decide +kernel` is a list of inequalities between rational numbers, which the kernel evaluates.
-/
namespace ShannonKEM.MainTheorems
open Scheme Slots.Level1 Specification DecryptionFailures ClassicalSecurity
set_option maxRecDepth 100000
set_option exponentiation.threshold 5000
set_option synthInstance.maxSize 2000

/-- The ranges of total overlap give a bound for each of the three classes of keys. -/
theorem level1_decodable : level1.MessagesAreDecodable :=
  messages_are_decodable level1
    (every_key code_fits passing_ranges (by decide))
    (every_key code_fits middle_ranges (by decide))
    (every_key code_fits inner_ranges (by decide))
    middle_class inner_class rejection (by decide +kernel) (by decide +kernel)

theorem level1_theorems : Statements.Level1 := by
  have sampler : SamplerFits level1 (1 / 405) := by decide +kernel
  have worst : WorstKeysFit level1 level1.constants (1 / 405) := by decide +kernel
  -- Decryption almost never fails, and the overlap test hardly changes the distribution of keys.
  have rare : level1.FailuresAreRare :=
    failures_are_rare level1_decodable rejection sampler worst (by decide +kernel)
  have real [C : Coding] (admissible : level1.Admits C) :=
    (real_keys (decoder_finds_message admissible level1_decodable sampler (by decide))
      rejection sampler worst).2
  -- The square-root bounds for the syndromes of a key and of a ciphertext.
  have keys : Search.RootBound _ _ _ _ _ _ := square_root_bound solver_constants.1
  have ciphertexts : Search.RootBound _ _ _ _ _ _ := square_root_bound solver_constants.2
  -- The fractions of the advantage allowed for decoding a key, decoding a ciphertext and guessing a
  -- message, and σ = √(2^20).
  let fractions : Weights := ⟨210 / 1000, 785 / 1000, 5 / 1000, 1024, by decide +kernel⟩
  exact {
    messages_are_decodable := level1_decodable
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
theorem level1_unrounded : code1.FailureBounds 63744 248 248 144 ⟨151230, 154, 39⟩
    (6779 / 2 ^ 147) (7588 / 2 ^ 141) (8125 / 2 ^ 145) (7200 / 2 ^ 56) :=
  Slots.errs8
    (every_key code_fits passing_ranges (by decide))
    (every_key code_fits middle_ranges (by decide))
    (every_key code_fits inner_ranges (by decide))
    middle_class inner_class rejection (by decide) (by decide +kernel)

end ShannonKEM.MainTheorems
