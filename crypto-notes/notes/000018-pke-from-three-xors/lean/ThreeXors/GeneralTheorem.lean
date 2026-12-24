import ThreeXors.PublicKeys
import ThreeXors.ThreeObjects
import ThreeXors.Pads
import ThreeXors.IndependentFactors
import ThreeXors.GeneralTheorem.Parameters.EncryptionAndObfuscation

/-! # The general construction, as the main theorem uses it

This is Section 29, where the steps of the previous files are joined and their constants are chosen:

    local generator ─→ lookup matrix ─→ pads ─┐
                    └→ shallow weak PRF ──────┼─→ compression and a generator ─→ encryption, obfuscation
                       hint problem ──────────┘

The proofs are in `GeneralTheorem/Parameters`, where `StatementsAtScales` is the place to start. They use a tree with
other sizes than the paper's. `ExplicitGeneralTheorem` proves the general construction as the paper states it, from the
files in `GeneralTheorem/ExplicitTree`. -/
open scoped Classical

set_option synthInstance.maxSize 4096
namespace GeneralTheorem
open Pke.Schemes

/-- The three objects give compression for long tables and a generator on much shorter ones, by way of Claims 1 and 2
(Sections 29.3 and 29.4). -/
theorem compression : AtTwoScales :=
  paired IndependentFactors.compression_and_generator

/-- A form of Theorem 29.11(a). Pads, a shallow weak pseudorandom function and a hard hint problem give encryption. -/
theorem three_objects_give_encryption : ThreeObjectsGive CcaAt :=
  PublicKeys.encryption_from_compression compression

/-- A form of Theorem 29.11(b). They also give obfuscation, with a loss 2^t for t inputs. -/
theorem three_objects_give_obfuscation : ThreeObjectsGive ObfuscatorAt :=
  PublicKeys.obfuscation_from_compression compression

/-- A form of Proposition 29.14. What follows from these three objects also follows from a local generator and a hard
hint problem: the generator gives a lookup matrix and the weak pseudorandom function, and the matrix gives pads. -/
theorem local_generator_suffices {Family : Type} {Secure : Family → ℕ → ℕ → Prop} (general : ThreeObjectsGive Secure) :
    LocalGeneratorGives Secure :=
  localGeneratorGives_of_three_objects Pads.lookup_matrix_gives_pads general ThreeObjects.matrix_and_function

open ThreeXors _root_.Schemes in
/-- **A local generator of polynomial stretch and a hard hint problem give the conclusions of the main theorem.** This
is Theorem 11.3(a) for the polynomial-time schemes. `InFull` adds the obfuscators that are families of circuits. -/
theorem from_local_generator : FromLocalGenerator (EncryptionExists fun j t => t ^ j)
    (ObfuscatorWithSetupExists ∧ ObfuscatorExists ∧ EncryptionExists fun _ t => 2 ^ t) := by
  -- Pass from one length to all large lengths, and from families of maps to machines.
  have encryption := fromLocalGenerator_of_levels (local_generator_suffices three_objects_give_encryption)
    (fun F => (ccaEnd F).1) (fun F => (ccaEnd F).2)
  have obfuscation := fromLocalGenerator_of_levels (P := True) (local_generator_suffices three_objects_give_obfuscation)
    (fun _ _ => trivial) pubEnd
  -- These give security 2^(4t), and circuits as well as machines. Forget the surplus.
  refine (obfuscation.and encryption).imp (fun ⟨_, E⟩ => enc_of (fun _ _ h => ⟨Nat.pow_pos h, Nat.le_refl _⟩) E) ?_
  rintro ⟨⟨⟨U, _, N, p, q, h⟩, O, _, N', p', q', h'⟩, E⟩
  exact ⟨⟨U, N, p, q, fun t ht => Adversaries.prob_not (h t ht).2 fun _ g => hides_mono g (Nat.two_pow_pos t) (four t)⟩,
    ⟨O, N', p', q', fun t ht => ⟨(h' t ht).2.1, hides_mono (h' t ht).2.2 (Nat.two_pow_pos t) (four t)⟩⟩,
    enc_of (fun _ t _ => ⟨Nat.two_pow_pos t, four t⟩) E⟩

end GeneralTheorem
