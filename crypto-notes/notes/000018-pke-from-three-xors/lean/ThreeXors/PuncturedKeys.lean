import ThreeXors.PuncturedKeys.BothNotions
import ThreeXors.PuncturedKeys.AllLengths
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscatorsWithSecurityMargin
import ThreeXors.InFull

/-! # The scheme has punctured keys

A quantum attacker keeps its state between decryption queries, so the chosen-ciphertext game does not carry over to it
as it stands. What carries over is the one indistinguishability behind that game: the session key looks uniform even
next to a *punctured key*, which decapsulates every other ciphertext (Section 30.5). We say that such a scheme *has
punctured keys*. The definition is in `PostQuantum/PuncturedKeys`.

This file proves Theorems 11.1 to 11.3 with that conclusion in place of security against chosen ciphertexts, which is
the first part of the proof of Proposition 30.12. The attackers are still ordinary circuits. In the folder beside it,
`Chain` shows that the scheme of the chain of programs has punctured keys, `Packaging` that padding and publishing
(Lemma 29.2) preserve them, and `AnyNotion` that the rest of the construction does nothing else to the scheme. -/

open scoped Classical

set_option synthInstance.maxSize 4096
namespace PuncturedKeys
open Pke.Cca Pke.Schemes

/-- The scheme of the chain of programs has punctured keys. -/
theorem chain_has_punctured_keys : Notion.punctured.FromChain := Notion.punctured_fromChain

/-- It keeps them when it is padded and its random strings are published. So pads, a weak pseudorandom function and a
hard hint problem give a polynomial-time scheme with punctured keys. -/
theorem three_objects_give_punctured_keys : ThreeObjectsGive Notion.punctured.HoldsAtScale :=
  Notion.FromChain.of_three_objects chain_has_punctured_keys GeneralTheorem.compression

open ThreeXors ThreeXors.AgainstGates _root_.Schemes AnyPredicate

/-- Punctured keys, and obfuscators for short inputs. -/
def PolynomialCase : Prop := (PuncturedEncryptionFor @Local.Fools fun j t => t ^ j) ∧ GateRows.ObfuscatorsForFewInputs

/-- Punctured keys, and the three kinds of obfuscator, all with security 2^(4t). -/
def SubexponentialCase : Prop :=
  (PuncturedEncryptionFor @Local.Fools fun _ t => 2 ^ (4 * t)) ∧
    GateRows.ObfuscatorsForAllInputs ∧ StrongObfuscatorWithSetupExists ∧ StrongObfuscatorExists

/-- Theorem 11.3(a) with punctured keys: a local generator and a hard hint problem suffice. -/
theorem from_local_generator : FromLocalGenerator PolynomialCase SubexponentialCase := by
  -- The assumption gives the three objects, and these give a scheme for each scale and so for each length.
  have encryption := fromLocalGenerator_of_levels
    (GeneralTheorem.local_generator_suffices three_objects_give_punctured_keys) polynomial_case subexponential_case
  -- The obfuscators are those of the classical theorem: the two that run in polynomial time,
  have obfuscation := fromLocalGenerator_of_levels (P := True)
    (GeneralTheorem.local_generator_suffices GeneralTheorem.three_objects_give_obfuscation) (fun _ _ => trivial) pubEnd
  -- and those that are given by circuits.
  have families : FromLocalGenerator GateRows.ObfuscatorsForFewInputs GateRows.ObfuscatorsForAllInputs :=
    GateRows.margin_obfuscators_from_local_generator
  exact (encryption.and (families.and obfuscation)).imp (fun h => ⟨h.1, h.2.1⟩) fun h => h

/-- Theorem 11.3(b) with punctured keys: it suffices that Goldreich's function is pseudorandom with a small constant
advantage. -/
theorem from_pseudorandomness (k d : ℕ) (hd : 0 < d) : ∃ e, 0 < e ∧ ∀ P : ThreeXors.Bits (Fin k) → Fin 2,
    InBothCases PolynomialCase SubexponentialCase (GoldreichPseudorandom P d e) :=
  (fromBalanced_of_fromLocalGenerator one_way_gives_generator_and_hint pseudorandom_gives_hint
    goldreich_is_local_generator from_local_generator).2 k d hd

/-- Theorems 11.1 and 11.2 with punctured keys: it suffices that the function is one-way. -/
theorem from_one_wayness (k : ℕ) (P : ThreeXors.Bits (Fin k) → Fin 2) (m : ℕ → ℕ) (balanced : IsBalanced P)
    (stretch : InFull.PolynomialStretch m) :
    InBothCases PolynomialCase SubexponentialCase (InFull.GoldreichIsOneWay P m) :=
  InFull.one_wayness_suffices from_pseudorandomness k P m balanced stretch

end PuncturedKeys
