import PathHiding.Assembly
import PathHiding.Assembly.Scheme
import PathHiding.Encoding
import PathHiding.Encryption.ChosenCiphertexts
import PathHiding.FunctionalEncryption.FromObfuscation
import PathHiding.FunctionalEncryption.Obfuscator
import PathHiding.FunctionalEncryption.OneWay
import PathHiding.Obfuscators
import PathHiding.Statements
import PathHiding.Trees.Threshold
import Shared.Cryptography.OneWay.Generator

/-!
# The main theorem and its corollaries

A compressing obfuscator hides one path (`Encoding`), and hiding one path is enough for encryption (`Encryption`).
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

/-- **Lemma 8.4(b).** -/
theorem simulation_from_siblings : SimulationFromSiblings := fun _ _ _ _ P _ _ =>
  ⟨fun correct a ρ z => (correct _ ρ z).trans (P.value_whole a z), fun _ _ hides a z => hides z _ _ (P.agreeOff_dummy a z)⟩

/-- **Theorem 9.3(a),** key by key. If `v` is trigger-free, then every block is the true one, and the receiver obtains the
session key. -/
theorem Scheme.truthful_encapsulate {N : ℕ} {K : Scheme N} (correct : K.PartsAreCorrect) {k : Keys N} {b : Branch N}
    (free : ¬K.Triggered b.2.2) {pk : K.PublicKey} (published : pk ∈ (K.publicKey k b).support) (x : Secret N) :
    let t := K.encapsulate pk x
    (∀ i, t.1 i = K.block (K.tree.walk (k i.castSucc) (word x t.1 i))) ∧ K.decapsulate (k (Fin.last _)) t.1 = t.2 := by
  have truthful := K.truthful_complete k x 0
  dsimp only
  rw [Scheme.encapsulate_eq correct free published truthful]
  refine ⟨fun i => ?_, ?_⟩
  · rw [truthful.blocks, K.trueValue_eq]
    rfl
  · rw [truthful.key, K.trueValue_eq, Fin.val_last, word_last]
    rfl

theorem scheme_from_obfuscator : SchemeFromObfuscator := scheme_from_path_hiding path_hiding_from_obfuscator

/-- Theorem 1.1, for polynomial or subexponential security. The generator comes from the one-way function by the theorem of
Håstad, Impagliazzo, Levin and Luby, which the shared library proves. -/
theorem CompressingObfuscatorExists.ccaEncryptionExists {L : Level} [L.IsStandard]
    (obfuscator : CompressingObfuscatorExists L) (oneWay : OneWayFunctionExists L) : CCAEncryptionExists L :=
  ccaEncryptionExists_of_steps scheme_from_obfuscator encryption_is_secure oneWay.generatorExists obfuscator

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := fun oneWay obfuscator => obfuscator.ccaEncryptionExists oneWay

theorem subexponential_form : SubexponentialForm := fun oneWay obfuscator => obfuscator.ccaEncryptionExists oneWay

theorem any_power_below_one : AnyPowerBelowOne := fun _ below oneWay obfuscator =>
  main_theorem oneWay (obfuscator.compressingObfuscatorExists below)

theorem functional_encryption_gives_both : FunctionalEncryptionGivesBoth := fun h =>
  ⟨h.oneWayFunctionExists, h.compressingObfuscatorExists⟩

/-- **Corollary 1.2.** -/
theorem from_functional_encryption : FromFunctionalEncryption := fun h =>
  main_theorem h.oneWayFunctionExists h.compressingObfuscatorExists

theorem checkable_equivalences_suffice : CheckableEquivalencesSuffice := fun oneWay obfuscator =>
  main_theorem oneWay obfuscator.compressingObfuscatorExists

theorem hypotheses_follow_from_obfuscation : HypothesesFollowFromObfuscation := fun obfuscation =>
  have h := LogInputObfuscationExists.of_obfuscation obfuscation
  ⟨h, h.sxioExists, h.compressingObfuscatorExists, fun _ => h.withExponent.withPower,
    fun oneWay => functionalEncryptionExists_of_obfuscation obfuscation oneWay.generatorExists⟩

theorem subexponential_hypothesis_follows : SubexponentialHypothesisFollows := fun obfuscation =>
  (LogInputObfuscationExists.of_obfuscation obfuscation).compressingObfuscatorExists

end PathHiding
