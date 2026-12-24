import PermutablePRP.Cipher
import PermutablePRP.Quantum.Generator
import PermutablePRP.Quantum.Pseudorandom
import PermutablePRP.Quantum.Trapdoor
import PermutablePRP.Sampler
import PermutablePRP.Statements
import PermutablePRP.Tables

/-!
# A block cipher whose key can hide any swap

The theorems, put together from their parts. `Tables` describes a permutation by the numbers of its dots in rectangles, and
`Sampler` draws these numbers. `Puncturing` shows that a key can forget the coins that it has used. `Cipher` combines the three,
and `Trapdoor` obfuscates the result.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Finset

variable {L : Level} [L.IsStandard]

/-! ## Against classical attackers -/

/-- Theorem 1.1, for polynomial or for subexponential security. -/
theorem permutablePRPExists (oneWay : OneWayFunctionExists L) : PermutablePRPExists L := by
  obtain ⟨G, hG, generator⟩ := oneWay.generatorExists
  obtain ⟨sampler⟩ := exists_sampler
  obtain ⟨e, correct⟩ := sampler.exists_correct_cipher hG
  have fooled : L fun lam => Tests.classical.FooledBy (G lam) :=
    Level.imp generator (by monotonic) (.of_forall fun _ _ _ => Tests.classical_indist.2)
  have secure := Level.and (sampler.strongPRP hG fooled) (sampler.permutable hG fooled e)
    (monotonic_domains fun _ => by monotonic) (monotonic_domains fun _ => by monotonic)
  simp only [Tests.classical_indist, ← forall_and] at secure
  exact ⟨fun lam => sampler.cipher (G lam) e, sampler.efficient_cipher hG e, correct, secure⟩

theorem permutable_from_one_way : PermutableFromOneWay := permutablePRPExists

theorem swaps_from_one_way : SwapsFromOneWay := fun oneWay => by
  obtain ⟨P, efficient, correct, secure⟩ := permutablePRPExists oneWay
  have strong := Trapdoor.on_blocks (L := Polynomially) secure (by monotonic)
  simp only [Cipher.HidesSwaps, Cipher.Hides, ← Tests.classical_indist] at secure ⊢
  exact ⟨P, efficient, correct, Polynomially.and strong (Trapdoor.swapsHidden_of_permutable (L := Polynomially) secure)⟩

open Trapdoor in
theorem trapdoor_from_swaps : TrapdoorFromSwaps := by
  intro oneWay P hP correct swaps
  obtain ⟨G, hG, generator⟩ := oneWay.generatorExists
  refine ⟨exists_circuit hP, fun circuit ⟨written, implements⟩ => ?_⟩
  obtain ⟨e, secure⟩ := obfuscatedCipher_secure .classical (L := Polynomially) hG
    (generator.imp (.of_forall fun _ _ _ => Tests.classical_indist.2)) hP correct
    (swaps.imp (.of_forall fun _ _ _ h y y' => Tests.classical_indist.2 (h y y'))) written implements
  refine ⟨e, fun p O efficient perfect hides => ?_⟩
  exact (secure p O efficient perfect (by unfold HidesCircuit; simp only [Tests.classical_indist]; exact hides)).imp_right
    (.imp_right adaptivelyOneWay)

theorem trapdoor_from_obfuscation : TrapdoorFromObfuscation := fun obfuscation oneWay =>
  (permutablePRPExists oneWay).trapdoorPermutationExists obfuscation oneWay.generatorExists

/-- Both theorems with subexponential security in the assumptions and in the conclusions. -/
theorem subexponential (oneWay : OneWayFunctionExists Subexponentially) : PermutablePRPExists Subexponentially ∧
    (PerfectObfuscationExists Subexponentially → TrapdoorPermutationExists Subexponentially) :=
  ⟨permutablePRPExists oneWay, fun obfuscation =>
    (permutablePRPExists oneWay).trapdoorPermutationExists obfuscation oneWay.generatorExists⟩

theorem permutable_from_generator : PermutableFromGenerator := fun G hG => by
  obtain ⟨sampler⟩ := exists_sampler
  obtain ⟨e, correct⟩ := sampler.exists_correct_cipher hG
  obtain ⟨d, hides⟩ := sampler.hides .classical hG e
  refine ⟨fun lam => sampler.cipher (G lam) e, d, sampler.efficient_cipher hG e, correct, fun lam n N side Γ S ε hN generator => ?_⟩
  have short := width_le hN
  exact Tests.classical_indist.1 <|
    hides lam N side Γ S _ ε (Indist.nonneg generator) (Nat.pow_le_pow_left (by omega) d) (Tests.classical_indist.2 generator)

/-! ## Against quantum attackers -/

theorem postQuantum_permutable_from_one_way : PostQuantumPermutableFromOneWay := fun gates advice universal oneWay => by
  obtain ⟨G, hG, fooled⟩ := oneWay.exists_generator universal
  obtain ⟨sampler⟩ := exists_sampler
  obtain ⟨e, correct⟩ := sampler.exists_correct_cipher hG
  have secure := Polynomially.and (sampler.postQuantumStrongPRP (L := Polynomially) hG fooled)
    (sampler.permutable (L := Polynomially) hG fooled e)
  simp only [Tests.quantum_indist, ← forall_and] at secure
  exact ⟨fun lam => sampler.cipher (G lam) e, sampler.efficient_cipher hG e, correct, secure⟩

theorem postQuantum_trapdoor_from_obfuscation : PostQuantumTrapdoorFromObfuscation :=
  fun gates advice universal obfuscation oneWay =>
    have ⟨_, hG, fooled⟩ := oneWay.exists_generator universal
    (postQuantum_permutable_from_one_way gates advice universal oneWay).trapdoorPermutationExists universal obfuscation hG fooled

theorem postQuantum_swaps_from_one_way : PostQuantumSwapsFromOneWay := fun gates advice universal oneWay => by
  obtain ⟨P, efficient, correct, secure⟩ := postQuantum_permutable_from_one_way gates advice universal oneWay
  have strong := Trapdoor.on_blocks (L := Polynomially) secure fun _ _ _ _ _ h hS hε A size => (h A (size.trans hS)).trans hε
  simp only [PostQuantumHidesSwaps, ← Tests.quantum_indist (universal := universal)] at secure ⊢
  exact ⟨P, efficient, correct, Polynomially.and strong (Trapdoor.swapsHidden_of_permutable (L := Polynomially) secure)⟩

open Trapdoor in
theorem postQuantum_trapdoor_from_swaps : PostQuantumTrapdoorFromSwaps := by
  intro gates advice universal oneWay P hP correct swaps
  obtain ⟨G, hG, fooled⟩ := oneWay.exists_generator universal
  refine ⟨exists_circuit hP, fun circuit ⟨written, implements⟩ => ?_⟩
  obtain ⟨e, secure⟩ := obfuscatedCipher_secure (.quantum universal advice) (L := Polynomially) hG fooled
    hP correct (swaps.imp (.of_forall fun _ _ _ h y y' => Tests.quantum_indist.2 (h y y'))) written implements
  refine ⟨e, fun p O efficient perfect hides => ?_⟩
  exact (secure p O efficient perfect (by unfold HidesCircuit; simp only [Tests.quantum_indist]; exact hides)).imp_right
    (.imp_right (postQuantumAdaptivelyOneWay universal))

end PermutablePRP
