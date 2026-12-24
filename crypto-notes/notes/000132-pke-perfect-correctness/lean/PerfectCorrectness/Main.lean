import PerfectCorrectness.Commitment
import PerfectCorrectness.Encapsulation
import PerfectCorrectness.Encryption
import PerfectCorrectness.Hardness.Exponential
import PerfectCorrectness.Hardness.Miniature
import PerfectCorrectness.Hardness.Subexponential
import PerfectCorrectness.KeyAgreement
import PerfectCorrectness.Obfuscation
import PerfectCorrectness.Statements

/-!
# The theorems of Section 4

The constructions work for any hard function (`Parameters`). The theorems differ only in where it comes from: an attack on a
miniature of the primitive itself, a circuit lower bound, or an attack on an exponentially secure one-way function.
-/

namespace PerfectCorrectness
open Complexity Cryptography

variable {L : Level}

/-- **The constructions.** A faulty scheme gives a one-way function. If that gives a hard function, then the errors can be
removed. -/
theorem errorsCanBeRemoved_of_parameters [L.IsStandard] (hard : OneWayFunctionExists L → ∀ b, Nonempty (Parameters L b)) :
    ErrorsCanBeRemoved L where
  encryption scheme := scheme.perfect (hard scheme.oneWayFunctionExists)
  encapsulation scheme := scheme.perfect (hard scheme.oneWayFunctionExists)
  keyAgreement _ monotone protocol := protocol.perfect monotone (hard protocol.oneWayFunctionExists)

/-- Security at the level `L` is enough for commitments and for perfect correctness. -/
def Suffices (L : Level) : Prop := (OneWayFunctionExists L → CommitmentExists) ∧ ErrorsCanBeRemoved L

/-- A level suffices if whatever is secure at that level is secure at some level that suffices. -/
theorem Suffices.of_weaker (weaker : ∀ {P}, L P → Monotonic P → ∃ L' : Level, L' P ∧ Suffices L') : Suffices L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨m, f, efficient, secure⟩
    obtain ⟨L', secure, suffices'⟩ := weaker secure (by monotonic)
    exact suffices'.1 ⟨m, f, efficient, secure⟩
  · rintro ⟨p, s, m, c, E, hm, efficient, correct, secure⟩
    obtain ⟨L', secure, suffices'⟩ := weaker secure (by monotonic)
    exact suffices'.2.encryption ⟨p, s, m, c, E, hm, efficient, correct, secure⟩
  · rintro ⟨p, s, c, k, E, efficient, correct, secure⟩
    obtain ⟨L', secure, suffices'⟩ := weaker secure (by monotonic)
    exact suffices'.2.encapsulation ⟨p, s, c, k, E, efficient, correct, secure⟩
  · rintro μ monotone ⟨a, b, m, k, P, efficient, few, correct, secure⟩
    obtain ⟨L', secure, suffices'⟩ := weaker secure (by monotonic)
    exact suffices'.2.keyAgreement μ monotone ⟨a, b, m, k, P, efficient, few, correct, secure⟩

/-- **Theorem 4.3.** The hard function is an attack on the miniature. -/
theorem super_half_exponential_security_suffices : SuperHalfExponentialSecuritySuffices := fun s bound large =>
  have := large.isStandard bound
  have upToLoss : Suffices (UpToLoss s) :=
    ⟨fun owf => commitmentExists_of_parameters owf (large.parameters bound owf),
      errorsCanBeRemoved_of_parameters (large.parameters bound)⟩
  Suffices.of_weaker fun secure _ => ⟨_, upToLoss_of_atSize secure, upToLoss⟩

/-- **The result of the title** is the case `s n = 2 ^ n ^ (1 / q)`. -/
theorem subexponential_security_suffices : SubexponentialSecuritySuffices :=
  Suffices.of_weaker fun secure monotonic =>
    let ⟨_, hq, secure⟩ := exists_atSize_subexponential secure monotonic
    ⟨_, secure, super_half_exponential_security_suffices _ (sizeBound_subexponential hq)
      (superHalfExponential_subexponential hq)⟩

/-- **Theorem 4.4.** The hard function comes from the lower bound. -/
theorem circuit_lower_bound_suffices : CircuitLowerBoundSuffices := fun owf lowerBound =>
  have hard (b : ℕ) := (lowerBound.parameters b).nonempty
  ⟨commitmentExists_of_parameters owf hard, errorsCanBeRemoved_of_parameters fun _ => hard,
    fun obfuscator => obfuscator.perfect owf lowerBound.parameters⟩

/-- **Corollary 4.5.** An exponentially secure one-way function meets both hypotheses of Theorem 4.4. -/
theorem exponential_one_way_function_suffices : ExponentialOneWayFunctionSuffices := fun owf =>
  have ⟨m, f, efficient, secure⟩ := owf
  circuit_lower_bound_suffices ⟨m, f, efficient, secure.polynomially (by monotonic)⟩
    (eRequiresExponentialCircuits_of_oneWay owf)

end PerfectCorrectness
