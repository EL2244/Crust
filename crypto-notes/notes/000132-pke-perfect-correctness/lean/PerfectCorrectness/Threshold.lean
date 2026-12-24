import PerfectCorrectness.Main
import PerfectCorrectness.Oracle
import PerfectCorrectness.Sanity.KeyAgreement
import PerfectCorrectness.Sanity.NoOracle
import PerfectCorrectness.Sanity.SizeBounds

/-! # The two sides of the half-exponential threshold, in the same terms -/

namespace PerfectCorrectness
open Complexity Cryptography Filter

/-- Above the threshold, and without an oracle, the very implications hold that Theorem 5.1 refutes below it. -/
theorem above_the_threshold {s : ℕ → ℕ} (bound : SizeBound s) (large : SuperHalfExponential s)
    (scheme : noOracle.HasEncryption (fun n => 1 / 2 ^ n) (AtSize s)) :
    noOracle.HasCommitment ∧ noOracle.HasEncryption (fun _ => 0) Polynomially ∧ noOracle.HasPerfectKeyAgreement := by
  have := large.isStandard bound
  obtain ⟨p, k, m, c, E, hm, efficient, correct, secure⟩ := faultyEncryptionExists_of_noOracle scheme
  have faulty : FaultyEncryptionExists (UpToLoss s) := ⟨p, k, m, c, E, hm, efficient, correct, upToLoss_of_atSize secure⟩
  have hard := large.parameters bound faulty.oneWayFunctionExists
  exact ⟨(commitmentExists_of_parameters faulty.oneWayFunctionExists hard).noOracle, (faulty.perfect hard).noOracle,
    ((faultyKeyAgreementIn_of_keyAgreementIn faulty.encryptionExists.keyAgreementIn).perfect monotone_const hard).noOracle⟩

/-- The question of Lombardi and Schaeffer (Section 6): subexponentially secure key agreement gives non-interactive
commitments, even if it sometimes fails. -/
theorem FaultyKeyAgreementIn.commitmentExists {μ : ℕ → ℕ} (h : FaultyKeyAgreementIn μ Subexponentially) :
    CommitmentExists :=
  subexponential_security_suffices.1 h.oneWayFunctionExists

/-- So does subexponentially secure encryption. -/
theorem FaultyEncryptionExists.commitmentExists (h : FaultyEncryptionExists Subexponentially) : CommitmentExists :=
  subexponential_security_suffices.1 h.oneWayFunctionExists

/-- Quasi-polynomial security is below the threshold, and it implies polynomial security. -/
theorem polynomial_security_fails_relative_to_an_oracle : PolynomialSecurityFailsRelativeToAnOracle := by
  obtain ⟨O, ⟨p, s, c, E, gen, encrypt, decrypt, correct, secure⟩, noCommitment, noEncryption, noKeyAgreement, -⟩ :=
    less_security_fails_relative_to_an_oracle _ sizeBound_quasiPolynomial not_superHalfExponential_quasiPolynomial
  refine ⟨O, ⟨p, s, c, E, gen, encrypt, decrypt, correct, fun d => ?_⟩, noCommitment, noEncryption, noKeyAgreement⟩
  exact secure.of_le (by monotonic) (((eventually_gt_atTop 0).mono fun _ => Nat.pow_pos).and (pow_le_quasiPolynomial d))

end PerfectCorrectness
