import PermutablePRP.Cipher.Pseudorandom
import PermutablePRP.Quantum.Attackers
import PermutablePRP.Quantum.LazySampling

/-! # The cipher is a strong PRP against quantum attackers whose queries are classical -/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Shared.Quantum

theorem Sampler.postQuantumStrongPRP (sampler : Sampler) {G : ∀ lam, Str lam → Str lam × Str lam} {L : Level} [L.IsStandard]
    {gates : Set QGate} {universal : Universal gates} {advice : Advice} (hG : Efficient G)
    (secure : L fun lam => (Tests.quantum universal advice).FooledBy (G lam)) :
    L fun lam S ε => ∀ N ≤ 2 ^ S, PostQuantumStrongPRP gates advice (fun key => sampler.perm N (values (ggm (G lam) key))) S ε := by
  obtain ⟨k, lazy⟩ := QuantumAttacker.playsLazily universal advice
  refine Level.imp (sampler.pseudorandom k hG secure) Tests.AttacksCipher.monotonic_advantage <|
    .of_forall fun lam S ε secure N hN A size => secure N hN _ ⟨fun π => ?_, fun answers large => lazy A answers (by omega)⟩
  rw [← A.mass_outputLaw universal]
  exact ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩

end PermutablePRP
