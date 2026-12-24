import EitherKEM.LWE.Domains
import ShannonKEM.MainTheorems.Classical
/-!
# From ShannonKEM: its failure probability
-/
namespace EitherKEM.Companions

/-- Theorem 14.1 of the paper on ShannonKEM, on average over its keys. -/
theorem shannonKEM_rarely_fails (L : Level) [L.Listed] : L.code.RarelyFails L.δ₁ := by
  obtain ⟨-, first, -, third, -, fifth⟩ := ShannonKEM.KEM.decryption_rarely_fails
  rcases L.cases with rfl | rfl | rfl
  exacts [first, third, fifth]

end EitherKEM.Companions
