import Shared.Cryptography.Definitions.Obfuscation
import Shared.Cryptography.Definitions.Pseudorandomness
import Deniable.Definitions

/-!
# What is proved

The two assumptions are those of the paper: a perfectly correct indistinguishability obfuscator and a one-way function, each
secure against circuits of polynomial size. The length `ℓ n` of the plaintexts is computed in unary in polynomial time, which
covers every polynomial.
-/

namespace Deniable
open Complexity Cryptography

/-- **Theorem 1.1.** Polynomially secure obfuscation and one-way functions give a three-message protocol with a common reference
string that is fully deniable. It has public receiver deniability, by the type of `Protocol.fakeReceiver`. -/
def FullyDeniableEncryption : Prop :=
  PerfectObfuscationExists Polynomially → OneWayFunctionExists Polynomially →
    ∀ ℓ : ℕ → ℕ, PolyTime ℓ → ∃ P : ∀ n, Protocol (ℓ n), IsEfficient P ∧ FullyDeniable P

/-- **Theorem 8.5 and Remark 8.6, for many executions.** There is such a protocol in which, whoever lies, the coercer's view
looks like one that is generated from the two claimed plaintexts alone. (The proof uses the protocol and the simulator of the
paper: see `Scheme.protocol` and `Scheme.simulator`.) -/
def ViewFromClaims : Prop :=
  PerfectObfuscationExists Polynomially → OneWayFunctionExists Polynomially →
    ∀ ℓ : ℕ → ℕ, PolyTime ℓ → ∃ P : ∀ n, Protocol (ℓ n), IsEfficient P ∧ FullyDeniable P ∧ RevealsOnlyClaims P

end Deniable
