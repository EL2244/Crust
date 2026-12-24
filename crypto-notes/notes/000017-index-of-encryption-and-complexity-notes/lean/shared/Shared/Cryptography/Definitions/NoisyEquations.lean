import Shared.Algebra.Hamming
import Shared.Cryptography.Definitions.Attackers

/-!
# LPN, LWE and decoding

All three problems give the attacker a matrix `A` and the vector `A s + e`. They differ in the ring and in the
distribution of the error `e`.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix

/-- Noisy linear equations over `R`, indexed by `ι`, in unknowns indexed by `κ`. The three parts are independent. -/
structure NoisyEquations (R ι κ : Type) where
  matrix : Law (Matrix ι κ R)
  secret : Law (κ → R)
  error : Law (ι → R)

namespace NoisyEquations
variable {R ι κ : Type} [Semiring R] [Fintype κ] (P : NoisyEquations R ι κ)

/-- The instance `(A, A s + e)`, together with its secret `s`. -/
def planted : Law ((Matrix ι κ R × (ι → R)) × (κ → R)) :=
  P.matrix.bind fun A => P.secret.bind fun s => P.error.map fun e => ((A, A *ᵥ s + e), s)

/-- The instance alone. -/
def sample : Law (Matrix ι κ R × (ι → R)) := P.planted.map Prod.fst

variable [Finite ι] [Bits R]

/-- No circuit of size `S` finds the planted secret with probability above `ε`. This is a computational claim only if
there are enough equations to determine the secret. -/
def SearchHard (S : ℕ) (ε : ℝ) : Prop := Unpredictable P.planted S ε

/-- No circuit of size `S` tells `(A, A s + e)` from `(A, u)`, for uniform `u`, with advantage above `ε`. This is a computational
claim only if there are enough equations and the errors are far from uniform. -/
def DecisionHard [Finite R] (S : ℕ) (ε : ℝ) : Prop := P.sample ≈[S, ε] P.matrix.prod (unif (ι → R))

end NoisyEquations

/-- Learning parity with noise: `k` unknowns, `m` equations and the noise rate `η`, which is cut off at 0 and 1. -/
def lpn (k m : ℕ) (η : ℝ) : NoisyEquations F2 (Fin m) (Fin k) := ⟨unif _, unif _, bernoulliBits (Fin m) η⟩

/-- Learning with errors modulo `q`: `k` unknowns, `m` equations and independent errors drawn from `χ`. -/
def lwe (q : ℕ) [NeZero q] (k m : ℕ) (χ : Law (ZMod q)) : NoisyEquations (ZMod q) (Fin m) (Fin k) :=
  ⟨unif _, unif _, χ.iid (Fin m)⟩

/-- A uniform string of length `n` with exactly `w` ones. This needs `w ≤ n`; otherwise the string is just uniform. -/
def fixedWeight (n w : ℕ) : Law (Str n) := (unif (Str n)).cond (hammingNorm · = w)

/-- Decoding `w` errors in the binary code of length `n` that a uniform `n × k` matrix generates. -/
def decoding (n k w : ℕ) : NoisyEquations F2 (Fin n) (Fin k) := ⟨unif _, unif _, fixedWeight n w⟩

/-- Syndrome decoding: a uniform matrix `H` with `r` rows and the syndrome `H e`, together with the error `e`. The decision
problem is hard if the first component looks uniform. Where the syndrome determines `e`, the search problem is hard if this
law is `Unpredictable`. With far more than `2 ^ r` equally likely errors it is `Unpredictable` for every size. -/
def syndromeDecoding {n : ℕ} (r : ℕ) (error : Law (Str n)) : Law ((Matrix (Fin r) (Fin n) F2 × Str r) × Str n) :=
  (unif (Matrix (Fin r) (Fin n) F2)).bind fun H => error.map fun e => ((H, H *ᵥ e), e)

/-- **The LPN assumption** at the level `L` and the noise rate `η k`. The attacker may have as many equations as gates. -/
def SearchLPN (L : Level) (η : ℕ → ℝ) : Prop := L fun k S ε => ∀ m ≤ S, (lpn k m (η k)).SearchHard S ε

/-- Its decision form. -/
def DecisionLPN (L : Level) (η : ℕ → ℝ) : Prop := L fun k S ε => ∀ m ≤ S, (lpn k m (η k)).DecisionHard S ε

end Cryptography
