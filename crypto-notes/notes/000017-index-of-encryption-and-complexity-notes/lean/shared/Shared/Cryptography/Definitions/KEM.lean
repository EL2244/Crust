import Shared.Cryptography.Definitions.Algorithms

/-! # Key encapsulation -/

noncomputable section
namespace Cryptography
open Complexity

/-- A key encapsulation mechanism with public keys `PK`, secret keys `SK`, ciphertexts `C` and session keys `K`, at one
value of the security parameter. Decapsulation may reject. -/
structure KEM (PK SK C K : Type) where
  gen : Law (PK × SK)
  encaps : PK → Law (C × K)
  decaps : SK → C → Option K

namespace KEM
variable {PK SK C K : Type} (E : KEM PK SK C K)

/-- The probability that the receiver does not obtain the sender's key. -/
def error : ℝ := E.gen.ex fun k => (E.encaps k.1).pr fun p => E.decaps k.2 p.1 ≠ some p.2

/-- The public key and the ciphertext, together with the session key. -/
def session : Law ((PK × C) × K) := E.gen.bind fun k => (E.encaps k.1).map fun p => ((k.1, p.1), p.2)

variable [Finite K] [Nonempty K]

open Classical in
/-- The attacker's output in the chosen-ciphertext game. It receives the public key, a ciphertext and a key, which is the
session key if `b = 0` and uniform if `b = 1`. It may have every other ciphertext decapsulated. -/
def ccaGame (A : (C → Option K) → (PK × C) × K → F2) (b : F2) : Law F2 :=
  E.gen.bind fun k => (E.encaps k.1).bind fun p => (unif K).map fun u =>
    A (fun c => if c = p.1 then none else E.decaps k.2 c) ((k.1, p.1), if b = 0 then p.2 else u)

variable [Bits PK] [Bits C] [Bits K]

/-- Passive security: the session key looks uniform in `K`, given the public key and the ciphertext. This asks for nothing
if `K` has one element. -/
def CPA (S : ℕ) (ε : ℝ) : Prop := PseudorandomGiven E.session S ε

/-- Security against chosen ciphertexts. -/
def CCA (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A, HasOracleCirc A S → |(E.ccaGame A 0).pr (· = 1) - (E.ccaGame A 1).pr (· = 1)| ≤ ε

end KEM

/-- Key generation and encapsulation run in probabilistic polynomial time, and decapsulation in polynomial time. -/
structure KEM.IsEfficient {PK SK C K : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (C n)]
    [∀ n, Coded (K n)] (E : ∀ n, KEM (PK n) (SK n) (C n) (K n)) : Prop where
  gen : Samplable fun n => (E n).gen
  encaps : PPT fun n => (E n).encaps
  decaps : Efficient fun n => Function.uncurry (E n).decaps

end Cryptography
