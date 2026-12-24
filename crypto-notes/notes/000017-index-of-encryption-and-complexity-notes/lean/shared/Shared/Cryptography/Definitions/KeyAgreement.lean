import Shared.Cryptography.Definitions.Algorithms
import Shared.Cryptography.Definitions.Protocols

/-! # Key agreement against an eavesdropper of bounded size -/

noncomputable section
namespace Cryptography
open Complexity

/-- Alice's key looks uniform to a circuit of size `S` that sees all the messages. Bob's key enters only through `error`. -/
def Protocol.Secure {A B M K : Type} [Bits M] [Bits K] [Finite K] [Nonempty K] (P : Protocol A B M K) (S : ℕ) (ε : ℝ) :
    Prop :=
  PseudorandomGiven P.session S ε

/-- Both parties run in probabilistic polynomial time. There are polynomially many messages, since their number is
computed in unary, and each has polynomial length. -/
structure Protocol.IsEfficient {A B M K : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)] [∀ n, Coded (M n)]
    [∀ n, Coded (K n)] (P : ∀ n, Protocol (A n) (B n) (M n) (K n)) : Prop where
  secretA : Samplable fun n => (P n).secretA
  secretB : Samplable fun n => (P n).secretB
  messages : PolyTime fun n => (P n).messages
  short : ∃ c, ∀ n (m : M n), codeLength m ≤ n ^ c + c
  sayA : Efficient fun n => Function.uncurry (P n).sayA
  sayB : Efficient fun n => Function.uncurry (P n).sayB
  keyA : Efficient fun n => Function.uncurry (P n).keyA
  keyB : Efficient fun n => Function.uncurry (P n).keyB

/-- Some efficient protocol with at most `R n` messages agrees on one bit, and is correct and secure at the level `L`.
At `Polynomially` and `Subexponentially`, a bound `R` that is at least a root of `n` adds nothing, since `n` can be rescaled. -/
def KeyAgreementIn (R : ℕ → ℕ) (L : Level) : Prop :=
  ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) F2),
    Protocol.IsEfficient P ∧ (∀ n, (P n).messages ≤ R n) ∧ L fun n S ε => (P n).error ≤ ε ∧ (P n).Secure S ε

/-- **Key agreement exists,** with some polynomial number of messages. -/
def KeyAgreementExists (L : Level) : Prop := ∃ R, KeyAgreementIn R L

end Cryptography
