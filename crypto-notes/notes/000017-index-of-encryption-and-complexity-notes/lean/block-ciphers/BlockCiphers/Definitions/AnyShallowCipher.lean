import BlockCiphers.Definitions.Encryption
import BlockCiphers.Definitions.Scheme

/-! # Shallow functions that are hard to learn -/

namespace BlockCiphers.AnyShallowCipher
open ThreeXors

/-- A Boolean function with v key bits and p input bits, given by one formula that reads both. -/
abbrev KeyedFormula (v p : Nat) : Type := Formula (Fin v ⊕ Fin p)

/-- The value F(key, x). -/
def evaluate {v p : Nat} (F : KeyedFormula v p) (key : Bits (Fin v)) (x : Bits (Fin p)) : Fin 2 :=
  F.val (Sum.elim key x)

/-- F has a learner of size S with error 1/Q. The learner is a circuit that receives the truth table of F(key, ·) and
an input x, so its queries are non-adaptive. For every key it errs on at most a fraction 1/Q of all x. -/
def HasLearner {v p : Nat} (F : KeyedFormula v p) (Q S : Nat) : Prop :=
  ∃ A : Bits (Fin (bits p).length ⊕ Fin p) → Bits Unit, HasCircuit A S ∧ ∀ key,
    prob (bits p) (fun x => A (Sum.elim (fun j => evaluate F key (bits p)[j]) x) () ≠ evaluate F key x) ≤ 1 / (Q : Rat)

/-- Learning is hard at the exponent σ = g/h. For some c and all large v, some function with v key bits, at most v^c
input bits and depth c log v has no learner of size 2^(v^σ) with error 1/v^c. -/
def HardToLearn (g h : Nat) : Prop :=
  ∃ c N, ∀ v ≥ N, ∃ p, p ≤ v ^ c ∧ ∃ F : KeyedFormula v p, F.depth ≤ c * v.log2 ∧
    ∀ k, k ^ h ≤ v ^ g → ¬HasLearner F (v ^ c) (2 ^ k)

end BlockCiphers.AnyShallowCipher
