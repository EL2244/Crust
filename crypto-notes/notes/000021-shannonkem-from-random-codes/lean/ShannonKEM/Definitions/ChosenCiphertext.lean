import ShannonKEM.Definitions.KEM
/-!
# The chosen-ciphertext game

The attacker receives a public key, `S` ciphertexts, and either their shared keys or uniform strings.
The usual IND-CCA game has `S = 1`. She may query the hash function, which is a random oracle, and
have any other ciphertext decapsulated. As in the paper's extended game, she also learns whether it
was accepted, and she is given the secret ζ for implicit rejection.
-/
noncomputable section
namespace ShannonKEM.KEM
open Classical

/-- The attacker's two kinds of query. -/
inductive Request | hash | decaps

namespace Params
variable (P : Params)

/-- The attacker's queries, if a hash costs her `h` and a decapsulation `d`. The answer to the latter
is the validity bit and a shared key. -/
abbrev attackerQueries (h d : ℕ) : Interface where
  Kind := Request
  Query | .hash => P.HashInput | .decaps => P.CiphertextPosition
  Answer | .hash => Fin 1088 | .decaps => Unit ⊕ Fin P.keyLength
  cost | .hash => h | .decaps => d

/-- The positions of her input: the public key, ζ, and `S` ciphertexts, each with a key. -/
abbrev Challenge (S : ℕ) : Type :=
  P.KeyPosition ⊕ Fin 320 ⊕ Fin S × (P.CiphertextPosition ⊕ Fin P.keyLength)

namespace Implementation
variable {P} (X : P.Implementation) {S h d : ℕ}

/-- Her oracles. A challenge ciphertext is treated as invalid. -/
def oracles (H : P.Hash) (sk : P.SecretKey) (challenges : Fin S → P.Ciphertext) :
    (P.attackerQueries h d).Oracles
  | .hash, x => H x
  | .decaps, ct =>
    let core := X.relabel (publicKey H sk) ct
    if ∃ s, challenges s = ct then 0 ⧺ X.derive H (publicKey H sk) sk.ζ core
    else (if (X.recover H sk core).isSome then 1 else 0) ⧺ X.decaps H sk ct

-- An attacker is given by the probability that she accepts, for each choice of oracles and input.
variable (accepts : (P.attackerQueries h d).Oracles → Bits (P.Challenge S) → ℝ)

/-- The probability that she accepts, when the keys are real or uniform. -/
def game (real : Bool) : ℝ :=
  (unif P.Hash).ex fun H => (unif MasterSeed).ex fun s₀ =>
  (keyGen H s₀).elim 0 fun sk =>
  (unif (Fin S → P.Point)).ex fun x => (unif (Fin S → Bits (Fin P.keyLength))).ex fun random =>
    let ct s := (X.encaps H (publicKey H sk) (x s)).1
    let key s := if real then (X.encaps H (publicKey H sk) (x s)).2 else random s
    accepts (X.oracles H sk ct) (publicKey H sk ⧺ sk.ζ ⧺ fun (s, i) => (ct s ⧺ key s) i)

/-- Her advantage. -/
def advantage : ℝ := |X.game accepts true - X.game accepts false|

end Implementation
end Params

/-- A classical program accepts if its output bit is 1. -/
def ClassicalProgram.accepts {I : Interface} {In : Type} (E : ClassicalProgram I In Unit)
    (O : I.Oracles) (x : Bits In) : ℝ := if E.run O x () = 1 then 1 else 0

end ShannonKEM.KEM
