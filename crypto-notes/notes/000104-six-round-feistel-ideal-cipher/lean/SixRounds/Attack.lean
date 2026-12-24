import SixRounds.Definitions

/-!
# The distinguisher for five rounds

This is the attack of Coron, Patarin and Seurin, under the key 0. It takes two inputs of the third round, and two inputs of the
second round that differ as the outputs of the third round do. These combine into four encryptions. In a Feistel network with five
rounds, the first words of the four ciphertexts sum to zero.

If the network has fewer than five rounds, the distinguisher supplies the missing ones itself, with the identity as their round
function.
-/

noncomputable section
namespace SixRounds
open Cryptography

namespace Attack
variable {r κ n : ℕ}

/-- An algorithm with access to a cipher and to `r` round functions. -/
abbrev WithOracles (r κ n : ℕ) : Type → Type :=
  QueryAlg (Str κ × Bool × (Str n × Str n) ⊕ Fin r × Str κ × Str n) ((Str n × Str n) ⊕ Str n)

/-- Ask for the value at `x` of the round function `i`, counted from 0. -/
def roundValue (i : ℕ) (x : Str n) : WithOracles r κ n (Str n) :=
  if h : i < r then .ask (.inr (⟨i, h⟩, 0, x)) fun answer => .ret (answer.elim 0 id) else .ret x

/-- Ask the cipher to encrypt a block, and apply the missing rounds. -/
def encrypt (block : Str n × Str n) : WithOracles r κ n (Str n × Str n) :=
  .ask (.inl (0, true, block)) fun answer => .ret ((fun (x, y) => (y, x + y))^[5 - r] (answer.elim id 0))

/-- The plaintext and the ciphertext of the encryption whose first two rounds have the inputs `x₁` and `x₂`. -/
def through (x₁ x₂ : Str n) : WithOracles r κ n ((Str n × Str n) × (Str n × Str n)) := do
  let plaintext := (x₂ + (← roundValue 0 x₁), x₁)
  return (plaintext, ← encrypt plaintext)

end Attack

open Attack in
/-- The distinguisher. The two inputs of the third round are the strings `0` and `1`, all zeros and all ones. -/
def attack (r κ n : ℕ) : WithOracles r κ n Bool := do
  let x ← roundValue 2 0
  let x' ← roundValue 2 1
  let u ← roundValue 1 x
  let u' ← roundValue 1 x'
  let a ← through u x
  let b ← through (1 + u) x
  let c ← through u' x'
  let d ← through (1 + u') x'
  return [a.1, b.1, c.1, d.1].Nodup ∧ a.2.1 + b.2.1 + c.2.1 + d.2.1 = 0

end SixRounds
