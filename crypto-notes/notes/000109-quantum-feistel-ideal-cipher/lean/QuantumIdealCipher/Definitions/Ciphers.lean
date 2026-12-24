import Shared.Complexity.Definitions.Bits
import Shared.Cryptography.Definitions.Feistel
import Shared.Probability.Definitions
import Shared.Quantum.Definitions.Queries

/-! # Ideal objects, and the two constructions

An ideal object is a distribution on functions. A construction turns the function of one object into a function with the
interface of another. A cipher is one function of a direction, a key and a block, where the direction `true`
decrypts. -/

noncomputable section
namespace QuantumIdealCipher
open Shared.Quantum
export Complexity (F2)

/-- A string of `n` bits. Addition is XOR. -/
abbrev Word (n : ℕ) : Type := Fin n → F2

/-- A uniformly random function. -/
def randomOracle (X Y : Type) [Finite X] [Finite Y] [Nonempty Y] : Law (X → Y) := unif (X → Y)

/-- A uniformly random permutation, with its inverse. -/
def randomPermutation (X : Type) [Finite X] : Law (Bool × X → X) := (unif (Equiv.Perm X)).map bothWays

/-- The cipher that has the permutation `E k` under the key `k`. -/
def cipherOf {K X : Type} (E : K → Equiv.Perm X) : Bool × K × X → X := fun (back, k, x) => bothWays (E k) (back, x)

/-- An independent uniformly random permutation for each key, with its inverse. -/
def idealCipher (K X : Type) [Finite K] [Finite X] : Law (Bool × K × X → X) := (unif (K → Equiv.Perm X)).map cipherOf

variable {r : ℕ} {K G : Type} [AddCommGroup G]

/-- **Definition 7.1.** The Feistel network whose round `i`, under the key `k`, uses the function `F (i, k, ·)`. -/
def feistel (F : Fin r × K × G → G) : Bool × K × (G × G) → G × G :=
  cipherOf fun k => Cryptography.feistel fun i x => F (i, k, x)

/-- **Definition 7.2.** The Even–Mansour cipher, which adds one key before, between and after the permutations
`P (false, i, ·)`. Their inverses are `P (true, i, ·)`. -/
def evenMansour (P : Bool × Fin r × G → G) : Bool × G × G → G
  | (false, k, x) => (List.finRange r).foldl (fun x i => P (false, i, x + k)) x + k
  | (true, k, y) => (List.finRange r).foldr (fun i y => P (true, i, y) - k) (y - k)

end QuantumIdealCipher
