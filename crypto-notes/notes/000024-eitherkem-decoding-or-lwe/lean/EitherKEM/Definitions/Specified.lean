import EitherKEM.Definitions.Scheme
import ShannonKEM.Definitions.Shake
/-!
# The specified key hash, digest and `aux` (Section 8)

The security theorems allow any small circuits for these three functions. This file is needed only to say that the
specified functions are such circuits. The Keccak permutation, SHAKE256 and the tree hash are defined in `shannonkem-from-random-codes`.
-/
namespace EitherKEM
open Sum ShannonKEM.KEM
open Complexity (bin)
open ShannonKEM (Bit Bits bitAt Keccak.State)
open ShannonKEM.Keccak (permute concat shake256 tree)
variable {a b k : ℕ}

/-- The state of SHA3-384 after the first blocks of a padded string. A block has 13 lanes, or 832 bits. -/
def absorb384 (s : ℕ → Bit) : ℕ → Keccak.State
  | 0 => .of fun _ _ _ => 0
  | j + 1 =>
    let A := absorb384 s j
    permute <| .of fun x y z => A.bit x y z + if 5 * y + x < 13 then s (832 * j + 64 * (5 * y + x) + z) else 0

/-- SHA3-384, as in FIPS 202. The padding is 0110...01. -/
def sha3_384 (s : Bits (Fin k)) : Bits (Fin 384) :=
  let blocks := (k + 3) / 832 + 1
  let padding p := if p = 1 ∨ p = 2 ∨ k + p + 1 = 832 * blocks then 1 else 0
  slice (absorb384 (concat k (bitAt s) padding) blocks).output 0

/-- The first 64 bytes of SHAKE256. -/
def shake (s : Bits (Fin k)) : Bits (Fin 512) := slice (shake256 k (bitAt s)).output 0

/-- The first `k` bits of Tree(domain, p, s). -/
def treeHash (domain id : ℕ) (p : Bits (Fin a)) (s : Bits (Fin b)) : Bits (Fin k) :=
  slice (tree domain id a (bitAt p) b (bitAt s)) 0

/-- A number as one byte. -/
def byte (x : ℕ) : Bits (Fin 8) := bin 8 x

/-- The concatenation of the strings `x 0`, `x 1`, and so on. -/
def joined (x : Fin a → Bits (Fin b)) : Bits (Fin (a * b)) := x.uncurry ∘ finProdFinEquiv.symm

namespace Level
-- The numbers `id` and `pid` identify the parameter sets of the two components.
variable (L : Level) (id pid : ℕ)

/-- A public key of the LWE component is written as the matrix seed and the vectors `y i`. -/
def keyString (pk : Bits L.KeyPosition₂) := pk ∘ inl ∥ joined fun i => joined fun r b => pk (inr ((i, r), b))

/-- A ciphertext is written as the salt, the tag, the vectors `z j` and the vectors `b j`. -/
def ciphertextString (ct : Bits L.CiphertextPosition₂) :=
  let body j p b := ct (inr (inr ((j, p), b)))
  ct ∘ inl ∥ ct ∘ inr ∘ inl ∥ joined (fun j => joined (body j ∘ inl)) ∥ joined fun j => joined (body j ∘ inr)

/-- The key hash is a tree hash in domain 51. -/
def specifiedPkh (pk : Bits L.KeyPosition₂) : Bits (Fin 512) := treeHash 51 pid Fin.elim0 (L.keyString pk)

/-- The digest is a tree hash of the key hash and a core ciphertext, in domain 56. -/
def specifiedDigest (x : Bits (Fin 512 ⊕ L.CiphertextPosition₂)) : Bits (Fin 448) :=
  treeHash 56 pid (x ∘ inl) (L.ciphertextString (x ∘ inr))

/-- The first bytes of ShannonKEM's ciphertext, and a hash of the key and the ciphertext of the LWE component. -/
def specifiedAux (x : Bits (L.KeyPosition ⊕ L.CiphertextPosition)) : Bits (Fin (1024 - 2 * L.κ)) :=
  let ids := byte id ∥ byte pid
  let name := shake (byte 28 ∥ ids ∥ L.keyString (x ∘ inl ∘ inr))
  let hash := sha3_384 (byte 29 ∥ ids ∥ name ∥ L.ciphertextString (x ∘ inr ∘ inr))
  slice (concat (384 - L.κ) (bitAt (Params.saltOf (x ∘ inr ∘ inl))) (bitAt hash)) 0

end Level
end EitherKEM
