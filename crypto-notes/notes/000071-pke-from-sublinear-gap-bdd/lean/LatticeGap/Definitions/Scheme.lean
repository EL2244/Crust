import LatticeGap.Definitions.Algorithms
import Shared.Probability.Gaussian.Definitions
/-! # The encryption scheme (Construction 8.1) -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Matrix Real

/-! ## Parameters -/

/-- The side `k` of the public matrix. -/
def side (n : ℕ) : ℕ := n + ⌈3 * logb 2 n⌉₊

/-- The width `w = β √(2πq)` of the noise, where `β = √0.12 · m ^ (-1/4)` and `m = 2k`. -/
def width (n q : ℕ) : ℝ := √0.12 * (2 * side n : ℝ) ^ (-1 / 4 : ℝ) * √(2 * π * q)

/-- A prime between `2 ^ n` and `2 ^ (n + 1)`. -/
structure Modulus (n : ℕ) where
  val : ℕ
  prime : val.Prime
  lower : 2 ^ n ≤ val
  upper : val ≤ 2 ^ (n + 1)

instance {n : ℕ} (q : Modulus n) : NeZero q.val := ⟨q.prime.ne_zero⟩

/-- A polynomial-time procedure for choosing the modulus. Any one will do. -/
structure PrimeChoice where
  law : ∀ n, Law (Modulus n)
  efficient : NearlySamplable fun n => (law n).map fun q => Binary.mk q.val

/-! ## One exchange -/

/-- Vectors of `k` residues modulo `q`. -/
abbrev Vec (n q : ℕ) := Fin (side n) → ZMod q

/-- Square matrices of residues modulo `q`. -/
abbrev Mat (n q : ℕ) := Matrix (Fin (side n)) (Fin (side n)) (ZMod q)

/-- The law of `⌊c + z⌋` modulo `N`, where `z` is a real Gaussian of width `w`, that is, of variance `w² / 2π`. -/
def floorGaussian (N : ℕ) (c w : ℝ) : Law (ZMod N) :=
  lawMod N fun x => (ProbabilityTheory.gaussianReal c (w ^ 2 / (2 * π)).toNNReal).real {z | ⌊z⌋ = x}

/-- A vector of noise. -/
def noise (n q : ℕ) : Law (Vec n q) := (floorGaussian q 0 (width n q)).iid (Fin (side n))

variable {n q : ℕ}

/-- Alice's half: a public vector `b = e + As` and its secret `s`. -/
def alice (A : Mat n q) : Law (Vec n q × Vec n q) :=
  (noise n q).bind fun e => (noise n q).map fun s => (e + A *ᵥ s, s)

/-- Bob's half: `u = f + Aᵀr`, and the first eight binary digits of `⟨b, r⟩ / q + μ / 2 + o` modulo 1, where `o` is a
Gaussian of width `w / √q`. -/
def bob (A : Mat n q) (b : Vec n q) (μ : F2) : Law (Vec n q × ZMod 256) :=
  (noise n q).bind fun f => (noise n q).bind fun r =>
    (floorGaussian 256 (256 * ((b ⬝ᵥ r).val / q + μ.val / 2)) (256 * (width n q / √q))).map fun c => (f + Aᵀ *ᵥ r, c)

/-- An exchange votes for 1 if `c - ⟨s, u⟩ / q` modulo 1 lies in `[1/4, 3/4)`. -/
def votesOne (s u : Vec n q) (c : ZMod 256) : Bool :=
  let phase : ℚ := Int.fract ((c.val + 1 / 2) / 256 - (s ⬝ᵥ u).val / q)
  1 / 4 ≤ phase ∧ phase < 3 / 4

/-! ## The scheme

The modulus is part of the key, so keys and ciphertexts hold their residues as plain numbers, in binary. -/

/-- A vector as it is written down. -/
abbrev Row (n : ℕ) := Fin (side n) → Binary ℕ

def write (v : Vec n q) : Row n := fun i => ⟨(v i).val⟩

def read (q : ℕ) (v : Row n) : Vec n q := fun i => (v i).val

/-- The modulus `q`, the rows of `A`, and the vectors `bⱼ`. -/
abbrev PublicKey (n ℓ : ℕ) := Binary ℕ × (Fin (side n) → Row n) × (Fin ℓ → Row n)

/-- The modulus and the vectors `sⱼ`. -/
abbrev SecretKey (n ℓ : ℕ) := Binary ℕ × (Fin ℓ → Row n)

/-- The pairs `(uⱼ, cⱼ)`. -/
abbrev Ciphertext (n ℓ : ℕ) := Fin ℓ → Row n × ZMod 256

/-- **Construction 8.1:** `ℓ` independent exchanges that share a uniform matrix `A`, decrypted by a majority vote. -/
def scheme (P : PrimeChoice) (n ℓ : ℕ) : Encryption (PublicKey n ℓ) (SecretKey n ℓ) F2 (Ciphertext n ℓ) where
  gen := (P.law n).bind fun q => (unif (Mat n q.val)).bind fun A => ((alice A).iid (Fin ℓ)).map fun keys =>
    ((⟨q.val⟩, fun i => write (A i), fun j => write (keys j).1), (⟨q.val⟩, fun j => write (keys j).2))
  enc := fun (q, A, b) μ => Law.pi fun j =>
    (bob (.of fun i => read q.val (A i)) (read q.val (b j)) μ).map fun (u, c) => (write u, c)
  dec := fun (q, s) text =>
    let votes := Finset.univ.filter fun j => votesOne (read q.val (s j)) (read q.val (text j).1) (text j).2
    some (if ℓ < 2 * votes.card then 1 else 0)

/-- What the attacker sees: a public key and a ciphertext. -/
abbrev View (n ℓ : ℕ) := PublicKey n ℓ × Ciphertext n ℓ

/-- The law of a public key with an encryption of `μ`. -/
def view (P : PrimeChoice) (n ℓ : ℕ) (μ : F2) : Law (View n ℓ) := (scheme P n ℓ).view fun _ => μ

end LatticeGap
