import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# The assumption, border noise and the scheme

Distributions (`Law`), circuits, polynomial time, LPN and public-key encryption are those of the shared library.
Matrices, their rank and the field `F2 = ZMod 2` are Mathlib's.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography

/-- **The assumption LPN(δ)** (Definition 1.1). For every constant `b`, circuits of size polynomial in `k` have a
negligible advantage in telling `k ^ b` samples of dimension `k` and noise rate `k ^ (-δ)` from uniform strings. -/
def LPN (δ : ℝ) : Prop := DecisionLPN Polynomially fun k => (k : ℝ) ^ (-δ)

/-- Binary matrices of size `N × N`. -/
abbrev Mat (N : ℕ) : Type := Matrix (Fin N) (Fin N) F2

/-- The linear combination `T(s)` of a list `T` of vectors. -/
def combine {κ V : Type} [Fintype κ] [AddCommGroup V] [Module F2 V] (T : κ → V) (s : κ → F2) : V := ∑ i, s i • T i

/-! ## Noise -/

/-- The family `E` is **border noise** with arms `u` and `v`: in some pair of bases, all its members vanish outside the
first `u` rows and the first `v` columns. Equivalently, they have the following form. The *width* of the noise is
`u + v`. -/
def IsBorderNoise {J N : ℕ} (u v : ℕ) (E : Fin J → Mat N) : Prop :=
  ∃ (P₁ : Matrix (Fin N) (Fin u) F2) (P₂ : Matrix (Fin v) (Fin N) F2),
    ∀ j, ∃ (Q₁ : Matrix (Fin u) (Fin N) F2) (Q₂ : Matrix (Fin N) (Fin v) F2), E j = P₁ * Q₁ + Q₂ * P₂

/-- Border noise with `J` members and arms `u` and `v`, all of whose factors are uniform and independent. -/
def uniformBorder (J N u v : ℕ) : Law (Fin J → Mat N) := do
  let P₁ ← unif (Matrix (Fin N) (Fin u) F2)
  let P₂ ← unif (Matrix (Fin v) (Fin N) F2)
  let Q₁ ← unif (Fin J → Matrix (Fin u) (Fin N) F2)
  let Q₂ ← unif (Fin J → Matrix (Fin N) (Fin v) F2)
  pure fun j => P₁ * Q₁ j + Q₂ j * P₂

/-- The noise of MinRank: a product of two uniform matrices with inner dimension `r`. -/
def uniformLowRank (N r : ℕ) : Law (Mat N) := do
  let L ← unif (Matrix (Fin N) (Fin r) F2)
  let R ← unif (Matrix (Fin r) (Fin N) F2)
  pure (L * R)

/-- The noise `D` **hides a secret** of `K` bits (condition (2.2)): circuits of size `S` have advantage at most `ε` in
telling `(T, T(s) + E)` from uniform, where `T` and `s` are uniform, `E` is drawn from `D`, and all are independent. -/
def HidesSecret {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Bits V] (D : Law V) (K S : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom (do
    let T ← unif (Fin K → V)
    let s ← unif (Str K)
    let E ← D
    pure (T, combine T s + E)) S ε

/-- The search form: given `(T, T(s) + E)` as above, circuits of size `S` find `s` with probability at most `ε`. -/
def SecretIsHardToFind {V : Type} [AddCommGroup V] [Module F2 V] [Finite V] [Bits V] (D : Law V) (K S : ℕ) (ε : ℝ) : Prop :=
  Unpredictable (do
    let T ← unif (Fin K → V)
    let s ← unif (Str K)
    let E ← D
    pure ((T, combine T s + E), s)) S ε

/-! ## The scheme -/

/-- **The scheme** (Construction 2.1) with the noise `D`. The public key is a `J × J` array of `N × N` matrices with one
extra row, which has the number 0. A ciphertext is one more column. -/
def scheme (J N : ℕ) (D : Law (Fin (J + 1) → Mat N)) :
    Encryption (Fin (J + 1) → Fin J → Mat N) (Str J) F2 (Fin (J + 1) → Mat N) where
  gen := do
    let T ← unif (Fin J → Fin J → Mat N)
    let s ← unif (Str J)
    let E ← D
    pure (Fin.cons (combine T s + Fin.tail E) T, s)
  enc T μ := do
    let z ← unif (Str J)
    let E' ← D
    pure fun i => combine (T i) z + E' i + if i = 0 then μ • 1 else 0
  dec s C := some (if 2 * (C 0 + combine (Fin.tail C) s).rank < N then 0 else 1)

/-- The scheme with uniform border noise, each of whose arms is `N / 32` wide. -/
def uniformScheme (J N : ℕ) := scheme J N (uniformBorder (J + 1) N (N / 32) (N / 32))

end BeyondAlekhnovich
