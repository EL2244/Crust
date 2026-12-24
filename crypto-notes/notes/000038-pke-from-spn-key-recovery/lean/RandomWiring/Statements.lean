import RandomWiring.Definitions.Admissible
import RandomWiring.Definitions.Network
import RandomWiring.Definitions.RandomMatrix

/-! # The theorems of "Public-Key Encryption from Key Recovery for an Ordinary Cipher" -/

namespace RandomWiring.Statements
open Complexity Cryptography Filter

/-! ## The substitution-permutation network -/

/-- **The headline,** a special case of Theorem 1.1. If finding the key of the cipher with `8 log n` rounds takes
circuits of size `2 ^ n ^ 0.51`, then public-key encryption exists, with the textbook security against chosen
ciphertexts. -/
def Headline : Prop :=
  ∀ (F : Type) [Words F] (a : ℕ) (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F), Admissible S M →
    HardAtExponent S M (fun h => ⌈8 * Real.logb 2 (blockLength F a h)⌉₊) 0.51 → CCAEncryptionExists Polynomially

/-- **Theorem 1.1.** Let `(S, M)` be admissible, and let the number of rounds be at least `2 D` and at most `O(log n)`.
If key recovery is hard at an exponent `s > 0`, then for every `β` some polynomial-time public-key scheme resists
chosen-ciphertext attacks of size `2 ^ (log t) ^ β` for infinitely many `t`, and for all large `t` if `s > 1/2`. -/
def EncryptionFromKeyRecovery : Prop :=
  ∀ (F : Type) [Words F] (a : ℕ) (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (r : ℕ → ℕ) (C s : ℝ),
    Admissible S M → (∀ᶠ h in atTop, 2 * diffusion a h ≤ r h ∧ r h ≤ C * Real.logb 2 (blockLength F a h)) →
    0 < s → HardAtExponent S M r s →
    ∀ β, ∃ E : BitEncryption, (∀ᶠ t in atTop, E.Correct t (quasiPoly β t)) ∧
      (∃ᶠ t in atTop, E.Secure t (quasiPoly β t)) ∧ (1 / 2 < s → ∀ᶠ t in atTop, E.Secure t (quasiPoly β t))

/-- **Theorem 9.6,** the general form, for any key schedule, any distribution of the key, five random constants, and
block lengths, counted in columns, with polynomial gaps. For all large `t`: the scheme is correct; if it is not secure
at `t`, then it is secure in a long range of later parameters; and it is secure if `s > 1/2`. -/
def EncryptionFromAnyKeySchedule : Prop :=
  ∀ (F : Type) [Words F] (a : ℕ) (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F) (s ε : ℝ) (C₀ : ℕ),
    Admissible S M → 0 < s → s < 1 → 0 < ε → HasPolynomialGaps {h | SomeCipherIsHard S M s ε C₀ h} →
    ∀ β, 1 ≤ β → ∃ (E : BitEncryption) (C : ℕ), ∀ᶠ t : ℕ in atTop,
      E.Correct t (quasiPoly β t) ∧
      (¬E.Secure t (quasiPoly β t) → ∀ t' : ℕ,
        Real.logb 2 t ^ C ≤ Real.logb 2 t' → Real.logb 2 t' ≤ 2 ^ √(Real.logb 2 t) → E.Secure t' (quasiPoly β t')) ∧
      (1 / 2 < s → E.Secure t (quasiPoly β t))

/-- **Proposition 16.2.** The one condition of admissibility that is not evidently finite follows from two that are. -/
def FiniteTest : Prop :=
  ∀ (F : Type) [Words F] (a : ℕ) (S : Equiv.Perm F) (M : Matrix (Fin a) (Fin a) F),
    3 ≤ a → IsMDS M → Planes S M → ZeroSum S M → Quartets S M

/-- **Example 16.3.** Write the coefficients of a word in `F₂[x] / (x⁴ + x + 1)` as a hexadecimal digit. An S-box and a
matrix that are given by tables are admissible, and so is inversion, `Equiv.inv F` with `0⁻¹ = 0`, together with a
circulant matrix. Both pairs also meet the two conditions of the finite test. -/
def ExamplesAreAdmissible : Prop :=
  ∃ (F : Type) (_ : Words F) (x : F) (S : Equiv.Perm F), width F = 4 ∧ x ^ 4 + x + 1 = 0 ∧
    let word (digit : ℕ) : F := ∑ i : Fin 4, if digit.testBit i then x ^ i.val else 0
    let Passes (S : Equiv.Perm F) (M : Matrix (Fin 3) (Fin 3) F) : Prop := Admissible S M ∧ Planes S M ∧ ZeroSum S M
    (∀ d : Fin 16, S (word d) = word (![1, 8, 6, 5, 0xf, 7, 0xa, 3, 4, 0xc, 2, 0xd, 0xb, 0xe, 9, 0] d)) ∧
      Passes S (!![4, 8, 9; 5, 7, 4; 4, 7, 0xf].map word) ∧
      Passes (Equiv.inv F) (!![1, 2, 0xa; 0xa, 1, 2; 2, 0xa, 1].map word)

/-! ## One random matrix -/

/-- **Theorem 1.2.** A cipher on `m` words adds the key, inverts each word, multiplies by a public random matrix, and
ends with any shallow rounds that are easy to invert. If its key is hard to find in size `2 ^ n ^ s` for some `s > 0`,
then for every `β` some polynomial-time public-key scheme resists chosen-ciphertext attacks of size
`2 ^ (log t) ^ β`. -/
def EncryptionFromRandomMatrix : Prop :=
  ∀ (F : Type) [Words F] (G : ∀ m, (Fin m → F) → Equiv.Perm (Fin m → F)) (c : ℕ) (s : ℝ), 3 ≤ width F → 0 < s →
    (∀ᶠ m in atTop, Shallow (G m) c ∧ EasyToInvert (G m) c ∧
      HidesKey (matrixCipher (Equiv.inv F) (G m)) (invertibleMatrix F m) (unif _) (subexp s (m * width F))) →
    ∀ β, CCAEncryptionExists (AtSize (quasiPoly β))

/-- **Theorem 17.2,** the general form, for any S-box whose moves differ, one matrix for each column of at least `n ^ ε`
words, any distribution of the key, and block lengths with polynomial gaps. The later rounds have to be shallow only if
there are natural properties. -/
def EncryptionFromRandomColumns : Prop :=
  ∀ (F : Type) [Words F] (S : Equiv.Perm F) (c : ℕ) (s ε : ℝ), 3 ≤ width F → MovesDiffer S → 0 < s → 0 < ε →
    HasPolynomialGaps (hardLengths S c s ε) → ∀ β, CCAEncryptionExists (AtSize (quasiPoly β))

end RandomWiring.Statements
