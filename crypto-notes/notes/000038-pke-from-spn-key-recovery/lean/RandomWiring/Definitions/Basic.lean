import Mathlib
import Shared.Cryptography.Definitions.Encryption

/-!
# Words, key recovery and the conclusion

The notions that both ciphers need. Circuits (`HasCirc`), distributions (`Law`) and public-key encryption are those of
the shared library. Attackers are classical non-uniform circuits.
-/

noncomputable section
namespace RandomWiring
open Complexity Cryptography Filter

/-! ## Words -/

/-- The words of a cipher: a finite field whose elements are strings of `width` bits and whose addition is XOR. -/
class Words (F : Type) extends Field F, Fintype F where
  [decEq : DecidableEq F]
  width : ℕ
  toBits : F ≃+ Str width

export Words (width toBits)
attribute [instance_reducible, instance] Words.decEq

/-- A circuit reads a word as its `width` bits. -/
instance Words.bits {F : Type} [Words F] : Bits F := ⟨Fin (width F), fun i x => toBits x i⟩

/-! ## Key recovery -/

section
variable {K X : Type} [Bits K] [Bits X] [Finite X] [Nonempty X]

/-- For the cipher `E` on `n` bits, the two keys encrypt all but a fraction `1 / n` of the plaintexts alike. -/
def ApproxEquivalent (E : K → X → X) (k' k : K) : Prop := ((unif X).pr fun x => E k' x ≠ E k x) ≤ 1 / len X

/-- No circuit of size `Z` recovers the key, up to approximate equivalence, with probability above `δ`. Its input is the
codebook `E k`, the list of all ciphertexts. The few entries that it is wired to are its chosen plaintexts. -/
def KeyRecoveryHard (E : K → X → X) (keys : Law K) (Z : ℕ) (δ : ℝ) : Prop :=
  ∀ A : (X → X) → K, HasCirc A Z → (keys.pr fun k => ApproxEquivalent E (A (E k)) k) ≤ δ

end

/-! ## Sizes -/

/-- The size `2 ^ n ^ s`, for attacks on a cipher with `n` bits. -/
def subexp (s : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ (n : ℝ) ^ s⌋₊

/-- The size `2 ^ (log t) ^ β`, for attacks on a public-key scheme with the security parameter `t`. -/
def quasiPoly (β : ℝ) (t : ℕ) : ℕ := ⌊(2 : ℝ) ^ Real.logb 2 t ^ β⌋₊

/-- For some `C`, the set meets the interval from `y` to `y ^ C` for all large `y`. -/
def HasPolynomialGaps (N : Set ℕ) : Prop := ∃ C : ℕ, ∀ᶠ y in atTop, ∃ n ∈ N, y ≤ n ∧ n ≤ y ^ C

/-! ## The conclusion

The shared library's `CCAEncryptionExists (AtSize Z)` says that some `E : BitEncryption` has `E.Correct t (Z t)` and
`E.Secure t (Z t)` for all large `t`. We name these parts because one theorem gives security only for some `t`. -/

/-- A polynomial-time public-key scheme for messages of one bit. -/
structure BitEncryption where
  (publicKeyLength secretKeyLength ciphertextLength : ℕ → ℕ)
  scheme : ∀ t, Encryption (Str (publicKeyLength t)) (Str (secretKeyLength t)) F2 (Str (ciphertextLength t))
  efficient : Encryption.IsEfficient scheme

/-- At the security parameter `t`, all keys but a fraction `1 / Z` never err. -/
def BitEncryption.Correct (E : BitEncryption) (t Z : ℕ) : Prop := (E.scheme t).CorrectForMostKeys (1 / Z)

/-- At the security parameter `t`, adaptive chosen-ciphertext attacks of size `Z` have advantage at most `1 / Z`. -/
def BitEncryption.Secure (E : BitEncryption) (t Z : ℕ) : Prop := (E.scheme t).CCA Z (1 / Z)

end RandomWiring
