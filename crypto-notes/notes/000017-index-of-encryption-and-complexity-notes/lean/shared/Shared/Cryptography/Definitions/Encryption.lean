import Shared.Cryptography.Definitions.Algorithms

/-!
# Public-key encryption

`Encryption` is a scheme at one value of the security parameter. The asymptotic notions are about a sequence of these.
-/

noncomputable section
namespace Cryptography
open Complexity

/-- A scheme with public keys `PK`, secret keys `SK`, messages `M` and ciphertexts `C`. Decryption may reject. -/
structure Encryption (PK SK M C : Type) where
  gen : Law (PK × SK)
  enc : PK → M → Law C
  dec : SK → C → Option M

namespace Encryption
variable {PK SK M C : Type} (E : Encryption PK SK M C)

/-! ## Correctness -/

/-- The probability that an encryption of `m` under the key pair `k` does not decrypt to `m`. -/
def error (k : PK × SK) (m : M) : ℝ := (E.enc k.1 m).pr fun c => E.dec k.2 c ≠ some m

/-- Each message, fixed before the keys are drawn, is decrypted correctly except with probability `δ`, over the keys and the
encryption. -/
def Correct (δ : ℝ) : Prop := ∀ m, (E.gen.ex fun k => E.error k m) ≤ δ

/-- Except with probability `δ`, the key pair is one that never errs. -/
def CorrectForMostKeys (δ : ℝ) : Prop := (E.gen.pr fun k => ∃ m, E.error k m ≠ 0) ≤ δ

/-! ## Security -/

/-- What an eavesdropper sees: a public key `pk`, and an encryption of `m pk`. -/
def view (m : PK → M) : Law (PK × C) := E.gen.bind fun k => (E.enc k.1 (m k.1)).map fun c => (k.1, c)

open Classical in
/-- The attacker's output in the adaptive chosen-ciphertext game with challenge bit `b`. Its first stage, `choose`, sees
the public key and outputs two messages and a state. Its second stage, `guess`, sees the state and an encryption `c` of
message number `b`. Both have a decryption oracle, but that of the second stage rejects `c`. -/
def ccaGame {State : Type} (choose : (C → Option M) → PK → (F2 → M) × State)
    (guess : (C → Option M) → State × C → F2) (b : F2) : Law F2 :=
  E.gen.bind fun k =>
    let chosen := choose (E.dec k.2) k.1
    (E.enc k.1 (chosen.1 b)).map fun c => guess (fun c' => if c' = c then none else E.dec k.2 c') (chosen.2, c)

variable [Bits PK] [Bits C]

/-- Given the public key, the encryptions of any two fixed messages are indistinguishable. For messages of one bit this
is security against chosen plaintexts. -/
def Hides (S : ℕ) (ε : ℝ) : Prop := ∀ m m' : M, (E.view fun _ => m) ≈[S, ε] E.view fun _ => m'

/-- Security against chosen plaintexts: a circuit chooses the two messages after seeing the public key. -/
def CPA [Bits M] (S : ℕ) (ε : ℝ) : Prop :=
  ∀ m m' : PK → M, HasCirc m S → HasCirc m' S → E.view m ≈[S, ε] E.view m'

/-- Security against adaptively chosen ciphertexts, when each stage of the attacker has size `S`. -/
def CCA [Bits M] (S : ℕ) (ε : ℝ) : Prop :=
  ∀ (σ : ℕ) (choose : _ → PK → _ × Str σ) guess, HasOracleCirc choose S → HasOracleCirc guess S →
    |(E.ccaGame choose guess 0).pr (· = 1) - (E.ccaGame choose guess 1).pr (· = 1)| ≤ ε

/-- All three algorithms have circuits of size `T`, which may hold advice, and keys and ciphertexts have at most `T` bits. -/
structure HasSize [Bits SK] [Bits M] (T : ℕ) : Prop where
  gen : HasRandomCirc (fun _ : Unit => E.gen) T
  enc : HasRandomCirc (Function.uncurry E.enc) T
  dec : HasCirc (Function.uncurry E.dec) T
  short : len PK ≤ T ∧ len SK ≤ T ∧ len C ≤ T

end Encryption

/-! ## Existence -/

/-- Key generation and encryption run in probabilistic polynomial time, and decryption in polynomial time. The time is
polynomial in `n` and the length of the input, which for encryption includes the message, so a statement has to bound its length. -/
structure Encryption.IsEfficient {PK SK M C : ℕ → Type} [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Coded (M n)]
    [∀ n, Coded (C n)] (E : ∀ n, Encryption (PK n) (SK n) (M n) (C n)) : Prop where
  gen : Samplable fun n => (E n).gen
  enc : PPT fun n => Function.uncurry (E n).enc
  dec : Efficient fun n => Function.uncurry (E n).dec

/-- **Public-key encryption exists:** some efficient scheme for one bit is correct and secure at the level `L`. The level
covers correctness too. At `AtSize (· ^ c)` this holds without any assumption, since the parties may take more time. -/
def EncryptionExists (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    Encryption.IsEfficient E ∧ L fun n S ε => (E n).Correct ε ∧ (E n).Hides S ε

/-- The same, again for one bit, with security against chosen ciphertexts and almost all keys free of errors. -/
def CCAEncryptionExists (L : Level) : Prop :=
  ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    Encryption.IsEfficient E ∧ L fun n S ε => (E n).CorrectForMostKeys ε ∧ (E n).CCA S ε

end Cryptography
