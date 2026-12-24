import Mathlib
import Shared.Complexity.Definitions.CircuitClasses
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.KEM
import Shared.Cryptography.Definitions.KeyAgreement
import Shared.Cryptography.Definitions.Obfuscation
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# Definitions (Sections 4 and 7)

Schemes, their errors and their security are those of the shared library. Honest parties are Turing machines with fair
coins, which get the security parameter `n` in unary and nothing else: no advice and no setup. Attackers are circuits.

A *level* `L` says which attackers a scheme resists. The paper's "`s`-secure" is the level `AtSize s`: for all large `n`,
circuits of size `s n` have advantage at most `1 / s n`. The library also has `Polynomially` and `Subexponentially`.

A *faulty* scheme is one that we are given, which fails up to a quarter of the time. A *perfect* one is what we want.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter

/-! ## Amounts of hardness -/

/-- For some `ε > 0`, attackers of size `2 ^ (ε n)` have advantage at most `2 ^ (-ε n)`. -/
def Exponentially : Level := fun P => ∃ ε : ℝ, 0 < ε ∧ AtSize (fun n => 2 ^ ⌊ε * n⌋₊) P

/-- A size bound is nondecreasing, lies between `n` and `2 ^ n`, and can be written down in binary in time `poly(n)`. -/
structure SizeBound (s : ℕ → ℕ) : Prop where
  monotone : Monotone s
  between : ∀ᶠ n in atTop, n ≤ s n ∧ s n ≤ 2 ^ n
  computable : PolyTime fun n => Binary.mk (s n)

/-- The paper's `s_c(n) = ⌊s(⌊n^(1/c)⌋)^(1/c)⌋`: what is left of the security `s` after a reduction with polynomial loss. -/
def afterLoss (s : ℕ → ℕ) (c n : ℕ) : ℕ := Nat.nthRoot c (s (Nat.nthRoot c n))

/-- After any polynomial loss, `s` applied twice is still at least exponential. -/
def SuperHalfExponential (s : ℕ → ℕ) : Prop := ∀ c ≥ 1, ∀ᶠ n in atTop, 2 ^ n ≤ afterLoss s c (afterLoss s c n)

/-- The assumption of Impagliazzo and Wigderson: some language that is decidable in time `2 ^ O(ℓ)` has no circuit of size
`2 ^ (ε ℓ)`, at any large length `ℓ`. -/
def ERequiresExponentialCircuits : Prop :=
  ∃ A ∈ Complexity.E, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ ℓ : ℕ in atTop, ¬InSize .binary (atLength A ℓ) (2 ^ ⌊ε * ℓ⌋₊)

/-! ## Commitments -/

/-- There is a **non-interactive commitment** to a bit. No message can be opened to both 0 and 1, and circuits of polynomial
size cannot tell which bit a message holds. -/
def CommitmentExists : Prop :=
  ∃ (r m : ℕ → ℕ) (commit : ∀ n, F2 → Str (r n) → Str (m n)),
    PolyTime r ∧ Efficient (fun n => Function.uncurry (commit n)) ∧
    (∀ n k k', commit n 0 k ≠ commit n 1 k') ∧
    Indistinguishable (fun n => law (commit n 0)) fun n => law (commit n 1)

/-! ## Public-key encryption -/

/-- Some encryption scheme, for plaintexts of at least one bit, fails with probability at most 1/4 and hides any two fixed
plaintexts at the level `L`. The probability includes the choice of the keys. -/
def FaultyEncryptionExists (L : Level) : Prop :=
  ∃ (p s m c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str (m n + 1)) (Str (c n))),
    PolyTime m ∧ Encryption.IsEfficient E ∧ (∀ᶠ n in atTop, (E n).Correct (1 / 4)) ∧ L fun n => (E n).Hides

/-- For plaintexts of any polynomial length, some encryption scheme never fails and is secure against chosen plaintexts. -/
def PerfectEncryptionExists : Prop :=
  ∀ m : ℕ → ℕ, PolyTime m → ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) (Str (m n)) (Str (c n))),
    Encryption.IsEfficient E ∧ (∀ n, (E n).Correct 0) ∧ Polynomially fun n => (E n).CPA

/-! ## Key encapsulation -/

/-- Some key encapsulation mechanism, for keys of at least one bit, fails with probability at most 1/4 and is secure at the
level `L`. -/
def FaultyKEMExists (L : Level) : Prop :=
  ∃ (p s c k : ℕ → ℕ) (E : ∀ n, KEM (Str (p n)) (Str (s n)) (Str (c n)) (Str (k n + 1))),
    KEM.IsEfficient E ∧ (∀ᶠ n in atTop, (E n).error ≤ 1 / 4) ∧ L fun n => (E n).CPA

/-- For keys of any polynomial length, some key encapsulation mechanism never fails and is secure. -/
def PerfectKEMExists : Prop :=
  ∀ k : ℕ → ℕ, PolyTime k → ∃ (p s c : ℕ → ℕ) (E : ∀ n, KEM (Str (p n)) (Str (s n)) (Str (c n)) (Str (k n))),
    KEM.IsEfficient E ∧ (∀ n, (E n).error = 0) ∧ Polynomially fun n => (E n).CPA

/-! ## Key agreement -/

/-- All the messages of a protocol, together with the key of the party who sent the last one. Alice speaks first. -/
def lastSession {A B M K : Type} (P : Protocol A B M K) : Law ((Fin P.messages → M) × K) :=
  P.secretA.bind fun a => P.secretB.map fun b =>
    (P.view a b, if P.messages % 2 = 1 then P.keyA a (P.transcript a b) else P.keyB b (P.transcript a b))

/-- Some protocol with `μ` messages, for keys of at least one bit, fails with probability at most 1/4. At the level `L`, the
key of the last speaker looks uniform to an eavesdropper. -/
def FaultyKeyAgreementIn (μ : ℕ → ℕ) (L : Level) : Prop :=
  ∃ (a b m k : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) (Str (k n + 1))),
    Protocol.IsEfficient P ∧ (∀ᶠ n in atTop, (P n).messages ≤ μ n) ∧ (∀ᶠ n in atTop, (P n).error ≤ 1 / 4) ∧
    L fun n => PseudorandomGiven (lastSession (P n))

/-- For keys of any polynomial length, some protocol with `μ` messages never fails and is secure. -/
def PerfectKeyAgreementIn (μ : ℕ → ℕ) : Prop :=
  ∀ k : ℕ → ℕ, PolyTime k → ∃ (a b m : ℕ → ℕ) (P : ∀ n, Protocol (Str (a n)) (Str (b n)) (Str (m n)) (Str (k n))),
    Protocol.IsEfficient P ∧ (∀ᶠ n in atTop, (P n).messages ≤ μ n) ∧ (∀ n, (P n).error = 0) ∧
    Polynomially fun n => (P n).Secure

/-! ## Obfuscation -/

/-- Some indistinguishability obfuscator, for circuits with one output, is wrong with probability at most 1/4 on each circuit
and each input. Its perfect counterpart is the library's `PerfectObfuscationExists`. -/
def FaultyObfuscationExists : Prop :=
  ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n 1 (Str (p n))),
    Obfuscator.IsEfficient O ∧
    (∀ᶠ n in atTop, ∀ C x, (((O n).obf C).pr fun program => (O n).eval program x ≠ C.run x) ≤ 1 / 4) ∧
    Polynomially fun n => (O n).Hides

end PerfectCorrectness
