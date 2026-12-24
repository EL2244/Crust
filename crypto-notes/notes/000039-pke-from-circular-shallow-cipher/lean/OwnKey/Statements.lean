import OwnKey.Definitions

/-! # The theorems

Each result is a proposition here, and `OwnKey.Main` has or imports its proof. One constant c serves for "polynomial
size", which is size n^c, and for "shallow", which is depth c log n.

Results about the assumptions themselves are in `OwnKey.Statements.Assumptions`. -/

namespace OwnKey.Statements
open Complexity Cryptography Filter

/-! ## With a circular assumption -/

/-- **Theorem 1.1.** Let E be a cipher or keyed function of polynomial size, one of whose output bits is shallow for
every fixed key. If its counter mode is circular secure at some exponent s > 0, then PKE(β) holds for every β. -/
def EncryptionFromCounterMode : Prop :=
  ∀ (N : BlockLengths) (m : ℕ → ℕ) (E : (n : ℕ) → Key (m n) n → Str n → Str n) (c : ℕ), ∀ s > 0,
    (∀ᶠ n in N.large, m n ≤ n ^ c ∧ HasCirc (Function.uncurry (E n)) (n ^ c)) →
    (∀ᶠ n in N.large, ∃ j, ∀ k, HasDepth (fun x => E n k x j) (c * n.log2)) →
    (∀ᶠ n in N.large, CircularSecure (E n) (subexponential s n) (1 / 3)) →
    ∀ β, PKE β

/-- **Corollary 8.3.** If some hash function for free-XOR garbling is shallow and subexponentially secure, then PKE(β)
holds for every β. -/
def EncryptionFromHashFunction : Prop :=
  ∀ (N : BlockLengths) (H : (n : ℕ) → Str n → Str n) (c : ℕ), ∀ s > 0,
    (∀ᶠ n in N.large, ∀ j, HasDepth (fun x => H n x j) (c * n.log2)) →
    (∀ᶠ n in N.large, CircularCorrelationRobust (H n) (subexponential s n)) →
    ∀ β, PKE β

/-! ## Without one -/

/-- **Theorem 1.2.** Let P and its inverse have polynomial size, and let the least significant output bit of P be
shallow. If the mixed cipher is pseudorandom at some exponent s > 0, then PKE(β) holds for every β. -/
def EncryptionFromMixedCipher : Prop :=
  ∀ (N : BlockLengths) (P : (n : ℕ) → Equiv.Perm (Str n)) (c : ℕ), ∀ s > 0,
    (∀ᶠ n in N.large, HasCirc (P n) (n ^ c) ∧ HasCirc (P n).symm (n ^ c)) →
    (∀ᶠ n in N.large, ∀ pos : 0 < n, HasDepth (fun x => P n x ⟨0, pos⟩) (c * n.log2)) →
    (∀ᶠ n in N.large, MixedCipherIsPseudorandom (P n) (subexponential s n)) →
    ∀ β, PKE β

/-- **Theorem 1.3.** Let P and its inverse have polynomial size and any depth, and let Z grow faster than every
polynomial. If key recovery for the mixed cipher is Z-hard, then some secret-key scheme of polynomial size is affine-KDM
secure against size Z^Ω(1). -/
def KDMFromKeyRecovery : Prop :=
  ∀ (N : BlockLengths) (P : (n : ℕ) → Equiv.Perm (Str n)) (c : ℕ) (Z : ℕ → ℕ), Shared.Superpolynomial Z →
    (∀ᶠ n in N.large, HasCirc (P n) (n ^ c) ∧ HasCirc (P n).symm (n ^ c)) →
    (∀ᶠ n in N.large, KeyRecoveryIsHard (P n) (Z n)) →
    ∃ d : ℕ, ∃ δ > (0 : ℝ), ∀ᶠ n in N.large, ∃ S : SecretKeyScheme (n ^ d), S.AffineKDMSecure ⌊(Z n : ℝ) ^ δ⌋₊

/-- **Corollary 9.5.** Suppose that some shallow keyed function is subexponentially pseudorandom. Let P and its inverse
have polynomial size and any depth, and let γ > 1. If key recovery for the mixed cipher is 2^((log n)^γ)-hard, then
PKE(β) holds for all β < γ. -/
def EncryptionFromKeyRecovery : Prop := ShallowPseudorandomFunctionExists →
  ∀ (N : BlockLengths) (P : (n : ℕ) → Equiv.Perm (Str n)) (c : ℕ), ∀ γ > 1,
    (∀ᶠ n in N.large, HasCirc (P n) (n ^ c) ∧ HasCirc (P n).symm (n ^ c)) →
    (∀ᶠ n in N.large, KeyRecoveryIsHard (P n) (quasiPolynomial γ n)) →
    ∀ β < γ, PKE β

/-- **Lemma 9.2: the carry gives an AND gate.** Let P have size T ≥ max(n, 2). One circuit of size O(T), which does not
know the key, turns two bits, their labels and four random plaintext–ciphertext pairs into a uniform public string ρ and
a label of the AND of the bits. The point is that the mask of this label, `andMask P K₁ K₂ ρ`, does not depend on the
bits. The statistical error is at most 2k'/2^n. This is useful only for small k', but there are enough such keys. -/
def CarryGivesAndGate : Prop :=
  ∃ c : ℕ, ∀ (n T : ℕ) (P : Equiv.Perm (Str n)), max n 2 ≤ T → HasCirc P T →
    ∃ gate : (F2 × F2) × (Str n × Str n) × (Fin 4 → Str n × Str n) → (Fin 4 → Str n) × Str n,
      HasCirc gate (c * T) ∧ ∀ (k k' K₁ K₂ : Str n) (b₁ b₂ : F2),
        statDist
          ((examples 4 (mixedCipher P (k, k'))).map fun pairs => gate ((b₁, b₂), (K₁ + b₁ • k, K₂ + b₂ • k), pairs))
          (law fun ρ => (ρ, andMask P K₁ K₂ ρ + (b₁ * b₂) • k)) ≤ 2 * num k' / 2 ^ n

/-! ## The conclusion, in the usual words -/

/-- For β > 1, PKE(β) implies that public-key encryption exists in the usual sense, in which attackers of polynomial
size have negligible advantage. This holds against chosen plaintexts and against chosen ciphertexts. -/
def PublicKeyEncryptionInTheUsualSense : Prop :=
  ∀ β > 1, PKE β → EncryptionExists Polynomially ∧ CCAEncryptionExists Polynomially

end OwnKey.Statements
