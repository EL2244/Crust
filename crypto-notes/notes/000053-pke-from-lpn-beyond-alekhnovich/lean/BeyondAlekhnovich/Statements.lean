import BeyondAlekhnovich.Definitions
import Shared.LinearAlgebra.Definitions.Growth

/-!
# The theorems

`Polynomially fun n S ε => P n S ε` says that, for every `c` and all large `n`, the claim `P` holds with the circuit
size `S = n ^ c` and the advantage `ε = 1 / n ^ c`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- **Theorem 1.2.** LPN at any inverse-polynomial noise rate gives perfectly correct public-key encryption that is
secure against chosen-plaintext attacks by circuits of polynomial size. -/
def EncryptionFromLPN : Prop :=
  ∀ δ > (0 : ℝ), LPN δ → ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))),
    Encryption.IsEfficient E ∧ (∀ n, (E n).Correct 0) ∧ Polynomially fun n => (E n).CPA

/-! ## The scheme behind it -/

/-- Section 2.2. With border noise of width below `N / 4`, decryption never fails, however large the array is. -/
def AlwaysCorrect : Prop :=
  ∀ (J N : ℕ) (D : Law (Fin (J + 1) → Mat N)),
    (∀ E ∈ D.support, ∃ u v, IsBorderNoise u v E ∧ 4 * (u + v) < N) → (scheme J N D).Correct 0

/-- In particular, decryption never fails with uniform noise. -/
def UniformSchemeCorrect : Prop := ∀ J N : ℕ, 0 < N → (uniformScheme J N).Correct 0

/-- Section 2.2. The scheme is secure with any noise that hides a secret of `J` bits. -/
def SecureIfNoiseHides : Prop :=
  ∀ (J N : ℕ → ℕ) (D : ∀ n, Law (Fin (J n + 1) → Mat (N n))), PolyBounded J → PolyBounded N →
    (Polynomially fun n => HidesSecret (D n) (J n)) → Polynomially fun n => (scheme (J n) (N n) (D n)).CPA

/-- With uniform noise, the three algorithms run in polynomial time. The sizes `J n` and `N n` are written in unary. -/
def UniformSchemeEfficient : Prop :=
  ∀ J N : ℕ → ℕ, PolyTime J → PolyTime N → Encryption.IsEfficient fun n => uniformScheme (J n) (N n)

/-- Section 2.3. The border needs both arms. If it consists of `u` rows only, then Gaussian elimination on `J N`
equations in `(J + 1) (u + 1)` unknowns finds the secret key. Each surplus equation halves the bound on its probability
of failure. -/
def OneArmFails : Prop :=
  ∀ J N u : ℕ → ℕ, PolyTime J → PolyTime N → PolyTime u →
    ∃ attack : ∀ n, (Fin (J n + 1) → Fin (J n) → Mat (N n)) → Str (J n), Efficient attack ∧
      ∀ n (D : Law (Fin (J n + 1) → Mat (N n))), (∀ E ∈ D.support, IsBorderNoise (u n) 0 E) →
        ((scheme (J n) (N n) D).gen.pr fun (pk, sk) => attack n pk ≠ sk) ≤ 2 ^ ((J n + 1) * (u n + 1)) / 2 ^ (J n * N n)

/-- **The heart of the proof.** Let each arm of the border be a fraction `1 / n ^ θ` of the side of the matrices. Then
there is one length `n ^ a` of secret that uniform border noise hides for every polynomial number `n ^ d` of matrices,
provided that the matrices are large enough.

This is Proposition 10.4, which the paper states for a fraction `O(1 / n)`. -/
def BorderNoiseHides : Prop :=
  ∀ δ > (0 : ℝ), LPN δ → ∀ θ : ℕ, ∃ a : ℕ, ∀ d : ℕ, ∀ᶠ m : ℕ in atTop,
    Polynomially fun n => HidesSecret (uniformBorder (n ^ d) (n ^ (m + θ)) (n ^ m) (n ^ m)) (n ^ a)

/-- Hence the scheme is secure at some polynomial sizes. -/
def SecureAtSomeSize : Prop :=
  ∀ δ > (0 : ℝ), LPN δ → ∃ a m : ℕ, Polynomially fun n => (uniformScheme (n ^ a) (n ^ m)).CPA

/-! ## One fixed scheme, and MinRank -/

/-- **Theorem 7.1(a).** One scheme serves for every `δ`: the one with uniform noise and `J = N`. The paper states this
for powers of two `N`. -/
def SquareSchemeSecure : Prop := ∀ δ > (0 : ℝ), LPN δ → Polynomially fun N => (uniformScheme N N).CPA

/-- **Theorem 7.1(b).** LPN implies that MinRank with `⌈N ^ x⌉` matrices and rank `⌈N ^ y⌉` is hard if `x + 2y > 2`. -/
def MinRankFromLPN : Prop :=
  ∀ δ > (0 : ℝ), LPN δ → ∀ x y : ℝ, 0 < x → 0 < y → y < 1 → 2 < x + 2 * y →
    Polynomially fun N => HidesSecret (uniformLowRank N ⌈(N : ℝ) ^ y⌉₊) ⌈(N : ℝ) ^ x⌉₊

/-- It is then also hard to find the planted combination. In both statements the case of interest is `x < 2`, where the
secret has fewer bits than a matrix has entries, and no other combination is likely to leave noise of low rank (see
`Sanity.lean`). -/
def SearchMinRankFromLPN : Prop :=
  ∀ δ > (0 : ℝ), LPN δ → ∀ x y : ℝ, 0 < x → 0 < y → y < 1 → 2 < x + 2 * y →
    Polynomially fun N => SecretIsHardToFind (uniformLowRank N ⌈(N : ℝ) ^ y⌉₊) ⌈(N : ℝ) ^ x⌉₊

end BeyondAlekhnovich
