import Mathlib
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Probability.Entropy.Definitions
import Shared.Probability.Fourier.Definitions
import Shared.LinearAlgebra.Definitions.Matrices

/-!
# Definitions

From the shared library:

* `Law X` is a probability distribution on `X`, with probabilities `μ.pr E` and means `μ.ex φ`;
* `Str n` is `F₂ⁿ`, `fixedWeight n t` is a uniform string of weight `t`, and `bitSign b` is `(-1)ᵇ`;
* `μ.bias a` is the mean of `(-1)^⟨a, x⟩` for `x ∼ μ`, `C.perp` is the dual of the code `C`, and `binaryEntropy` is in bits;
* `HasCirc f T` says that a circuit with at most `T` two-input gates computes `f`;
* `Unpredictable μ T ε` says that no such circuit finds `y` from `x` with probability above `ε`, for `(x, y) ∼ μ`;
* `μ ≈[T, ε] ν` says that no such circuit tells `μ` from `ν` with advantage above `ε`;
* `Polynomially P` says that for every `c`, the claim `P n T ε` holds with `T = n^c` and `ε = n^(-c)` for all large `n`, and
  `InfinitelyOften P` says the same for infinitely many `n`.

The security parameter `λ` is written `lam`.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Filter Matrix Real

/-! ## Circuits and hard problems -/

/-- A randomized circuit is any distribution on circuits, each of which has its coins wired in. -/
abbrev Randomized (X Y : Type) := Law (X → Y)

/-- Whatever its coins, the circuit has at most `S` gates. -/
def HasGates {X Y : Type} [Bits X] [Bits Y] (C : Randomized X Y) (S : ℕ) : Prop := ∀ f ∈ C.support, HasCirc f S

/-- `λ` bits of security: circuits with `T` gates achieve at most `T / 2^λ`. Here `P T ε` is a claim that circuits with `T`
gates have success probability, advantage or correlation at most `ε`. -/
def BitSecure (lam : ℝ) (P : ℕ → ℝ → Prop) : Prop := ∀ T : ℕ, 1 ≤ T → P T (T / 2 ^ lam)

/-- The decoding problem `SD(n, r, t)`. The instance is `(H, H e)` and the answer is `e`, for a uniform `r × n` matrix `H` and
a uniform `e` of weight `t`. -/
def SD (n r t : ℕ) : Law ((Matrix (Fin r) (Fin n) F2 × Str r) × Str n) := syndromeDecoding r (fixedWeight n t)

/-- **Low-noise LPN.** For some `ε > 0`, circuits of polynomial size have a negligible chance to solve LPN with `d` unknowns,
`d³` samples and noise rate `d^(-1/2-ε)`. -/
def LowNoiseLPN : Prop := ∃ ε : ℝ, 0 < ε ∧ Polynomially fun d => (lpn d (d ^ 3) ((d : ℝ) ^ (-1 / 2 - ε))).SearchHard

/-- **Prange's exponent is optimal** (Remark A.12). At rate one half and length `Θ(t²)`, telling an instance with `t` errors
from a uniform pair has `(1 - o(1)) t` bits of security. This is used only to show that the bound is tight. -/
def PrangeOptimal : Prop :=
  ∀ (C : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ k, t ^ 2 ≤ C * k → k ≤ C * t ^ 2 →
    BitSecure ((1 - ε) * t) fun T η => (SD (2 * k) k t).map Prod.fst ≈[T, η] unif _

/-! ## The count (Section 2) -/

/-- `p(θ)`, the chance that a shared bit is wrong when two error vectors meet in `θ` positions on average. -/
def flipRate (θ : ℝ) : ℝ := (1 - exp (-2 * θ)) / 2

/-- The capacity of the binary symmetric channel that flips a bit with probability `p`. -/
def capacity (p : ℝ) : ℝ := 1 - binaryEntropy p

/-- The size of a public key and a ciphertext according to the count (2.2), in units of `λ^(5/2)` bits. -/
def count (θ : ℝ) : ℝ := 1 / (θ * √(capacity (flipRate θ)))

/-- Condition (A.2): the sphere-packing bound allows `α λ` bits, each flipped with probability `p`, to carry a key of `λ` bits
with failure probability `2^(-φ λ)`. The library's `binaryKL` is in nats, hence the division. -/
def SpherePacking (φ α p : ℝ) : Prop :=
  ∃ p', p ≤ p' ∧ p' < 1 / 2 ∧ 1 ≤ α * capacity p' ∧ φ ≤ α * (binaryKL p' p / log 2)

/-- The constant `c(φ)` of the size bound at failure probability `2^(-φ λ)`. -/
def sizeConstant (φ : ℝ) : ℝ := sInf {x | ∃ α θ : ℝ, 0 < α ∧ 0 < θ ∧ SpherePacking φ α (flipRate θ) ∧ x = √α / θ}

/-! ## Alekhnovich-type KEMs (Section 3 and Definition A.1) -/

/-- The parameters of Alekhnovich's exchange. The recipient has `ℓA` error vectors of weight `tA`, whose syndromes have `kA`
bits. The sender has `ℓB` of weight `tB`, whose syndromes have `kB` bits. -/
structure Exchange where
  (kA kB ℓA ℓB tA tB : ℕ)

namespace Exchange

/-- The exchange of Section 3, with a square matrix and one weight. -/
abbrev square (k ℓA ℓB t : ℕ) : Exchange := ⟨k, k, ℓA, ℓB, t, t⟩

variable (P : Exchange)

/-- The length of an error vector. -/
abbrev n : ℕ := P.kA + P.kB

/-- The limits that Definition A.1 puts on the parameters. -/
structure Admissible : Prop where
  positive : 0 < P.ℓA ∧ 0 < P.ℓB ∧ 0 < P.tA ∧ 0 < P.tB
  weights : 4 * P.tA ≤ P.n ∧ 4 * P.tB ≤ P.n
  vectors : 2 * P.ℓA ≤ P.kA ∧ 2 * P.ℓA ≤ P.kB ∧ 2 * P.ℓB ≤ P.kA

/-- The public matrix `A`. -/
abbrev Setup := Matrix (Fin P.kA) (Fin P.kB) F2

/-- A table has one bit for every pair of error vectors. It is a list of columns, one for each vector of the sender's. -/
abbrev Table := Fin P.ℓB → Str P.ℓA

/-- The recipient's error vectors `eᵢ = (uᵢ, vᵢ)`. -/
def recipientErrors : Law (Fin P.ℓA → Str P.n) := (fixedWeight P.n P.tA).iid _

/-- The sender's error vectors `fⱼ = (wⱼ, xⱼ)`. -/
def senderErrors : Law (Fin P.ℓB → Str P.n) := (fixedWeight P.n P.tB).iid _

/-- The first `kA` bits of an error vector. -/
def front (e : Str P.n) : Str P.kA := e ∘ Fin.castAdd P.kB

/-- The last `kB` bits of an error vector. -/
def back (e : Str P.n) : Str P.kB := e ∘ Fin.natAdd P.kA

/-- The public key: the recipient's syndromes `yᵢ = uᵢ + A vᵢ`. -/
def publicKey (A : P.Setup) (e : Fin P.ℓA → Str P.n) : Fin P.ℓA → Str P.kA :=
  fun i => P.front (e i) + A *ᵥ P.back (e i)

/-- The sender's syndromes `aⱼ = xⱼ + Aᵀ wⱼ`. -/
def syndromes (A : P.Setup) (f : Fin P.ℓB → Str P.n) : Fin P.ℓB → Str P.kB :=
  fun j => P.back (f j) + Aᵀ *ᵥ P.front (f j)

/-- The sender's shared bits `Vᵢⱼ = ⟨yᵢ, wⱼ⟩`. -/
def sharedBits (y : Fin P.ℓA → Str P.kA) (f : Fin P.ℓB → Str P.n) : P.Table := fun j i => y i ⬝ᵥ P.front (f j)

/-- The recipient's noisy copy `⟨vᵢ, aⱼ⟩` of the shared bits. -/
def noisyBits (e : Fin P.ℓA → Str P.n) (a : Fin P.ℓB → Str P.kB) : P.Table := fun j i => P.back (e i) ⬝ᵥ a j

end Exchange

/-- An Alekhnovich-type KEM begins with the exchange `P`, and the designer decides what happens after that. The sender computes
a hint and a key from its shared bits in any way. The recipient computes the key in any way from all that it has: the matrix,
its own error vectors, the sender's syndromes and the hint. -/
structure AlekhnovichKEM (P : Exchange) where
  (hintLength keyLength : ℕ)
  encaps : Randomized P.Table (Str hintLength × Str keyLength)
  decaps : Randomized (P.Setup × (Fin P.ℓA → Str P.n) × (Fin P.ℓB → Str P.kB) × Str hintLength) (Str keyLength)

namespace AlekhnovichKEM
variable {P : Exchange} (K : AlekhnovichKEM P)

/-- `|pk|`, in bits. The matrix is not counted. -/
def pkLength (_ : AlekhnovichKEM P) : ℕ := P.ℓA * P.kA

/-- `|ct|`, in bits. -/
def ctLength : ℕ := P.ℓB * P.kB + K.hintLength

/-- The probability, over the matrix and all coins, that the recipient does not obtain the sender's key. -/
def failure : ℝ :=
  (unif P.Setup).ex fun A => P.recipientErrors.ex fun e => P.senderErrors.ex fun f => K.encaps.ex fun encaps =>
    let (hint, key) := encaps (P.sharedBits (P.publicKey A e) f)
    K.decaps.pr fun decaps => decaps (A, e, P.syndromes A f, hint) ≠ key

/-- What an eavesdropper sees, which is the matrix and both messages, together with the key. -/
def session :
    Law ((P.Setup × (Fin P.ℓA → Str P.kA) × (Fin P.ℓB → Str P.kB) × Str K.hintLength) × Str K.keyLength) :=
  (unif P.Setup).bind fun A => P.recipientErrors.bind fun e => P.senderErrors.bind fun f => K.encaps.map fun encaps =>
    let (hint, key) := encaps (P.sharedBits (P.publicKey A e) f)
    ((A, P.publicKey A e, P.syndromes A f, hint), key)

/-- The hypotheses of the size bound, apart from the failure probability. The vectors and the parties' circuits have size at
most `λ^c`, and the KEM and its two decoding problems have `λ` bits of security. -/
structure Achieves (lam c : ℕ) : Prop where
  admissible : P.Admissible
  length : P.n ≤ lam ^ c
  encapsGates : HasGates K.encaps (lam ^ c)
  decapsGates : HasGates K.decaps (lam ^ c)
  longKey : lam ≤ K.keyLength
  secure : BitSecure lam fun T ε => Unpredictable K.session T (1 / 2 ^ K.keyLength + ε)
  recipientHard : BitSecure lam (Unpredictable (SD P.n P.kA P.tA))
  senderHard : BitSecure lam (Unpredictable (SD P.n P.kB P.tB))

end AlekhnovichKEM

/-- The KEM of Section 2. The sender draws a key of `λ` bits, encodes it, and uses its table as a one-time pad. The recipient
removes its own table and decodes. (`finProdFinEquiv` numbers the entries of a table.) -/
def usualKEM (P : Exchange) {lam : ℕ} (encode : Str lam → P.Table) (decode : P.Table → Str lam) : AlekhnovichKEM P where
  hintLength := P.ℓB * P.ℓA
  keyLength := lam
  encaps := (unif (Str lam)).map fun key V => (Function.uncurry (V + encode key) ∘ finProdFinEquiv.symm, key)
  decaps := .pure fun (_, e, a, hint) => decode (Function.curry (hint ∘ finProdFinEquiv) + P.noisyBits e a)

/-! ## One-bit schemes with any public key (Definition 4.1) -/

/-- Lists of `r` words of the even length `n = 2k`. The sender's matrix `B` has `k` of them, and the public key `Y` has `ℓ`. -/
abbrev Words (r k : ℕ) := Matrix (Fin r) (Fin (2 * k)) F2

/-- A one-bit scheme of length `n = 2k`. The public key has `ℓ` words. The sender repeats itself `h` times, with errors at the
rate `p`, and encodes the bit 1 as `c`. The recipient's coins, which are independent of `B`, choose a pair of circuits: one makes
the public key from `B`, and the other decrypts from `B` and the ciphertexts. -/
structure OneBitScheme (k : ℕ) where
  (ℓ h : ℕ)
  p : ℝ
  c : Str ℓ
  p_nonneg : 0 ≤ p
  p_le : p ≤ 1 / 40
  c_ne_zero : c ≠ 0
  recipient : Law ((Words k k → Words ℓ k) × (Words k k × (Fin h → Str k × Str ℓ) → F2))

namespace OneBitScheme
variable {k : ℕ} (E : OneBitScheme k)

/-- The ciphertexts `(B fᵢ, Y fᵢ + b c)`, for independent noise vectors `fᵢ`. -/
def encrypt (B : Words k k) (Y : Words E.ℓ k) (b : F2) : Law (Fin E.h → Str k × Str E.ℓ) :=
  ((bernoulliBits (Fin (2 * k)) E.p).map fun f => (B *ᵥ f, Y *ᵥ f + b • E.c)).iid _

/-- The correlation `E (-1)^(b + b')` of the recipient's output `b'` with a uniform message `b`. -/
def correlation : ℝ :=
  E.recipient.ex fun (keygen, decrypt) => (unif (Words k k)).ex fun B => (unif F2).ex fun b =>
    (E.encrypt B (keygen B) b).ex fun ct => bitSign (b + decrypt (B, ct))

/-- Circuits with `T` gates that see `B`, the public key and the ciphertexts have correlation at most `ε` with the message. -/
def Hides (T : ℕ) (ε : ℝ) : Prop :=
  ∀ guess : Words k k × Words E.ℓ k × (Fin E.h → Str k × Str E.ℓ) → F2, HasCirc guess T →
    (E.recipient.ex fun (keygen, _) => (unif (Words k k)).ex fun B => (unif F2).ex fun b =>
      (E.encrypt B (keygen B) b).ex fun ct => bitSign (b + guess (B, keygen B, ct))) ≤ ε

/-- `W` bounds the length, the number of syndromes that the sender computes, and the recipient's two circuits. -/
structure HasSize (W : ℕ) : Prop where
  length : 2 * k ≤ W
  sender : E.h ≤ W
  recipient : ∀ C ∈ E.recipient.support, HasCirc C.1 W ∧ HasCirc C.2 W

/-- The key has `O(lg x)` words, and the size and the inverse of the correlation are polynomial in `x`, with the constant `C`. -/
structure IsEfficient (x C : ℕ) : Prop where
  shortKey : E.ℓ ≤ C * logb 2 x
  size : E.HasSize (x ^ C)
  decrypts : 1 / (x : ℝ) ^ C ≤ E.correlation

end OneBitScheme

/-- A family of one-bit schemes, one for each even length, is efficient and infinitely-often secure. -/
def SecureFamily (E : ∀ k, OneBitScheme k) : Prop :=
  (∃ C, ∀ᶠ k in atTop, (E k).IsEfficient k C) ∧ InfinitelyOften fun k => (E k).Hides

/-- The usual scheme. The key is `y = z B + ξ`, for a uniform `z` and a uniform `ξ` of weight `t`. The sender makes `2t` errors on
average, and the recipient removes `⟨z, B f⟩`. (The rate is capped at `1/40`, which in Theorem 4.3 matters only for small `k`.) -/
def usualScheme (k t : ℕ) : OneBitScheme k where
  ℓ := 1
  h := 1
  p := min (t / k) (1 / 40)
  c := 1
  p_nonneg := le_min (by positivity) (by norm_num)
  p_le := min_le_right _ _
  c_ne_zero := fun h => one_ne_zero (congrFun h 0)
  recipient := (unif (Str k)).bind fun z => (fixedWeight (2 * k) t).map fun ξ =>
    (fun B => of fun _ => z ᵥ* B + ξ, fun (_, ct) => (ct 0).2 0 + z ⬝ᵥ (ct 0).1)

/-- The weight `⌈c₀ √(n lg n)⌉` of Theorem 4.3. -/
def criticalWeight (c₀ : ℝ) (n : ℕ) : ℕ := ⌈c₀ * √(n * logb 2 n)⌉₊

end AlekhnovichSize
