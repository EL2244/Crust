import Shared.Cryptography.Definitions.Encryption
import Shared.Complexity.Bits.Binary

/-!
# The scheme (Section 4)

This is Regev's scheme in dimension one, with very wide noise and many copies. The statements that encryption exists do not
depend on this file.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Real
open scoped FourierTransform

/-! ## The parameters -/

/-- The number `w` of entries of the key that the sender adds up. -/
def summands (m : ℕ) : ℕ := ⌈4 * m / logb 2 m⌉₊

/-- The bias `γ` that survives in one copy. -/
def bias (m k : ℕ) : ℝ := cos (π / (2 * k + 2)) ^ summands m

/-- The modulus has `m` bits, the noise covers about `1 / k` of the circle, and there are `R` copies. -/
structure Parameters : Type where
  m : ℕ
  k : ℕ
  R : ℕ
  m_large : 1000 ≤ m
  k_power : ∃ j, k = 2 ^ j
  k_le : k ≤ m
  R_large : 2 * m / bias m k ^ 2 ≤ R

/-- A machine is given `m`, `k` and `R` in unary. -/
instance : Coded Parameters :=
  .comap (fun P => (P.m, P.k, P.R)) fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by cases h; rfl

/-- The primes of `m` bits. -/
abbrev Modulus (m : ℕ) : Type := {q : ℕ // q.Prime ∧ 2 ^ (m - 1) < q ∧ q < 2 ^ m}

instance {m : ℕ} (q : Modulus m) : NeZero q.val := ⟨q.2.1.ne_zero⟩

instance {m : ℕ} : Finite (Modulus m) :=
  .of_injective (fun q => (⟨q, q.2.2.2⟩ : Fin (2 ^ m))) fun _ _ h => Subtype.ext (Fin.mk.inj h)

/-- By Bertrand's postulate there is such a prime. -/
instance (P : Parameters) : Nonempty (Modulus P.m) := by
  obtain ⟨j, hj⟩ : ∃ j, P.m = j + 2 := ⟨P.m - 2, by have := P.m_large; omega⟩
  obtain ⟨q, prime, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (j + 1)) (by positivity)
  have := prime.eq_one_or_self_of_dvd 2
  exact hj ▸ ⟨⟨q, prime, lower, by rw [pow_succ]; have := Nat.two_pow_pos j; omega⟩⟩

/-! ## The circle

The paper's `e(t) = exp(2πit)` is Mathlib's `𝐞 t`. -/

/-- The position of a residue on a circle of length 1. -/
def position {q : ℕ} (a : ZMod q) : ℝ := a.val / q

namespace Parameters
variable (P : Parameters)

abbrev w : ℕ := summands P.m
abbrev γ : ℝ := bias P.m P.k

/-- A blurred position is one of `p` equally spaced points. -/
def p : ℕ := 8 * P.k

instance : NeZero P.m := ⟨by have := P.m_large; omega⟩
instance : NeZero P.p := let ⟨j, hj⟩ := P.k_power; ⟨by rw [p, hj]; positivity⟩

/-! ## The noise -/

/-- The amplitude of a coefficient `x` between `-k` and `k`. -/
def f (x : ℤ) : ℝ := cos (π * x / (2 * P.k + 2)) / √(P.k + 1)

/-- The probability `P_t(b)` that the position `t` is blurred to `b`. -/
def blur (t : ℝ) (b : ZMod P.p) : ℝ := ‖∑ x ∈ Finset.Icc (-P.k : ℤ) P.k, P.f x * (𝐞 (x * (t - position b)) : ℂ)‖ ^ 2 / P.p

/-- The distribution with these probabilities. That there is one is the statement `NoiseIsADistribution`. -/
def noise (t : ℝ) : Law (ZMod P.p) := @Classical.epsilon _ ⟨.pure 0⟩ fun μ => μ.mass = P.blur t

/-! ## One copy, for the modulus `q` -/

/-- The entries of a key form `w` blocks of `m`. -/
abbrev Index : Type := Fin P.w × Fin P.m

/-- An entry `(a, b)` of a key, or a ciphertext `(u, v)`. -/
abbrev Pair (q : ℕ) : Type := ZMod q × ZMod P.p

abbrev Key (q : ℕ) : Type := P.Index → P.Pair q

/-- An entry for the secret `s` is a uniform `a` with the blurred position of `s a`. -/
def entry {q : ℕ} [NeZero q] (s : ZMod q) : Law (P.Pair q) := do
  let a ← unif (ZMod q)
  let b ← P.noise (position (s * a))
  return (a, b)

/-- **Key.** Draw a uniform secret, and independent entries for it. -/
def keyGen (q : ℕ) [NeZero q] : Law (P.Key q × ZMod q) := do
  let s ← unif (ZMod q)
  let key ← (P.entry s).iid P.Index
  return (key, s)

/-- **Encrypt.** Add up one uniform entry from each block, and go halfway round the circle if the bit is 1. -/
def encrypt {q : ℕ} (key : P.Key q) (β : F2) : Law (P.Pair q) := do
  let choice ← unif (Fin P.w → Fin P.m)
  return (∑ j, key (j, choice j)) + (0, ((β.val * (P.p / 2) : ℕ) : ZMod P.p))

/-- The receiver's score for the ciphertext `(u, v)` measures how near `v` is to the position of `s u`. -/
def score {q : ℕ} (s : ZMod q) (c : P.Pair q) : ℝ := cos (2 * π * (position c.2 - position (s * c.1)))

/-! ## The whole scheme

The prime is part of both keys. It and all residues modulo it are written with `m` bits: `bin m` gives the binary digits of a
number, and `num` reads them back. -/

abbrev PublicKey : Type := Str P.m × (Fin P.R → P.Index → Str P.m × ZMod P.p)
abbrev SecretKey : Type := Str P.m × (Fin P.R → Str P.m)
abbrev Ciphertext : Type := Fin P.R → Str P.m × ZMod P.p

/-- Schemes for one bit with such keys and ciphertexts. -/
abbrev Scheme : Type := Encryption P.PublicKey P.SecretKey F2 P.Ciphertext

def write {q : ℕ} (c : P.Pair q) : Str P.m × ZMod P.p := (bin P.m c.1.val, c.2)

def read (q : ℕ) (c : Str P.m × ZMod P.p) : P.Pair q := (num c.1, c.2)

/-- The sum of the scores of the `R` copies. -/
def totalScore (sk : P.SecretKey) (c : P.Ciphertext) : ℝ := ∑ r, P.score (num (sk.2 r)) (P.read (num sk.1) (c r))

/-- **The scheme.** Draw one prime and run `R` independent copies. Decrypt to 0 if the scores have positive sum. -/
def scheme : P.Scheme where
  gen := do
    let q ← unif (Modulus P.m)
    let keys ← (P.keyGen q).iid (Fin P.R)
    return ((bin P.m q, fun r i => P.write ((keys r).1 i)), (bin P.m q, fun r => bin P.m (keys r).2.val))
  enc pk β := Law.pi fun r => (P.encrypt (fun i => P.read (num pk.1) (pk.2 r i)) β).map P.write
  dec sk c := some (if 0 < P.totalScore sk c then 0 else 1)

/-- `E` is the scheme up to rounding (compare Section 5.5). It carries so many digits that its whole key, its whole
ciphertext and its total score are each within `2 ^ (-3m)` of the exact ones. The exact scheme is one such `E`. -/
structure IsRounding (E : P.Scheme) : Prop where
  gen : Close (1 / 8 ^ P.m) E.gen P.scheme.gen
  enc : ∀ pk β, Close (1 / 8 ^ P.m) (E.enc pk β) (P.scheme.enc pk β)
  dec : ∀ sk c, 1 / 8 ^ P.m < |P.totalScore sk c| → E.dec sk c = P.scheme.dec sk c

end Parameters
end NumberPartitioning
