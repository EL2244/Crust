import Mathlib
import Shared.Complexity.Definitions.WordMachine
import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Cryptography.Definitions.Pseudorandomness

/-!
# The function, LPN and the scheme (Sections 3.1 and 3.2)

Finite probability, circuits, noisy equations, encryption schemes and the word RAM are those of the shared library.

* `F2` is the field of bits and `Str n` is the type of strings of `n` bits. `H *ᵥ v` is a matrix times a vector, and
  `z ⬝ᵥ v` is an inner product.
* A `Law` is a probability distribution with finite support, and `unif` is the uniform one.
* `μ ≈[S, ε] ν` says that Boolean circuits with at most `S` gates distinguish `μ` from `ν` with advantage at most `ε`.
* `∀ᶠ n in atTop` means "for all large `n`".
-/

noncomputable section
namespace VariableDensity
open Complexity Cryptography Filter Finset Matrix MeasureTheory

/-- Logarithms are in base 2. -/
abbrev lg (x : ℝ) : ℝ := Real.logb 2 x

/-- The size `2 ^ L`, rounded down. -/
def size (L : ℝ) : ℕ := ⌊(2 : ℝ) ^ L⌋₊

/-! ## The assumption -/

/-- A key or an input has `w` strings of each length from 1 to `D`. The `j`-th string of `i + 1` bits is `x j i`. -/
abbrev Strings (w D : ℕ) : Type := Fin w → (i : Fin D) → Str (i + 1)

/-- The function `F_{w,D}`: the parity of the number of places where the input `x` agrees with the key `k`. With the key
complemented, this is Equation (1) of Boyle, Couteau, Gilboa, Ishai, Kohl and Scholl (ePrint 2020/1417). -/
def F {w D : ℕ} (k x : Strings w D) : F2 := ∑ j, ∑ i, if x j i = k j i then 1 else 0

/-- `q` samples of `F_{w,D}`: independent uniform inputs, each labelled with its output under one uniform key. -/
def samples (w D q : ℕ) : Law (Fin q → Strings w D × F2) := (unif (Strings w D)).bind fun k => examples q (F k)

/-- **Definition 3.1.** `F_{w,D}` is `2 ^ L`-pseudorandom: circuits of size `2 ^ L` distinguish `2 ^ L` samples from uniform
inputs with uniform labels with advantage at most `2 ^ (-L)`. -/
def IsPseudorandom (w D : ℕ) (L : ℝ) : Prop := samples w D (size L) ≈[size L, 2 ^ (-L)] unif _

/-- With `w` and `D` proportional to `n`, the function is `2 ^ L n`-pseudorandom for all large `n`. -/
def FunctionHasHardness (L : ℕ → ℝ) : Prop :=
  ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, IsPseudorandom ⌈c₁ * n⌉₊ ⌈c₂ * n⌉₊ (L n)

/-- **The variable-density LPN assumption,** in its regular form: `F` is a weak pseudorandom function with exponential
hardness. -/
def VariableDensityLPN : Prop := ∃ ε > (0 : ℝ), FunctionHasHardness fun n => ε * n

/-! ## Why it is called LPN (Section 2.1) -/

/-- Each string of `i` bits is written as a run of `2 ^ i` bits with a single 1. The runs are sparser for longer strings,
hence "variable density". -/
def runs {w D : ℕ} (x : Strings w D) : (Fin w × Σ i : Fin D, Str (i + 1)) → F2 :=
  fun ⟨j, i, u⟩ => if x j i = u then 1 else 0

/-- The same samples as `q` linear equations. A row lists the runs of an input, and the secret lists those of the key.
There is no error term. Noise appears when the long runs are left out. -/
def matrixProblem (w D q : ℕ) : NoisyEquations F2 (Fin q) (Fin w × Σ i : Fin D, Str (i + 1)) where
  matrix := (unif (Fin q → Strings w D)).map fun x => .of fun row => runs (x row)
  secret := (unif (Strings w D)).map runs
  error := .pure 0

/-! ## LPN with a sparse secret -/

/-- `m` samples of `LPN(N, h, η)`: a uniform matrix, a uniform secret of length `N` and weight `h`, and noise of rate `η`. -/
def sparseSecretLPN (N h : ℕ) (η : ℝ) (m : ℕ) : NoisyEquations F2 (Fin m) (Fin N) where
  matrix := unif _
  secret := fixedWeight N h
  error := bernoulliBits (Fin m) η

/-- **Definition 3.2.** `LPN(N, h, η)` is `2 ^ L`-hard: circuits of size `2 ^ L` distinguish `2 ^ L` samples from uniform
pairs with advantage at most `2 ^ (-L)`. -/
def LPNIsHard (N h : ℕ) (η L : ℝ) : Prop := (sparseSecretLPN N h η (size L)).DecisionHard (size L) (2 ^ (-L))

/-! ## The scheme (Construction 3.3) -/

/-- The weight of the secrets. -/
def h₀ (N : ℕ) : ℕ := ⌈(N : ℝ) ^ (1 / 5 : ℝ)⌉₊

/-- The noise rate. It is the largest power of `1/2` that is at most `1 / (16 h₀)`, and so has the order `N ^ (-1/5)`. -/
def η₀ (N : ℕ) : ℝ := 1 / 2 ^ ⌈lg (16 * h₀ N)⌉₊

/-- One repetition of key generation gives the public key `(H, z)` and the secret key `v`. -/
def genOnce (N : ℕ) : Law ((Matrix (Fin N) (Fin N) F2 × Str N) × Str N) := do
  let H ← unif (Matrix (Fin N) (Fin N) F2)
  let v ← fixedWeight N (h₀ N)
  let e ← bernoulliBits (Fin N) (η₀ N)
  return ((H, H *ᵥ v + e), v)

/-- One repetition of the encryption of `m` gives `(z', c)`. -/
def encOnce {N : ℕ} (H : Matrix (Fin N) (Fin N) F2) (z : Str N) (m : F2) : Law (Str N × F2) := do
  let v' ← fixedWeight N (h₀ N)
  let e' ← bernoulliBits (Fin N) (η₀ N)
  let e'' ← bernoulliBit (η₀ N)
  return (Hᵀ *ᵥ v' + e', m + z ⬝ᵥ v' + e'')

/-- A public key has a pair `(H, z)` for each of the `N` repetitions. -/
abbrev PublicKey (N : ℕ) : Type := Fin N → Matrix (Fin N) (Fin N) F2 × Str N

/-- A secret key has a vector `v` for each repetition. -/
abbrev SecretKey (N : ℕ) : Type := Fin N → Str N

/-- A ciphertext has a pair `(z', c)` for each repetition. -/
abbrev Ciphertext (N : ℕ) : Type := Fin N → Str N × F2

/-- Decryption outputs 1 if `c + ⟨z', v⟩` is 1 in more than half of the repetitions. -/
def decrypt {N : ℕ} (v : SecretKey N) (c : Ciphertext N) : F2 :=
  if N < 2 * #{r | (c r).2 + (c r).1 ⬝ᵥ v r = 1} then 1 else 0

/-- The scheme `S_N` consists of `N` independent repetitions. -/
def scheme (N : ℕ) : Encryption (PublicKey N) (SecretKey N) F2 (Ciphertext N) where
  gen := ((genOnce N).iid (Fin N)).map fun keys => (fun r => (keys r).1, fun r => (keys r).2)
  enc pk m := Law.pi fun r => encOnce (pk r).1 (pk r).2 m
  dec v c := some (decrypt v c)

/-- `S_N` is `2 ^ L`-secure: circuits of size `2 ^ L`, given the public key, distinguish an encryption of 0 from an
encryption of 1 with advantage at most `2 ^ (-L)`. -/
def SchemeIsSecure (N : ℕ) (L : ℝ) : Prop := (scheme N).Hides (size L) (2 ^ (-L))

/-! ## Expected running time

The machine is the word RAM, whose words have `O(log N)` bits here. In general, no bounded number of fair coins gives an
exactly uniform secret of fixed weight. So the supply of coins is unlimited, and time is counted in expectation. -/

/-- Keys and ciphertexts are read and printed in order, with one bit in each word. -/
class Written (α : Type) where
  write : α → List ℕ

export Written (write)

instance : Written F2 := ⟨fun b => [b.val]⟩
instance {α β : Type} [Written α] [Written β] : Written (α × β) := ⟨fun p => write p.1 ++ write p.2⟩
instance {α : Type} [Written α] {n : ℕ} : Written (Fin n → α) := ⟨fun f => (List.finRange n).flatMap fun i => write (f i)⟩
instance {m n : ℕ} : Written (Matrix (Fin m) (Fin n) F2) := ⟨fun H => write fun i j => H i j⟩

/-- The distribution of an infinite stream of independent uniform words of `w` bits. -/
def randomWords (w : ℕ) : Measure (ℕ → ℕ) := .infinitePi fun _ => ProbabilityTheory.uniformOn (Set.Iio (2 ^ w))

/-- On the input `x` and with the stream `r`, the machine halts within `t` steps and its output is `y`. It is given the first
`t` words of the stream, since it cannot draw more in that time. -/
def Halts (M : WordRAM.Machine) (x : List ℕ) (r : ℕ → ℕ) (y : List ℕ) (t : ℕ) : Prop :=
  M.program.Outputs (M.wordLength x) x (List.ofFn fun i : Fin t => r i) y t

/-- The number of steps until the machine halts. It is infinite if the machine never does. -/
def runningTime (M : WordRAM.Machine) (x : List ℕ) (r : ℕ → ℕ) : ℕ∞ := ⨅ (t : ℕ) (_ : ∃ y, Halts M x r y t), t

/-- On the input `x`, the output of `M` has exactly the law `μ`, and the expected number of steps is at most `T`. -/
structure Draws (M : WordRAM.Machine) (x : List ℕ) (μ : Law (List ℕ)) (T : ℕ) : Prop where
  output : ∀ y, (randomWords (M.wordLength x)).real {r | ∃ t, Halts M x r y t} = μ.mass y
  time : ∫⁻ r, runningTime M x r ∂randomWords (M.wordLength x) ≤ T

end VariableDensity
