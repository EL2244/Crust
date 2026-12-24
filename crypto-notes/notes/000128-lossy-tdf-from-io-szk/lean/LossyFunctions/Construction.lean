import LossyFunctions.Definitions

/-!
# The construction

A public key is an obfuscated program with the keys of two permutations built in.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography

/-- A program has two keys of `k` bits built in. At the parameter `n` it maps `a n` bits to `b n` bits. -/
abbrev Program (a b : ℕ → ℕ) : Type := ∀ n k, Str k × Str k → Str (a n) → Str (b n)

/-- **The program of a lossy trapdoor function:** permute, keep the first `r n` bits, pad with zeros to `2n` bits, and
permute again. An injective key keeps all `n` bits. -/
def keeping (P : PermutableFamily) (r : ℕ → ℕ) : Program (fun n => n) (fun n => 2 * n) := fun n k K x =>
  let π := P.perm k n K.1
  let σ := (P.perm k (2 * n) K.2).symm
  σ (fit (2 * n) (fit (r n) (π x)))

/-- A lossy key may keep any efficiently computable number of bits that lies between `n ^ ε` and `n - 1` for large
`n`. -/
def MayKeep (r : ℕ → ℕ) : Prop :=
  PolyTime r ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ ε ≤ r n ∧ r n < n

/-- The number that it keeps in the paper. -/
def kept (ε : ℚ) (n : ℕ) : ℕ := 2 * ⌊(n : ℝ) ^ (ε : ℝ) / 2⌋₊

/-- The length `k` of the keys, and the size to which programs are padded. The size is also the security parameter of
the obfuscator. -/
structure Sizes where
  (k size : ℕ → ℕ)
  k_polyTime : PolyTime k
  size_polyTime : PolyTime size

/-- The length of a key is at least the `d`th power of `n + 2`, and the size of a program is at least the `d`th power of
that. -/
def Sizes.Exceed (S : Sizes) (d : ℕ) : Prop := ∀ n, (n + 2) ^ d ≤ S.k n ∧ S.k n ^ d ≤ S.size n

/-- Any efficient way of writing a program, with given keys, as a circuit of the padded size. The circuit ignores its
extra inputs, and its extra outputs are zero. -/
structure Compiled (S : Sizes) {a b : ℕ → ℕ} (program : Program a b) where
  circuit : ∀ n, Str (S.k n) × Str (S.k n) → Gates (Fin (S.size n)) (Fin (S.size n)) (S.size n)
  efficient : Efficient circuit
  computes : ∀ n K x, (circuit n K).run x = fit (S.size n) (program n (S.k n) K (fit (a n) x))

namespace PerfectObfuscator
variable (O : PerfectObfuscator) {S : Sizes} {a b : ℕ → ℕ} {program : Program a b}

/-- Draw the keys, and obfuscate the program. -/
def publish (C : Compiled S program) (n : ℕ) : Law (Str (O.length (S.size n))) :=
  (unif _).bind fun K => (O.scheme (S.size n)).obf (C.circuit n K)

/-- An obfuscated program, as a function from `l` bits to `m` bits. -/
def run (s l m : ℕ) (key : Str (O.length s)) (x : Str l) : Str m := fit m ((O.scheme s).eval key (fit s x))

end PerfectObfuscator

/-- **The construction.** -/
def construction (O : PerfectObfuscator) {P : PermutableFamily} {S : Sizes} {r : ℕ → ℕ}
    (all : Compiled S (keeping P fun n => n)) (few : Compiled S (keeping P r)) (n : ℕ) : TwoModes n where
  keyLength := O.length (S.size n)
  outputLength := 2 * n
  injective := O.publish all n
  lossy := O.publish few n
  eval := O.run (S.size n) n (2 * n)

/-! ## Two simpler programs, proposed by others -/

/-- Shmueli and Zhandry's candidate: one permutation, with the last bit of its output deleted. -/
def droppingLastBit (P : PermutableFamily) : Program (fun n => n) (fun n => n - 1) := fun n k K x =>
  fit (n - 1) (P.perm k n K.1 x)

/-- Huang, Shmueli, Vaikuntanathan and Zhandry's candidate: the first bit selects one of two permutations. -/
def pairOfPermutations (P : PermutableFamily) : Program (fun n => n + 1) (fun n => n) := fun n k K x =>
  P.perm k n (if x 0 = 0 then K.1 else K.2) (Fin.tail x)

end LossyFunctions
