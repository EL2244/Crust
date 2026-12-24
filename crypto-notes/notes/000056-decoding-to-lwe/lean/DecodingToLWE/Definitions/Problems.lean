import Shared.Cryptography.Definitions.Encryption
import Shared.Cryptography.Definitions.NoisyEquations
import Shared.Probability.Gaussian.Definitions

/-! # The problems (Sections 6.2, 12.2 and 12.3)

A value of `NoisyEquations` lists the laws of the matrix `A`, the secret `x` and the errors `e` in `(A, A x + e)`.
LPN, LWE, syndrome decoding and the discrete Gaussian come from the shared library. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Matrix

/-! ## The two problems of the title -/

/-- **Decoding** `t` errors at length `N` and rate 1/2: the instance `(H, H e)` together with its solution `e`. -/
abbrev halfRateDecoding (N t : ℕ) := syndromeDecoding (N / 2) (fixedWeight N t)

/-- **LWE** modulo `q` with `n` unknowns, `m` samples and Gaussian errors of width `s`. An error `x` has a probability
proportional to exp(-x² / 2s²). -/
abbrev gaussianLWE (q : ℕ) [NeZero q] (n m : ℕ) (s : ℝ) := lwe q n m (discreteGaussianMod q s)

/-! ## Regular secrets -/

/-- The `n` positions are divided into `w` blocks of lengths ⌊n / w⌋ or ⌈n / w⌉, by their remainder modulo `w`. A string is
*regular* if it has exactly one 1 in each block. -/
def OnePerBlock {n : ℕ} (w : ℕ) (x : Str n) : Prop := ∀ i < w, ∃! j : Fin n, j.val % w = i ∧ x j = 1

/-- A uniform regular vector, for 0 < `w` ≤ `n`, with its entries 0 and 1 read in `R`. -/
def regular (R : Type) [NatCast R] (n w : ℕ) : Law (Fin n → R) :=
  ((unif (Str n)).cond (OnePerBlock w)).map fun x j => ((x j).val : R)

/-- The sum of one column from each of `w` blocks, in a uniform matrix modulo `q` with `u` rows and `N` columns. -/
def regularSum (q : ℕ) [NeZero q] (u N w : ℕ) : NoisyEquations (ZMod q) (Fin u) (Fin N) :=
  ⟨unif _, regular _ N w, pure 0⟩

/-- **Sparse subset sum** modulo `q`, with `u` rows and `w` lists of length `B`. -/
abbrev subsetSum (q : ℕ) [NeZero q] (u w B : ℕ) := regularSum q u (w * B) w

/-- **LWE with a regular secret** of weight `w`. There are `m` samples with errors of width `s`, and `l` without errors. -/
def regularLWE (q : ℕ) [NeZero q] (n m : ℕ) (s : ℝ) (w l : ℕ) : NoisyEquations (ZMod q) (Fin m ⊕ Fin l) (Fin n) :=
  ⟨unif _, regular _ n w, ((discreteGaussianMod q s).iid (Fin m)).map fun e => Sum.elim e 0⟩

/-! ## Rounding -/

/-- The map z ↦ ⌊p z / q⌋ from residues modulo `q` to residues modulo `p`. -/
def roundDown {q : ℕ} (p : ℕ) (z : ZMod q) : ZMod p := (p * z.val / q : ℕ)

/-- **Learning with rounding** from `q` to `p`: a uniform matrix `A` and the rounding of `A x`, for uniform `x`. -/
def lwrReal (q : ℕ) [NeZero q] (p n m : ℕ) : Law (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) := do
  let A ← unif (Matrix (Fin m) (Fin n) (ZMod q))
  let x ← unif (Fin n → ZMod q)
  pure (A, roundDown p ∘ (A *ᵥ x))

/-- What it is compared with: the same with a uniform vector in place of `A x`. -/
def lwrUniform (q : ℕ) [NeZero q] (p n m : ℕ) : Law (Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) := do
  let A ← unif (Matrix (Fin m) (Fin n) (ZMod q))
  let y ← unif (Fin m → ZMod q)
  pure (A, roundDown p ∘ y)

/-! ## Lattices -/

section
variable {q : ℕ} {ι κ : Type} [Fintype κ]

/-- The Euclidean length of an integer vector. -/
def length (z : κ → ℤ) : ℝ := ‖(.toLp 2 fun j => z j : EuclideanSpace ℝ κ)‖

/-- The vectors of length at most `r` in the lattice {z : H z = 0 modulo q}. -/
def shortVectors (H : Matrix ι κ (ZMod q)) (r : ℝ) : Set (κ → ℤ) :=
  {z | H *ᵥ (fun j => (z j : ZMod q)) = 0 ∧ length z ≤ r}

/-- The matrix (H | y). -/
abbrev withColumn {R : Type} (H : Matrix ι κ R) (y : ι → R) : Matrix ι (κ ⊕ Unit) R := fromCols H (replicateCol Unit y)

/-- **λ₁**, the length of a shortest non-zero vector in the lattice that has the columns of `B` as a basis. -/
def firstMinimum (B : Matrix κ κ ℤ) : ℝ := sInf {l | ∃ c ≠ 0, length (B *ᵥ c) = l}

/-- The bases of rank `N`, with entries from 0 to 2 N - 1, whose λ₁ has the property `P`. The bound on the entries fixes the
length of an input, and only strengthens a claim of hardness. -/
def basesWithMinimum (N : ℕ) (P : ℝ → Prop) : Set (Matrix (Fin N) (Fin N) (Fin (2 * N))) :=
  {entries | let B := entries.map fun a => (a.val : ℤ); B.det ≠ 0 ∧ P (firstMinimum B)}

end

/-! ## Encryption -/

/-- **The scheme of Definition 12.3**, with secrets of weight `w`, messages of `l` bits and errors of width `σ`. The vectors
`x i` and `y i` are the columns of the paper's X and Y. -/
def scheme (q : ℕ) [NeZero q] (n w l : ℕ) (σ : ℝ) :
    Encryption (Matrix (Fin n) (Fin n) (ZMod q) × (Fin l → Fin n → ZMod q)) (Fin l → Fin n → ZMod q) (Str l)
      ((Fin n → ZMod q) × (Fin l → ZMod q)) where
  gen := do
    let A ← unif (Matrix (Fin n) (Fin n) (ZMod q))
    let x ← (regular (ZMod q) n w).iid (Fin l)
    let e ← ((discreteGaussianMod q σ).iid (Fin n)).iid (Fin l)
    pure ((A, fun i => A *ᵥ x i + e i), x)
  enc := fun (A, y) μ => do
    let x' ← regular (ZMod q) n w
    let e' ← (discreteGaussianMod q σ).iid (Fin n)
    pure (Aᵀ *ᵥ x' + e', fun i => y i ⬝ᵥ x' + (q / 2 * (μ i).val : ℕ))
  dec := fun x (z, v) => some fun i =>
    let r := (v i - x i ⬝ᵥ z).val
    if 4 * r < q ∨ 3 * q < 4 * r then 0 else 1

end DecodingToLWE
