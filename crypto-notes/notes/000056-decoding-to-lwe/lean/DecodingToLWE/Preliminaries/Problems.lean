import DecodingToLWE.Preliminaries.Advantage
import DecodingToLWE.Preliminaries.Probability.Weights

/-! # The problems in their working form

The reductions arrange rows and columns in grids, lists and trees, so here these are indexed by arbitrary finite types.
A subset sum is given by its columns, which lie in any finite abelian group. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix

/-! ## Noisy linear equations -/

section
variable (R : Type) [Ring R] [Finite R] (m n : Type) [Fintype m] [Fintype n]

/-- A matrix over `R` with rows indexed by `m` and columns indexed by `n`, and a right-hand side. -/
abbrev Samples := Matrix m n R × (m → R)

variable {R m n} in
/-- Distinguish `(A, A s + e)` from `(A, b)` with `b` uniform. Here `A`, `s` and `e` come from `𝒜`, `σ` and `χ`. -/
def noisyEquations (𝒜 : Law (Matrix m n R)) (σ : Law (n → R)) (χ : Law (m → R)) : Decision (Samples R m n) where
  real := do
    let A ← 𝒜
    let s ← σ
    let e ← χ
    pure (A, A *ᵥ s + e)
  random := do
    let A ← 𝒜
    let b ← unif (m → R)
    pure (A, b)

variable {R m n} in
/-- The uniform case is the real case with uniform errors. -/
theorem noisy_random_eq (𝒜 : Law (Matrix m n R)) (σ : Law (n → R)) (χ : Law (m → R)) :
    (noisyEquations 𝒜 σ χ).random = (noisyEquations 𝒜 σ (unif _)).real := ext_ex fun F => by
  simp only [noisyEquations, ex_bind, ex_pure]
  exact ex_congr fun A => by simp only [fun s => ex_add_unif (A *ᵥ s) fun b => F (A, b), ex_const]

variable {R m n} in
/-- Find `s` from `(A, A s + e)`. -/
def noisySearch (𝒜 : Law (Matrix m n R)) (σ : Law (n → R)) (χ : Law (m → R)) :
    Search (Samples R m n) (n → R) (n → R) where
  gen := do
    let A ← 𝒜
    let s ← σ
    let e ← χ
    pure ((A, A *ᵥ s + e), s)
  win _ s y := y = s

/-- The case of a uniform matrix and a uniform secret. -/
def uniformEquations (χ : Law (m → R)) := noisyEquations (unif (Matrix m n R)) (unif (n → R)) χ

end

/-! ## Decoding and LPN -/

/-- Find `e` from `(H, H e)`, where `H` is uniform with rows indexed by `r`, and `e` comes from `χ`. -/
abbrev searchSyndrome {R : Type} [Ring R] [Finite R] {m : Type} [Fintype m] (r : Type) [Fintype r] (χ : Law (m → R)) :=
  noisySearch (unif (Matrix r m R)) χ (pure 0)

/-- **Decoding** `t` errors at length N = `2 n` and rate 1/2. -/
abbrev decoding (n t : ℕ) := searchSyndrome (Fin n) (exactWeight (ZMod 2) (Fin (2 * n)) t)

/-- **LPN** over `F` with noise rate `p`. -/
abbrev LPN (m n : Type) [Fintype m] [Fintype n] (F : Type) [Field F] [Finite F] (p : ℝ) :=
  uniformEquations F m n (iid (sparseEntry F p) m)

/-! ## Sparse subset sum -/

section
variable (G : Type) [AddCommGroup G] [Finite G] {N : Type} [Fintype N]

/-- Distinguish `(h, ∑ e j • h j)` from a uniform pair. The columns `h j` are uniform in `G`, and `e` comes from `D`. -/
def knapsack (D : Law (N → ℤ)) : Decision ((N → G) × G) := vsUniform do
  let h ← unif (N → G)
  let e ← D
  pure (h, ∑ j, e j • h j)

/-- The regular vector that chooses entry `b i` of list `i`. -/
def regularVector {I J : Type} (b : I → J) : I × J → ℤ := fun p => if p.2 = b p.1 then 1 else 0

theorem sum_pick_smul {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] (b : I → J) (h : I × J → V) :
    ∑ p, regularVector b p • h p = ∑ i, h (i, b i) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (b i)] <;> simp +contextual [regularVector]

/-- A uniform regular vector. The type `I` indexes the lists, and `J` the entries of a list. -/
def oneFromEach (I J : Type) [Finite I] [Finite J] [Nonempty J] : Law (I × J → ℤ) := regularVector <$> unif (I → J)

/-- Given lists of uniform elements of `G`, distinguish the sum of one element from each list from a uniform element. -/
abbrev subsetSumIn (I J : Type) [Fintype I] [Fintype J] [Nonempty J] := knapsack G (oneFromEach I J)

end

/-- **Sparse subset sum** modulo `2 ^ J`, with `u` rows and `w` lists of length `b`. -/
abbrev subsetSumMod (J u w b : ℕ) [NeZero b] := subsetSumIn (Fin u → ZMod (2 ^ J)) (Fin w) (ZMod b)

/-! ## Subset sums with errors -/

section
variable {G : Type} [AddCommGroup G] [Finite G] {N : Type} [Fintype N]

/-- Uniform columns `h` and the right-hand side `∑ x j • h j + e`, for `(x, e)` from `D`. The second component is `x`
modulo 2. -/
def planted (D : Law ((N → ℤ) × G)) : Law (((N → G) × G) × (N → ZMod 2)) := do
  let h ← unif (N → G)
  let p ← D
  pure ((h, ∑ j, p.1 j • h j + p.2), fun j => (p.1 j : ZMod 2))

/-- Distinguish these columns and this right-hand side from a uniform pair. -/
def noisyKnapsack (D : Law ((N → ℤ) × G)) : Decision ((N → G) × G) := vsUniform (Prod.fst <$> planted D)

/-- Without errors this is the plain subset sum. -/
theorem knapsack_eq_noisyKnapsack (D : Law (N → ℤ)) : knapsack G D = noisyKnapsack ((·, (0 : G)) <$> D) :=
  congrArg vsUniform (ext_ex fun f => by simp only [planted, ex_bind, ex_map, ex_pure, add_zero])

/-- A random integer vector, reduced modulo `q`. -/
def modulo (q : ℕ) (D : Law (N → ℤ)) : Law (N → ZMod q) := (fun e j => (e j : ZMod q)) <$> D

end

/-- A bit as a residue modulo `q`. -/
def bit (q : ℕ) (x : ZMod 2) : ZMod q := x.val

/-- The image in `R` of a distribution on the integers. -/
def inRing (R : Type) [IntCast R] (ψ : Law ℤ) : Law R := Int.cast <$> ψ

end DecodingToLWE
