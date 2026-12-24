import Nechiporuk.Definitions.Programs

/-!
# The hard functions and polynomials

The type of each function names its variables, so their number `n` can be read off. The complement of a function `f` is
written `fᶜ`.
-/

noncomputable section

namespace Nechiporuk

/-- The number of variables of a Boolean function. -/
def numVariables {ι : Type} [Fintype ι] (_ : BooleanFunction ι) : ℕ := Fintype.card ι

/-! ## Two equal words, and the table look-up -/

/-- ¬ED_m: two of the `m = 2^b` words of `2b` bits are equal. -/
def twoEqualWords (b : ℕ) : BooleanFunction (Fin (2 ^ b) × Fin (2 * b)) :=
  fun x => ∃ j j', j ≠ j' ∧ ∀ i, x (j, i) = x (j', i)

/-- The strings of `b` bits. -/
abbrev Word (b : ℕ) := Fin b → Bool

/-- The words in an input of the table look-up: an address `a`, the pairs `(u j, v j)`, and the entries of a table. -/
inductive StorageWord (b : ℕ)
  | address
  | u (j : Word b)
  | v (j : Word b)
  | table (u : Word b)
deriving DecidableEq, Fintype

/-- ISA⁼_m for `m = 2^b`: the table has the entry `v a` at the place `u a`. -/
def storageAccess (b : ℕ) : BooleanFunction (StorageWord b × Fin b) := fun x =>
  let word (w : StorageWord b) : Word b := fun i => x (w, i)
  let a := word .address
  word (.table (word (.u a))) = word (.v a)

/-! ## Matrices and graphs -/

/-- Bits as a matrix of zeros and ones over `R`. -/
def bitMatrix {m n : Type} (R : Type) [Zero R] [One R] (x : m × n → Bool) : Matrix m n R :=
  Matrix.of fun i j => if x (i, j) then 1 else 0

/-- FSLE_k: a system `A z = c` of `2k` equations in `k` unknowns over F₂ has a solution. The column `none` is `c`. -/
def feasibleSystem (k : ℕ) : BooleanFunction (Fin (2 * k) × Option (Fin k)) := fun x =>
  let A := bitMatrix (ZMod 2) x
  ∃ z : Fin k → ZMod 2, ∀ i, ∑ j, A i (some j) * z j = A i none

/-- The number of paths through four layers of `k` vertices, which is the sum of the entries of X₁X₂X₃. -/
def layeredPaths {k : ℕ} (x : Fin 3 × Fin k × Fin k → Bool) : ℕ :=
  let X (l : Fin 3) := bitMatrix ℕ fun arc => x (l, arc)
  ∑ i, ∑ j, (X 0 * X 1 * X 2) i j

/-- BMM_{k,3}: there is a path through the four layers. -/
def somePath (k : ℕ) : BooleanFunction (Fin 3 × Fin k × Fin k) := fun x => 0 < layeredPaths x

/-- ⊕IMM_{k,3}: the number of paths through the four layers is odd. -/
def oddPaths (k : ℕ) : BooleanFunction (Fin 3 × Fin k × Fin k) := fun x => Odd (layeredPaths x)

/-- CLIQUE_{k,3}: an undirected graph has a triangle. There is one variable for each pair `u < v` of vertices. -/
def triangle (k : ℕ) : BooleanFunction {e : Fin k × Fin k // e.1 < e.2} := fun x =>
  ∃ (u v w : Fin k) (uv : u < v) (vw : v < w), x ⟨(u, v), uv⟩ ∧ x ⟨(v, w), vw⟩ ∧ x ⟨(u, w), uv.trans vw⟩

/-- STCON_k: a directed graph has a path from its first vertex to its last. -/
def connectivity (k : ℕ) : BooleanFunction (Fin k × Fin k) := fun x =>
  ∃ s t : Fin k, s.val = 0 ∧ t.val = k - 1 ∧ Relation.ReflTransGen (fun u v => x (u, v)) s t

/-- PM_k: a bipartite graph has a perfect matching. -/
def perfectMatching (k : ℕ) : BooleanFunction (Fin k × Fin k) := fun x =>
  ∃ σ : Equiv.Perm (Fin k), ∀ i, x (i, σ i)

/-- SING_{k,L}: a matrix of zeros and ones is singular over the field `L`. -/
def singular (L : Type) [Field L] (k : ℕ) : BooleanFunction (Fin k × Fin k) := fun x => (bitMatrix L x).det = 0

/-! ## Polynomials -/

/-- The `k × k` matrix whose entries are distinct variables. -/
abbrev genericMatrix (K : Type) [Field K] (k : ℕ) := Matrix.mvPolynomialX (Fin k) (Fin k) K

/-- A list of sets of variables, read as an arithmetic formula of depth two. The polynomial is multilinear and has integer
coefficients. -/
def sumOfProducts {ι : Type} (K : Type) [Field K] (formula : List (Finset ι)) : MvPolynomial ι K :=
  (formula.map fun S => ∏ i ∈ S, MvPolynomial.X i).sum

end Nechiporuk
