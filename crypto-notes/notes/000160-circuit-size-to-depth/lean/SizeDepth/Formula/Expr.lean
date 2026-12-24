import Shared.Complexity.Definitions.Bits

/-!
# Formulas with large sums

The paper's formula is exponentially large, but it is written down with a few equations, in which a sum over all strings
of `k` bits abbreviates a tree of additions of depth `k`. An `Expr` is a formula of additions and multiplications with this
abbreviation. It can be evaluated in any commutative ring, so it also serves as a polynomial.
-/

namespace SizeDepth

open Complexity

/-- A formula in the variables `ι`. The type `ν` has the names of the summation variables, each of which stands for a
string of bits. -/
inductive Expr (ν ι : Type)
  | const (b : Bool)
  | var (i : ι)
  /-- The bit number `j` of the summation variable `n`. -/
  | guess (n : ν) (j : ℕ)
  | add (a b : Expr ν ι)
  | mul (a b : Expr ν ι)
  /-- The sum of `a` as the summation variable `n` runs through all strings of `k` bits. -/
  | sum (n : ν) (k : ℕ) (a : Expr ν ι)

/-- A bit as an element of a ring. -/
def ofBit {A : Type*} [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

namespace Expr

variable {ν ν' ι κ : Type}

instance : Zero (Expr ν ι) := ⟨const false⟩
instance : One (Expr ν ι) := ⟨const true⟩
instance : Add (Expr ν ι) := ⟨add⟩
instance : Mul (Expr ν ι) := ⟨mul⟩

/-- The value when the variables are `x` and the free summation variables are `γ`. -/
def eval [DecidableEq ν] {A : Type*} [CommRing A] : Expr ν ι → (ι → A) → (ν → List Bool) → A
  | const b, _, _ => ofBit b
  | var i, x, _ => x i
  | guess n j, _, γ => ofBit ((γ n).getD j false)
  | add a b, x, γ => a.eval x γ + b.eval x γ
  | mul a b, x, γ => a.eval x γ * b.eval x γ
  | sum n k a, x, γ => ∑ y : Fin k → Bool, a.eval x (Function.update γ n (List.ofFn y))

/-- The largest cost of a path from the root, if passing a node costs `s` and each bit of a summation variable costs 1.
With `s = 1` this bounds the depth of the formula when it is written out. If `s` is the time that a machine needs to work
out a node, it is the time that the machine needs to walk down the formula. -/
def cost (s : ℕ) : Expr ν ι → ℕ
  | const _ | var _ | guess _ _ => 0
  | add a b | mul a b => s + max (a.cost s) (b.cost s)
  | sum _ k a => s + k + a.cost s

/-- Substituting formulas for the variables. -/
def subst (f : ι → Expr ν κ) : Expr ν ι → Expr ν κ
  | const b => const b
  | var i => f i
  | guess n j => guess n j
  | add a b => a.subst f + b.subst f
  | mul a b => a.subst f * b.subst f
  | sum n k a => sum n k (a.subst f)

/-- Renaming the summation variables. -/
def rename (ρ : ν → ν') : Expr ν ι → Expr ν' ι
  | const b => const b
  | var i => var i
  | guess n j => guess (ρ n) j
  | add a b => a.rename ρ + b.rename ρ
  | mul a b => a.rename ρ * b.rename ρ
  | sum n k a => sum (ρ n) k (a.rename ρ)

/-- The balanced tree of depth `k` that combines the `2 ^ k` formulas from `f (i * 2 ^ k)` on. -/
def tree (op : Expr ν ι → Expr ν ι → Expr ν ι) (f : ℕ → Expr ν ι) : (k i : ℕ) → Expr ν ι
  | 0, i => f i
  | k + 1, i => op (tree op f k (2 * i)) (tree op f k (2 * i + 1))

/-- `f 0 + ⋯ + f (n - 1)`, as a balanced tree. -/
def sumRange (n : ℕ) (f : ℕ → Expr ν ι) : Expr ν ι := tree (· + ·) (fun i => if i < n then f i else 0) (Nat.clog 2 n) 0

/-- `f 0 * ⋯ * f (n - 1)`, as a balanced tree. -/
def prodRange (n : ℕ) (f : ℕ → Expr ν ι) : Expr ν ι := tree (· * ·) (fun i => if i < n then f i else 1) (Nat.clog 2 n) 0

/-- On the input `x`, the value of the formula modulo 2 is the truth value of `P`. -/
def Decides [DecidableEq ν] (a : Expr ν ι) (x : ι → Bool) (P : Prop) : Prop :=
  ∀ γ, a.eval (fun i => (ofBit (x i) : F2)) γ = 1 ↔ P

end Expr

/-- What the paper's formula sums over: the scalars, the first contents of the registers, and the values of a block. -/
inductive Guess
  | scalars | registers | block
deriving DecidableEq

instance : Fintype Guess := derive_fintype% _

/-- Written out in coordinates, the formula also sums over three multi-indices. The alternating machine has one tape for
each of these six summation variables. -/
abbrev SumVariable : Type := Guess ⊕ Fin 3

end SizeDepth
