import TriangleKeys.Cost.Numbers
import TriangleKeys.Cost.Writing

/-!
# Formulas

Most steps of the protocol and of the reduction fill a table whose entries are given by a formula in the entries of earlier
tables. A program evaluates the formula once for each entry. A circuit evaluates it for all entries in parallel, and reads
at computed addresses by sorting.
-/

namespace TriangleKeys
open Complexity

/-- An operation on numbers that takes time polynomial in their lengths, and has a polynomially bounded result. -/
structure Easy (g : ℕ → ℕ → ℕ) : Prop where
  time : BTime enc fun p : Binary ℕ × Binary ℕ => g p.1.val p.2.val
  short : ∃ c : ℕ, ∀ x y, g x y ≤ (x + y + 2) ^ c

/-- A formula in the size `n`, the bits `x` of the input and a number `k`. Its nested sums have `Õ(n ^ b)` terms. -/
inductive Formula : ℝ → (ℕ → (ℕ → F2) → ℕ → ℕ) → Prop
  | size {b} : Formula b fun n _ _ => n
  | arg {b} : Formula b fun _ _ k => k
  | read {b} : Formula b fun _ x k => (x k).val
  | op {b g F G} : Easy g → Formula b F → Formula b G → Formula b fun n x k => g (F n x k) (G n x k)
  | comp {b F G} : Formula b F → Formula b G → Formula b fun n x k => F n x (G n x k)
  | sum {b c N F} : Param N c → c ≤ b → Formula (b - c) F →
      Formula b fun n x k => ∑ j ∈ Finset.range (N n), F n x (k * N n + j)

/-- An element of `X n` is written with `Õ(n ^ a)` bits. -/
class Sized (X : ℕ → Type) [∀ n, Written (X n)] (a : outParam ℝ) : Prop where
  param : Param (fun n => length (X n)) a

end TriangleKeys
