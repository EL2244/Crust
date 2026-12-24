import ShannonKEM.GeneralForm.Channel
import ShannonKEM.DecryptionFailures.PackedTables.BinomialTable
/-! This file defines the statements and sums that connect the parts of the failure bound, for the
case in which the message is zero. In particular, `Facts` says that the numbers in a `Nums` bound
the probabilities of events about the reliability of one inner block and the rank of its correct
symbol, and `Lin` lists the properties required of the code. -/
noncomputable section
namespace ShannonKEM.ReedSolomon
open Classical Counting
variable {Ξ : Type} {h n : ℕ}
/-- These numerical bounds are stored as numerators over `2 ^ s`. The list `T` holds the numerator
for each bit length `l` from 1 to `most + 1`, at entry `l - 1`. Each entry of `cuts` holds a
threshold on the reliability, followed by the numerators of `Nums.w` and `Nums.v`. -/
structure Nums where
  s : ℕ
  T : List ℕ
  cuts : List (ℕ × ℕ × ℕ)
/-- The paper's T(l): a bound on the probability that the rank of the correct symbol has `l` or more
binary digits. -/
def Nums.t (N : Nums) (l : ℕ) : ℚ := (N.T.getD (l - 1) 0 : ℕ) / (2 ^ N.s : ℕ)
/-- The `k`th threshold on the reliability, the paper's g_k. -/
def Nums.cut (N : Nums) (k : ℕ) : ℕ := (N.cuts.getD k (0, 0, 0)).1
/-- The factor by which T(l) falls if the reliability must also exceed the `k`th threshold. -/
def Nums.w (N : Nums) (k : ℕ) : ℚ := ((N.cuts.getD k (0, 0, 0)).2.1 : ℕ) / (2 ^ N.s : ℕ)
/-- The bound `N.v k` equals 1 when `k` is past the last entry of `N.cuts`. -/
def Nums.v (N : Nums) (k : ℕ) : ℚ := ((N.cuts.getD k (0, 0, 2 ^ N.s)).2.2 : ℕ) / (2 ^ N.s : ℕ)
/-- The bounds in `N` hold for one inner block, where `I` is the rank of the correct symbol and `S`
is the reliability of the block. -/
def Facts (I S : Ξ → ℕ) (most : ℕ) (N : Nums) : Prop := (∀ l, 1 ≤ l → l ≤ most + 1 → (Pr fun ξ => l ≤ Nat.size (I ξ)) ≤ N.t l ∧
  ∀ k, k < N.cuts.length → (Pr fun ξ => l ≤ Nat.size (I ξ) ∧ N.cut k < S ξ) ≤ N.w k * N.t l) ∧ ∀ k, k < N.cuts.length → (Pr fun ξ => I ξ = 0 ∧ S ξ ≤ N.cut k) ≤ N.v k
/-- The list `N.T` has `most + 1` entries. Over their ranges, `N.t` and `N.w` are nonincreasing,
`N.cut` is nondecreasing, and `N.v` is nondecreasing and at most 1. -/
def Nums.Ok (N : Nums) (most : ℕ) : Prop := N.T.length = most + 1 ∧ (∀ l, 1 ≤ l → N.t (l + 1) ≤ N.t l) ∧ ∀ k, k < N.cuts.length → N.v k ≤ N.v (k + 1) ∧ (k + 1 < N.cuts.length → N.cut k ≤ N.cut (k + 1) ∧ N.w (k + 1) ≤ N.w k)
/-- This is the weighted sum of `f` over lists of `j` independent bit lengths between 1 and
`most + 1` with tails `N.t`, so that a length `l` has weight `N.t l - N.t (l + 1)`. -/
def draw (N : Nums) (most : ℕ) : ℕ → (List ℕ → ℚ) → ℚ
  | 0, f => f []
  | j + 1, f => ∑ l ∈ Finset.range (most + 1), (N.t (l + 1) - N.t (l + 2)) * draw N most j fun r => f ((l + 1) :: r)
/-- When the `e` greatest bit lengths in `r` are erased, the others cost more than `c`. This means
that one of them exceeds `most`, or that their sum plus `eta` times the greatest of them exceeds
`c`. -/
def Over (e eta most c : ℕ) (r : List ℕ) : Prop := ∃ l, 1 ≤ l ∧ l ≤ most + 1 ∧ e < r.countP (l ≤ ·) ∧ (l = most + 1 ∨ c + e * l < (r.map (min l)).sum + eta * l)
/-- Each of `n` independent inner blocks is of the first kind with probability `a`, and of both
kinds with probability `b`. This is the probability that at least `x` blocks are of the first kind
and at least `y` are of both kinds. -/
def both (a b : ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, x, y => if x = 0 ∧ y = 0 then 1 else 0
  | n + 1, x, y => b * both a b n (x - 1) (y - 1) + (a - b) * both a b n (x - 1) y + (1 - a) * both a b n x y
/-- `N.y j k` is the weight given to a reliability that exceeds `k` of the thresholds. Its
successive differences are used in `Nums.idle`. -/
def Nums.y (N : Nums) (j : ℕ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => if k < N.cuts.length then NoiseLaw.m1 (j * N.w k) else 0
/-- The paper's W_j(x): the factor gained by asking that two of the `j` altered blocks are together
at least as reliable as `x` of the `n` others. -/
def Nums.idle (N : Nums) (j n x : ℕ) : ℚ := ∑ x2 ∈ Finset.range (x / 2 + 1), ∑ k ∈ Finset.range (N.cuts.length + 1), ∑ k' ∈ Finset.range (N.cuts.length + 1), (N.y j k - N.y j (k + 1)) * (N.y j k' - N.y j (k' + 1)) * both (N.v k) (N.v (min k k')) n (x - x2) x2
/-- The map `w` encodes an additive code of `n` symbols, of which `n - e` are free. -/
structure Lin {k : ℕ} (e : ℕ) (w : (Fin k → Symbol h) → Fin n → Symbol h) : Prop where
  add : ∀ c c' i, w (fun j => c j + c' j) i = w c i + w c' i
  far : ∀ c, (cn fun i => w c i ≠ 0) ≤ e → c = fun _ => 0
  few : ∀ V : Fin n → Prop, (cn fun c => ∀ i, ¬ V i → w c i = 0) ≤ 2 ^ (h * (cn V - e))
end ShannonKEM.ReedSolomon
