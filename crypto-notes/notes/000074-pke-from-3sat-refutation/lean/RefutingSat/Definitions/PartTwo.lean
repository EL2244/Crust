import RefutingSat.Definitions
import ThreeXors.Paper.StatementsInFull

/-!
# The other hypotheses of Part II

Theorems 1.1 and 1.2 mention nothing in this file. From *Three XORs* it takes only a format for writing down circuits: a
`Description l s m` has `l` inputs, `s` inner wires and `m` outputs, and `run` evaluates it.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Filter
open ThreeXors.Paper (Description)

variable {k n m M : ℕ}

/-! ## Partite formulas

In a `k`-partite formula, each of the `k` positions in a clause has its own `n` variables. Such a formula is written down like
any other, but an assignment has `k` parts. -/

/-- At each position `l`, the part `x l` gives the variable the value of the sign. -/
def PartiteFalsifies (x : Fin k → Fin n → F2) (C : Clause k n) : Prop := ∀ l, x l (C l).1 = (C l).2

/-- Some assignment in `k` parts falsifies none of the clauses. -/
def PartiteSatisfiable (Φ : Formula k n m) : Prop := ∃ x, ∀ i, ¬PartiteFalsifies x (Φ i)

/-- This is `HardToRefute` for uniform `k`-partite formulas with `n` variables in each part. -/
def PartiteHardToRefute (k n m S : ℕ) [NeZero n] : Prop :=
  ∀ A : Formula k n m → F2, HasCirc A S → ¬(1 / 2 ≤ (unif _).pr (A · = 1) ∧ ∀ Φ, A Φ = 1 → ¬PartiteSatisfiable Φ)

/-- **Definition 8.1.** This is `RefutationIsHard` for such formulas. -/
def PartiteRefutationIsHard (k : ℕ) (clauses size : ℝ → ℝ) : Prop :=
  ∀ᶠ v : ℕ in atTop, PartiteHardToRefute k (2 ^ v) ⌊clauses (2 ^ v)⌋₊ ⌊size (2 ^ v)⌋₊

/-- Refutation is hard for `k`-partite formulas, as Theorem 9.1 assumes, or for the usual ones, as in Section 5.1. -/
def HardInSomeModel (k : ℕ) (clauses size : ℝ → ℝ) : Prop :=
  PartiteRefutationIsHard k clauses size ∨ ∃ model, RefutationIsHard model k clauses size

/-! ## The hint problem -/

/-- The pairs of hints for the secret `x`. Pair `i` has `label i` in position `x i`, and noise in the other position. -/
def hints {ι L : Type} [Finite ι] [Finite L] [Nonempty L] (label : ι → L) (x : ι → F2) : Law (ι → F2 → L) :=
  law fun (noise : ι → L) i b => if b = x i then label i else noise i

/-- The public circuit of an instance with `M` secret bits. The format covers all circuits with `M ^ 3` gates
(`exists_description`). -/
abbrev PublicCircuit (M : ℕ) : Type := Description M (M ^ 3) (M * M)

/-- The output of the circuit `ρ` on the secret `x`, cut into `M` labels of `M` bits. -/
def labels (ρ : PublicCircuit M) (x : Str M) : Fin M → Str M := fun i j => ρ.run x (finProdFinEquiv (i, j))

/-- A probabilistic circuit of size `S` solves the hint problem with `M` secret bits. For *every* `ρ` and `x`, given `ρ` and
the hints, it finds the first bit of `x` with advantage `1 / S`. Its coins `ω` choose among finitely many circuits. -/
def HintSolved (M : ℕ) [NeZero M] (S : ℕ) : Prop :=
  ∃ (r : ℕ) (A : Fin (r + 1) → PublicCircuit M × (Fin M → F2 → Str M) → F2), (∀ ω, HasCirc (A ω) S) ∧
    ∀ ρ x, 1 / 2 + 1 / S ≤ (unif _).ex fun ω => (hints (labels ρ x) x).pr fun Y => A ω (ρ, Y) = x 0

/-- **Definition 7.3.** The hint problem is `(u, L)`-hard. -/
def HintIsHard (u L : ℕ) : Prop := ¬HintSolved (2 ^ u) (2 ^ L)

/-- It is `(u, level u)`-hard for all large `u`. -/
def HintsAreHard (level : ℕ → ℕ) : Prop := ∀ᶠ u in atTop, HintIsHard u (level u)

/-- With `M` secret bits, the problem needs a size above every power of `M`. -/
def HintsArePolynomiallyHard : Prop := ∀ j, HintsAreHard (j * ·)

/-- It needs a size that is exponential in some root of `M`. -/
def HintsAreSubexponentiallyHard : Prop := ∃ r > (0 : ℕ), HintsAreHard fun u => 2 ^ (u / r)

/-- It needs the size `2 ^ (log M) ^ γ`. This is the paper's HintHard(γ). -/
def HintsAreHardAtExponent (γ : ℝ) : Prop := HintsAreHard fun u => ⌊(u : ℝ) ^ γ⌋₊

/-! ## SAT in the worst case -/

/-- For all large `n`, no circuit of size `2 ^ n ^ σ` decides `k`-SAT on `n` variables. The input has one bit for each
possible clause. -/
def SatIsHard (k : ℕ) (σ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : (Clause k n → F2) → F2, HasCirc A ⌊(2 : ℝ) ^ (n : ℝ) ^ σ⌋₊ →
    ¬∀ Φ, A Φ = 1 ↔ ∃ x, ∀ C, Φ C = 1 → ¬Falsifies x C

end RefutingSat
