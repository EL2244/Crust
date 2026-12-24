import FoldTower.TowerProtocol
/-! What a parameter row claims. -/
open Finset
open scoped NNReal
namespace FoldTowerTests

/-- With `g` ground bits the error `x` gives at least `N/100` bits. -/
def Bits (x : ℝ≥0) (g N : ℕ) : Prop := (x : ℝ) / 2 ^ g ≤ (2 : ℝ) ^ (-(N : ℝ) / 100)

/-- The way of a row; `τ'` is `τ`, less 3 if coded. -/
inductive WayN
  | values (D τ' : ℕ)
  | unique
  | count (ω d₁ d₂ : ℕ)

/-- `q = 2^lq`; grinding `gp` (points), `gf` (samples and folds), `gl` (rounds after a clear row); `Lp = ℒ⁺`;
`roots` of the sumcheck round in a fold; bits times 100 at samples, folds, `ζ`, points; the target in bits. -/
structure Row where
  (lq R l n k t gp gf gl a j J Lp m roots : ℕ)
  wn : WayN
  (bs bf bz bp target : ℕ)

namespace Row
variable (x : Row)
def q : ℕ := 2 ^ x.lq
def A : ℕ := x.a + (x.R - 1) * x.j
noncomputable def way : Way := match x.wn with
  | .values D τ' => .values D (((x.l - 1 : ℕ) / x.q) ^ τ')
  | .unique => .unique
  | .count ω d₁ d₂ => .count ω d₁ d₂

/-- The numeric hypotheses of the tower soundness theorem. -/
def Fits : Prop :=
  1 ≤ x.R ∧ x.R ≤ x.l ∧ 2 ≤ x.k ∧ x.k < x.n ∧ x.k ≤ 2 ^ (x.l - x.R) ∧ x.k + (x.R + 1) * x.j ≤ x.a ∧
  x.a ≤ x.n ∧ x.n * (x.k - 1) < x.a ^ 2 ∧ JJ x.n x.k x.a = x.J ∧
  match x.wn with
  | .values D _ => 1 ≤ D
  | .unique => x.n + x.k ≤ 2 * x.a
  | .count ω d₁ d₂ => x.j = 0 ∧ Star x.n x.k x.a ω d₁ d₂

/-- The labels of the tower soundness theorem give the listed bits, and these meet the target. -/
def Holds : Prop :=
  x.Fits ∧ Bits (x.way.η x.q x.n x.k x.a x.R) x.gf x.bs ∧
  Bits (x.way.L x.n x.k x.a * (x.roots / x.q) + x.way.ε x.q x.n x.k x.a x.j x.R) x.gf x.bf ∧
  Bits (zetaErr x.q x.k x.Lp) 0 x.bz ∧ Bits (ptsErr x.q x.n x.A x.t x.Lp x.m) x.gp x.bp ∧
  Bits (2 / x.q) x.gl (100 * x.target) ∧
  100 * x.target ≤ x.bs ∧ 100 * x.target ≤ x.bf ∧ 100 * x.target ≤ x.bz ∧ 100 * x.target ≤ x.bp

/-- A level has the numbers of the row. -/
def Matches {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F] (lv : Level B F) : Prop :=
  Fintype.card F = x.q ∧ lv.r + 1 = x.R ∧ lv.r + 1 + lv.ν = x.l ∧ lv.n = x.n ∧ lv.k = x.k ∧ lv.t = x.t ∧
  lv.a = x.a ∧ lv.j = x.j ∧ lv.way = x.way
end Row

/-- A leaf: `|K| = 2^64`, `|F| = 2^128`, `H = k/16`, `k₂ = k + 127`. -/
structure Leaf where
  (n k t gp gz A w r bs bz bp : ℕ)

def Leaf.Holds (x : Leaf) : Prop :=
  max (x.k + 2 * x.r + 1) (x.k + 3 * x.r) ≤ x.A ∧ 16 ∣ x.k ∧
  Bits ((x.w / 2 ^ 64) ^ (x.r + 1) * x.n.choose (x.k + 2 * x.r + 1) / (x.A - (x.r + 1)).choose (x.k + x.r))
    0 x.bs ∧
  Bits ((x.k / 16 + x.r - 1 : ℕ) / (2 ^ 128 - 2 ^ 64 : ℕ)) x.gz x.bz ∧
  Bits (((max x.A (x.k + 127 + x.r) - 1 : ℕ) / x.n) ^ x.t + x.t / 2 ^ 128) x.gp x.bp
end FoldTowerTests
