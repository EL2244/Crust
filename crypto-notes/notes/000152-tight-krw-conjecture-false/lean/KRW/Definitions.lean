import Mathlib
import Shared.Complexity.Definitions.Formula
import Shared.Probability.Definitions

/-!
# Definitions

Depth and size of Boolean functions, composition, and the readings of the KRW conjecture. The last two sections define
the chain function and the settings of the elementary example. The theorems of the introduction need neither.
-/

noncomputable section

namespace KRW

open Complexity Filter

variable {ι κ : Type}

/-- The logarithm to base 2. -/
def lg (n : ℕ) : ℝ := Real.logb 2 n

/-- A truth value as a number modulo 2. -/
def toF2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-! ## Functions, depth and size -/

/-- A total Boolean function of variables indexed by `ι`. A function on `n` bits is a `BoolFn (Fin n)`. -/
abbrev BoolFn (ι : Type) : Type := (ι → Bool) → Bool

/-- The function takes both values. -/
def BoolFn.NonConstant (f : BoolFn ι) : Prop := ∃ x y, f x ≠ f y

/-- The composition `(f ⋄ g)(x₁, …, xₘ) = f(g(x₁), …, g(xₘ))`. Its variable `(i, j)` is bit `j` of `xᵢ`. -/
def BoolFn.comp (f : BoolFn ι) (g : BoolFn κ) : BoolFn (ι × κ) := fun x => f fun i => g fun j => x (i, j)

@[inherit_doc] scoped infixr:75 " ⋄ " => BoolFn.comp

/-- The least depth of a De Morgan formula for `f`. -/
def D (f : BoolFn ι) : ℕ := sInf {d | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.depth = d}

/-- The least size of a De Morgan formula for `f`. Leaves that are constants are not counted, which matters only if `f` is
constant. -/
def L (f : BoolFn ι) : ℕ := sInf {s | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = s}

/-- The two measures for which the conjecture is made. -/
inductive Measure
  | depth
  | logSize

/-- `D(f)` or `log L(f)`. -/
def Measure.of : Measure → BoolFn ι → ℝ
  | .depth, f => D f
  | .logSize, f => lg (L f)

/-- The property `P` holds for a random function on `m` bits: it fails for a fraction of at most `2⁻ᵐ`. -/
def ForRandom (m : ℕ) (P : BoolFn (Fin m) → Prop) : Prop := 1 - 1 / 2 ^ m ≤ (unif (BoolFn (Fin m))).pr P

/-! ## Partial functions -/

/-- A partial Boolean function. In Mathlib, `b ∈ g x` says that `g` is defined at `x` and has the value `b`. -/
abbrev PartialFn (ι : Type) : Type := (ι → Bool) →. Bool

/-- A total function is a partial function that is defined everywhere. -/
def BoolFn.toPartial (f : BoolFn ι) : PartialFn ι := PFun.lift f

/-- The partial function takes both values. -/
def PartialFn.NonConstant (g : PartialFn ι) : Prop := ∀ b, ∃ x, b ∈ g x

/-- The composition is defined when all the values of `g` are defined, and `f` is defined on them. -/
def PartialFn.comp (f : PartialFn ι) (g : PartialFn κ) : PartialFn (ι × κ) := fun x =>
  Part.assert (∀ i, (g fun j => x (i, j)).Dom) fun defined => f fun i => (g fun j => x (i, j)).get (defined i)

@[inherit_doc] scoped infixr:75 " ⋄ₚ " => PartialFn.comp

/-- The total function `G` agrees with `g` wherever `g` is defined. -/
def BoolFn.Extends (G : BoolFn ι) (g : PartialFn ι) : Prop := ∀ x, ∀ b ∈ g x, G x = b

/-- The measure of a partial function is the least measure of a total function that extends it. -/
def Measure.ofPartial (M : Measure) (g : PartialFn ι) : ℝ := sInf (M.of '' {G : BoolFn ι | G.Extends g})

/-! ## Readings of the conjecture

The outer function `f` has `m` bits and the inner function `g` has `n`. Each reading but the last has two versions. -/

/-- Whether the inner function has to be total. -/
inductive Version
  | total
  | mayBePartial

/-- The inner functions that a version speaks of. -/
def Version.Allows (V : Version) (g : PartialFn ι) : Prop := g.NonConstant ∧ (V = .total → g.Dom = Set.univ)

/-- **The KRW conjecture** with a given loss: `M(f ⋄ g) ≥ M(f) + M(g) - loss(mn)` for all non-constant `f` and `g`. -/
def Conjecture (M : Measure) (loss : ℕ → ℝ) (V : Version) : Prop :=
  ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
    M.of f + M.ofPartial g - loss (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- (Self-composition): `M(g ⋄ g) ≥ (1 + ε) M(g) - O(log n)`. -/
def SelfComposition (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∃ c : ℝ, ∀ (n : ℕ) (g : PartialFn (Fin n)), V.Allows g →
    (1 + ε) * M.ofPartial g - c * lg n ≤ M.ofPartial (g ⋄ₚ g)

/-- (Minimum): `M(f ⋄ g) ≥ (1 + ε) min {M(f), M(g)} - O(log mn)`. -/
def Minimum (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∃ c : ℝ, ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
    (1 + ε) * min (M.of f) (M.ofPartial g) - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- (Every-inner): on top of every `g` with at most `2^(εm)` bits, some `f` adds `εm`. -/
def EveryInner (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : PartialFn (Fin n)), lg n ≤ ε * m → V.Allows g →
    ∃ f : BoolFn (Fin m), M.ofPartial g + ε * m ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- Each function adds a fraction of its measure: `M(f ⋄ g) ≥ α M(f) + β M(g) - O(log mn)` with `α + β > 1`. -/
def Fractions (M : Measure) (V : Version) : Prop :=
  ∃ α β c : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 1 < α + β ∧
    ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
      α * M.of f + β * M.ofPartial g - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- For every `g`, at least half of all `f` satisfy `M(f ⋄ g) ≥ ε M(f) + M(g) - O(log mn)`. -/
def RandomOuter (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∃ c : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : PartialFn (Fin n)), V.Allows g →
    1 / 2 ≤ (unif (BoolFn (Fin m))).pr fun f =>
      ε * M.of f + M.ofPartial g - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- **The weak KRW conjecture**: under every `f`, some `g` on `n` bits adds depth `n - O(log mn)`. -/
def WeakConjecture : Prop :=
  ∃ c : ℝ, ∀ (m n : ℕ) (f : BoolFn (Fin m)), f.NonConstant → 2 ≤ n →
    ∃ g : BoolFn (Fin n), (D f : ℝ) + n - c * lg (m * n) ≤ D (f ⋄ g)

/-! ## Chains -/

/-- The input bits of a chain: an `l × t` matrix `Y`, and for each of `N` links a `t × l` matrix `R`, a bit `ν` and a `t × t`
matrix `Z`. (The paper writes `λ` for `l`.) -/
inductive ChainBit (N l t : ℕ)
  | Y (a : Fin l) (c : Fin t)
  | R (i : Fin N) (r : Fin t) (a : Fin l)
  | ν (i : Fin N)
  | Z (i : Fin N) (r c : Fin t)
deriving DecidableEq, Fintype

namespace Chain

variable {N l t : ℕ} (x : ChainBit N l t → Bool)

/-- The part that all the ciphertexts have in common. -/
def Y : Matrix (Fin l) (Fin t) (ZMod 2) := .of fun a c => toF2 (x (.Y a c))

/-- A share of the key. -/
def R (i : Fin N) : Matrix (Fin t) (Fin l) (ZMod 2) := .of fun r a => toF2 (x (.R i r a))

/-- A share of the plaintext. -/
def ν (i : Fin N) : ZMod 2 := toF2 (x (.ν i))

/-- The ciphertexts for the running totals, starting with `Z₀ = 0`. -/
def Z : Fin (N + 1) → Matrix (Fin t) (Fin t) (ZMod 2) := Fin.cons 0 fun i => .of fun r c => toF2 (x (.Z i r c))

/-- All the conditions between neighbours hold. -/
def Consistent : Prop := ∀ i : Fin N, Z x i.succ = Z x i.castSucc + R x i * Y x + ν x i • 1

end Chain

open Classical in
/-- The chain function is the parity of the shares `ν` on a consistent input, and `0` on any other. -/
def chain (N l t : ℕ) : BoolFn (ChainBit N l t) := fun x => Chain.Consistent x ∧ ∑ i, Chain.ν x i = 1

/-! ## Formulas over the full binary basis, and strong composition -/

/-- A formula whose gates are arbitrary functions of two bits. -/
inductive BinaryFormula (ι : Type)
  | const (b : Bool)
  | lit (i : ι) (b : Bool)
  | gate (op : Bool → Bool → Bool) (F G : BinaryFormula ι)

def BinaryFormula.eval : BinaryFormula ι → BoolFn ι
  | const b, _ => b
  | lit i b, x => x i == b
  | gate op F G, x => op (F.eval x) (G.eval x)

/-- The number of occurrences of variables. -/
def BinaryFormula.size : BinaryFormula ι → ℕ
  | const _ => 0
  | lit _ _ => 1
  | gate _ F G => F.size + G.size

/-- In the strong composition, Alice holds a matrix `x` on which `f ⋄ g` is `1`, and Bob a matrix `y` on which it is `0`. They
have to find an entry `v` in which the matrices differ, in a row on which `g` differs. -/
def StrongComposition (f : BoolFn ι) (g : BoolFn κ) (x y : ι × κ → Bool) (v : ι × κ) : Prop :=
  (f ⋄ g) x = true → (f ⋄ g) y = false → x v ≠ y v ∧ g (fun j => x (v.1, j)) ≠ g (fun j => y (v.1, j))

end KRW
