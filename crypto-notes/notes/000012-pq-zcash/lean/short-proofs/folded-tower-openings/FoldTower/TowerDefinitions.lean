import PolyMultipliers.OracleProofDefinitions
/-!
# Opening tests of folded Reed-Solomon towers: definitions

`Pr`, `ev`, `Proto`, `RBR`, `Knowledge`, `Doomed`, `Complete` are the shared definitions for interactive protocols.
The error of a round is the label of its coin in the protocol tree.
-/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels

/-! ## Tables and folds -/

/-- `2^h` entries. -/
abbrev Tab (h : ℕ) (V : Type) := (Fin h → Bool) → V

section Fold
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {h : ℕ}

def lo (f : Tab (h + 1) V) : Tab h V := fun b => f (Fin.cons false b)
def hi (f : Tab (h + 1) V) : Tab h V := fun b => f (Fin.cons true b)

/-- `f''`; `lag` selects the Lagrange basis, otherwise monomials. -/
def slope (lag : Bool) (f : Tab (h + 1) V) : Tab h V := if lag then hi f - lo f else hi f

/-- `f_y = f' + y f''`. -/
def fold (lag : Bool) (y : F) (f : Tab (h + 1) V) : Tab h V := lo f + y • slope lag f

/-- All variables folded: the value of the multilinear polynomial. -/
def foldAll (lag : Bool) : {h : ℕ} → (Fin h → F) → Tab h V → V
  | 0, _, f => f ![]
  | _ + 1, y, f => foldAll lag (Fin.tail y) (fold lag (y 0) f)

/-- A table of height `h` as the half `c` of a table of height `h + 1`. -/
def half (F : Type) [Field F] [Module F V] (c : Bool) : Tab h V →ₗ[F] Tab (h + 1) V where
  toFun g b := if b 0 = c then g (Fin.tail b) else 0
  map_add' g g' := by funext b; by_cases e : b 0 = c <;> simp [e]
  map_smul' a g := by funext b; by_cases e : b 0 = c <;> simp [e]

/-- Weights folded to match: `(1-y) w' + y w''`, or `y w' + w''` for monomials. -/
def foldW (lag : Bool) (y : F) (w : Dual F (Tab (h + 1) V)) : Dual F (Tab h V) :=
  if lag then (1 - y) • w.comp (half F false) + y • w.comp (half F true)
  else y • w.comp (half F false) + w.comp (half F true)
end Fold

/-! ## The numbers of the bounds -/

def cc (n a j : ℕ) : ℕ := 1 + (n - a) / (j + 1)
def JJ (n k a : ℕ) : ℕ := n * (a - k + 1) / (a ^ 2 - n * (k - 1))
def GG (n k a : ℕ) : ℕ := 3 * n / (2 * a - n - k + 1)
/-- The integer part of `N₀`. -/
def N0 (n k a d₁ d₂ : ℕ) : ℕ :=
  2 * d₁ * d₂ + d₁ * (1 + 4 * (k - 1) * d₂) * (n - (k - 1)) / (a - (k - 1))
/-- The hypotheses of the counting lemma; no subtraction in the bound is truncated. -/
def Star (n k a ω d₁ d₂ : ℕ) : Prop :=
  1 ≤ ω ∧ 1 ≤ d₁ ∧ d₁ ≤ d₂ ∧ ω ≤ d₂ + 1 ∧ (k - 1) * d₁ < ω * a ∧
  n * ∑ i ∈ range ω, (ω - i) * (d₂ + 1 - i) < ∑ i ∈ range (d₁ + 1), (ω * a - (k - 1) * i) * (d₂ + 1 - i)
noncomputable def eta (q J D R : ℕ) (κ : ℝ≥0) : ℝ≥0 :=
  ∑ i ∈ range R, (((q * J : ℝ≥0) / D) ^ 3 * κ) ^ ((i + 1 : ℕ) : ℝ)⁻¹

/-- The three ways. -/
inductive Way
  | values (D : ℕ) (κ : ℝ≥0)
  | unique
  | count (ω d₁ d₂ : ℕ)

def Way.L (n k a : ℕ) : Way → ℕ
  | count .. => JJ n k a
  | _ => 1
noncomputable def Way.η (q n k a R : ℕ) : Way → ℝ≥0
  | values D κ => eta q (JJ n k a) D R κ
  | _ => 0
noncomputable def Way.ε (q n k a j R : ℕ) : Way → ℝ≥0
  | values D κ => (D + cc n a j : ℕ) / q + eta q (JJ n k a) D R κ
  | unique => (max (cc n a j) (GG n k a) : ℕ) / q
  | count _ d₁ d₂ => (N0 n k a d₁ d₂ + d₁ * cc n a j : ℕ) / q
/-- The error at the points. -/
noncomputable def ptsErr (q n A t L m : ℕ) : ℝ≥0 := ((A - 1 : ℕ) / n) ^ t + L * m / q
/-- The error at the extra value. -/
noncomputable def zetaErr (q k L : ℕ) : ℝ≥0 := L.choose 2 * (k - 1 : ℕ) / q

/-! ## Rows, columns, values -/

/-- Domain, basis, and the `2^ν` cells that hold a row (any injective linear layout). -/
structure Code (B F : Type) [Field B] [Field F] where
  Dom : Finset B
  (k ν : ℕ)
  X : Fin k → B[X]
  deg : ∀ I, (X I).degree < k
  ind : LinearIndependent B X
  cells : (Fin k → F) →ₗ[F] Tab ν F
  inj : Function.Injective cells
  lag : Bool
  two : 2 ≤ k
  lt : k < #Dom

variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]

namespace Code
variable (c : Code B F) {h τ : ℕ}
abbrev n := #c.Dom
abbrev Row := Fin c.k → F
abbrev Oracle (h : ℕ) := c.Dom → Tab h F
/-- `τ` points with `h` row coordinates and `ν` others. -/
abbrev Pts (τ h : ℕ) := Fin τ → (Fin h → F) × (Fin c.ν → F)

noncomputable def poly (g : c.Row) : F[X] := ∑ I, C (g I) * (c.X I).map (algebraMap B F)
noncomputable def col (f : Tab h c.Row) (x : c.Dom) : Tab h F := fun b => ev (c.poly (f b)) x
/-- `S(f, U)`. -/
noncomputable def fit (f : Tab h c.Row) (U : c.Oracle h) : Finset c.Dom := {x | c.col f x = U x}
noncomputable def fitRow (g : c.Row) (W : c.Dom → F) : Finset c.Dom := {x | ev (c.poly g) x = W x}
/-- The multilinear extension of a row. -/
def ext (z : Fin c.ν → F) (g : c.Row) : F := foldAll true z (c.cells g)
/-- The value of a table. -/
def val (z : (Fin h → F) × (Fin c.ν → F)) (f : Tab h c.Row) : F := c.ext z.2 (foldAll c.lag z.1 f)
def foldO (y : F) (U : c.Oracle (h + 1)) : c.Oracle h := fun x => fold c.lag y (U x)
/-- The remaining coordinates. -/
def rest (z : c.Pts τ (h + 1)) : c.Pts τ h := fun p => (Fin.tail (z p).1, (z p).2)
/-- The values after a fold. -/
def move (z : c.Pts τ (h + 1)) (v s : Fin τ → F) (y : F) : Fin τ → F :=
  fun p => v p + (y - (z p).1 0) * s p
def Has (z : c.Pts τ h) (v : Fin τ → F) (f : Tab h c.Row) : Prop := ∀ p, c.val (z p) f = v p
def InFormat (W : Submodule B (Tab h F)) (f : Tab h c.Row) : Prop := ∀ I, (fun b => f b I) ∈ W

def Survivor (a : ℕ) (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)) (v s : Fin τ → F) (y : F)
    (g : Tab h c.Row) : Prop :=
  a ≤ #(c.fit g (c.foldO y U)) ∧ c.Has (c.rest z) (c.move z v s y) g

/-- `(λ, D)`-lined. -/
def Lined (a lam D : ℕ) (U : c.Oracle (h + 1)) (z : c.Pts τ (h + 1)) : Prop :=
  ∀ v s, ∃ (L : Finset (Tab (h + 1) c.Row)) (E : Finset F), #L ≤ lam ∧ #E ≤ D ∧
    ∀ y ∉ E, ∀ g, c.Survivor a U z v s y g → ∃ l ∈ L, g = fold c.lag y l

/-- Every fold is `(λ, D)`-lined for a pair with `P λ D` when it is reached, off bad sets of density `η`. -/
def AllLined (a : ℕ) (P : ℕ → ℕ → Prop) (η : ℝ≥0) : {h : ℕ} → c.Oracle h → c.Pts τ h → Prop
  | 0, _, _ => True
  | _ + 1, U, z => (∃ lam D, P lam D ∧ c.Lined a lam D U z) ∧
      ∃ bad : F → Prop, Pr bad ≤ η ∧ ∀ y, ¬ bad y → AllLined a P η (c.foldO y U) (c.rest z)

/-- Each nonzero multilinear polynomial in all coordinates but the first vanishes at all samples with
probability at most `κ`. -/
def Kills {Ξ : Type} [Fintype Ξ] (z : Ξ → c.Pts τ (h + 1)) (κ : ℝ≥0) : Prop :=
  ∀ T : Tab h (Tab c.ν F), T ≠ 0 →
    Pr (fun ξ => ∀ p, foldAll true (z ξ p).2 (foldAll c.lag (Fin.tail (z ξ p).1) T) = 0) ≤ κ

/-- Any unique decoder: it finds a row that misses at most `(|S| - k)/2` points of `S`. -/
def Decodes (dec : (c.Dom → F) → Finset c.Dom → c.Row) : Prop :=
  ∀ W S g, c.k + 2 * #(S \ c.fitRow g W) ≤ #S → dec W S = g
end Code

/-- All points fall in a fixed set `T` with probability at most `(|T|/n)^t`. -/
def Spread {X Q : Type} [Fintype X] [Fintype Q] {t : ℕ} (pts : Q → Fin t → X) : Prop :=
  ∀ T : Finset X, Pr (fun q => ∀ i, pts q i ∈ T) ≤ ((#T : ℝ) / Fintype.card X) ^ t

/-- Merging coins of degree `m`; the claim has weight 1. -/
def Merge {Γ I : Type} [Fintype Γ] [Fintype I] (cf : Γ → I → F) (m : ℕ) : Prop :=
  ∀ (e₀ : F) (e : I → F), e₀ ≠ 0 ∨ e ≠ 0 → Pr (fun γ => e₀ + ∑ i, cf γ i * e i = 0) ≤ m / Fintype.card F
end FoldTowerTests
