import NoAdvice.Method.Hybrids
import ThreeXors.Background.Library
import ThreeXors.Background.Circuits.LayersOfQuadraticPolynomials
import ThreeXors.Pads.Tree.TruncatedTree
import ThreeXors.ThinTables.RunningTime.SpanningThinSpaces

/-! # The three objects, for algorithms

Three XORs asks only that pads, a weak pseudorandom function and hard instances of the hint problem exist. A reduction
without advice has to draw them, together with their secrets: the factors of the pads, the keys of the function and the
hidden bits of the instances. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Pke.Keys Unif

variable {α α' : Type} [HasInput α] [HasInput α'] {e : α → Unif.Tree} {e' : α' → Unif.Tree}

/-- The parameter `φ a` is computed from a and belongs to the same input. Every notion of security passes along φ. -/
structure Extends (e' : α' → Unif.Tree) (e : α → Unif.Tree) (φ : α' → α) : Prop where
  code : PTree e' fun a => e (φ a)
  same : ∀ a, input (φ a) = input a := by intro; rfl

theorem Extends.refl : Extends e e fun a => a := ⟨.self, fun _ => rfl⟩
theorem Extends.fst {ι : α → Type} [∀ a, Coded (ι a)] : Extends (ext e ι) e fun p => p.1 := ⟨ptree_ext, fun _ => rfl⟩
theorem Extends.val {c : α → Prop} : Extends (sub e c) e fun p => p.1 := ⟨ptree_sub, fun _ => rfl⟩
theorem Extends.trans {α'' : Type} [HasInput α''] {e'' : α'' → Unif.Tree} {ψ : α'' → α'} {φ : α' → α}
    (h : Extends e'' e' ψ) (h' : Extends e' e φ) : Extends e'' e fun a => φ (ψ a) :=
  ⟨h'.code.pull ψ h.code, fun a => (h'.same _).trans (h.same a)⟩

/-! ## Pads -/
section Pads
variable {X : α → Type} [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- What a pad is asked for: a window D, and a cut S at every node. -/
abbrev PadRequest {X : Type} (T : PadTree X) : Type := Finset X × (T.Node → Finset X)

/-- The uniform version of `PadTree.Holds`. For every request, the factors P and Q are computed from the key and are
blind to their windows. With a uniform mask added, the array of their sums of products looks uniform among the arrays
that are blind to D. -/
def SecurePads (e : α → Unif.Tree) (T : ∀ a, PadTree (X a)) [∀ a, Coded (T a).Node] (idx : α → ℕ) : Prop :=
  ∃ P Q : ∀ a, PadRequest (T a) → (T a).Key → (T a).Node → V (idx a) → Table (X a),
    PTime (ext (ext e fun a => PadRequest (T a)) fun p => (T p.1).Key) (fun q => P q.1.1 q.1.2 q.2) ∧
    PTime (ext (ext e fun a => PadRequest (T a)) fun p => (T p.1).Key) (fun q => Q q.1.1 q.1.2 q.2) ∧
    (∀ a r k y i, P a r k y i ∈ Bl ((T a).win r.1 r.2 y 0)) ∧ (∀ a r k y j, Q a r k y j ∈ Bl ((T a).win r.1 r.2 y 1)) ∧
    Secure (ext e fun a => PadRequest (T a))
      (fun p => law fun (ω : (T p.1).Key × (V (idx p.1) × V (idx p.1) → (T p.1).mask p.2.1))
        (i : V (idx p.1) × V (idx p.1)) => (ω.2 i : Table (X p.1)) + ∑ y, P p.1 p.2 ω.1 y i.1 * Q p.1 p.2 ω.1 y i.2)
      fun p => law fun (t : V (idx p.1) × V (idx p.1) → Bl p.2.1) i => (t i : Table (X p.1))

end Pads

/-! ## The weak pseudorandom function -/

/-- The uniform version of `Helped`. The evaluation points can be drawn from the key, and are a shift of it for fixed
coins. Beside the points, the values of f look uniform. -/
def SecureFunction (e : α → Unif.Tree) (A : α → Type) [∀ a, Coded (A a)] [∀ a, Finite (A a)] {κ π : α → ℕ}
    (f : ∀ a, V (κ a) → V (π a) → F2) : Prop :=
  ∃ (Ω : α → Type) (_ : ∀ a, Coded (Ω a)) (_ : ∀ a, Finite (Ω a)) (_ : ∀ a, Nonempty (Ω a))
    (P : ∀ a, Ω a → V (κ a) → A a → V (π a)), Coins e Ω ∧
    PTime (ext (ext e Ω) fun p => V (κ p.1)) (fun q => P q.1.1 q.1.2 q.2) ∧ (∀ a ω, IsShift (P a ω)) ∧
    Secure e (fun a => law fun p : Ω a × V (κ a) => (P a p.1 p.2, fun i => f a p.2 (P a p.1 p.2 i)))
      fun a => law fun p : (Ω a × V (κ a)) × (A a → F2) => (P a p.1.1 p.1.2, p.2)

/-- The wires of a quadratic circuit. Level 0 is given. Each further wire is a quadratic polynomial in the level below,
with the coefficients c, where `none` stands for the constant 1. -/
def towerWires {W : Type} [Fintype W] (c : ℕ → W → Option W → Option W → F2) (base : W → F2) : ℕ → W → F2
  | 0 => base
  | d + 1 => fun w => ∑ i, ∑ j, c d w i j * (i.elim 1 (towerWires c base d) * j.elim 1 (towerWires c base d))

/-- The uniform version of `HasTower`: a quadratic circuit for f, of depth D and width S, is written in polynomial
time. -/
def UTower (e : α → Unif.Tree) {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] (f : ∀ a, X a → F2)
    (D S : α → ℕ) : Prop :=
  ∃ (W : α → Type) (_ : ∀ a, Coded (W a)) (_ : ∀ a, Fintype (W a)) (base : ∀ a, X a → W a → F2)
    (c : ∀ a, ℕ → W a → Option (W a) → Option (W a) → F2) (out : ∀ a, W a), Listed e W ∧ UAffine e base ∧
    PTime (ext e fun _ => ℕ) (fun p => c p.1 p.2) ∧ PTime e out ∧
    ∀ a, Fintype.card (W a) ≤ S a ∧ ∀ x, towerWires (c a) (base a x) (D a) (out a) = f a x

/-- The uniform version of `HasWeakPrf`: a secure function with 2^(4n + 3) evaluation points, whose quadratic circuit of
depth D and whose branching program, both of size 2^w, are written in polynomial time. -/
def HasFunction (e : α → Unif.Tree) (n w D : α → ℕ) : Prop :=
  ∃ (κ π : α → ℕ) (f : ∀ a, V (κ a) → V (π a) → F2), PTime e κ ∧ PTime e π ∧ (∀ a, κ a ≤ 2 ^ w a ∧ π a ≤ 2 ^ w a) ∧
    UTower e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) D (fun a => 2 ^ w a) ∧
    UProg e (fun a (p : V (κ a) × V (π a)) => f a p.1 p.2) (fun a => 2 ^ w a) ∧
    SecureFunction e (fun a => V (4 * n a + 3)) f

/-! ## The hint problem -/

/-- The uniform version of `¬Solved`. Hardness in the worst case becomes hardness on average: a public string ρ and
hidden bits c can be drawn together such that, given ρ and the labels, the bit `c v₀` is unpredictable. -/
def HardOnAverage (e : α → Unif.Tree) {R I P : α → Type} [∀ a, Coded (R a)] [∀ a, Coded (I a)] [∀ a, Finite (I a)]
    [∀ a, Coded (P a)] [∀ a, Finite (P a)] [∀ a, Nonempty (P a)] (φ : ∀ a, R a × (I a → F2) → I a → P a)
    (v₀ : ∀ a, I a) : Prop :=
  ∃ (Ω : α → Type) (_ : ∀ a, Coded (Ω a)) (_ : ∀ a, Finite (Ω a)) (_ : ∀ a, Nonempty (Ω a))
    (draw : ∀ a, Ω a → R a × (I a → F2)), Coins e Ω ∧ PTime (ext e Ω) (fun p => draw p.1 p.2) ∧
    Unpredictable e
      (fun a (p : Ω a × (I a → F2 → P a)) => ((draw a p.1).1, plant₂ (φ a (draw a p.1)) (draw a p.1).2 p.2))
      fun a p => (draw a p.1).2 (v₀ a)

/-- The uniform version of `HintHardAt`. With N = 2^y, a hint problem with labels of N bits is hard on average, and a
circuit of size N^8 for its labels is written in polynomial time. -/
def HasHint (e : α → Unif.Tree) (y : α → ℕ) : Prop :=
  ∃ (R I : α → Type) (_ : ∀ a, Coded (R a)) (_ : ∀ a, Fintype (R a)) (_ : ∀ a, Coded (I a)) (_ : ∀ a, Fintype (I a))
    (_ : ∀ a, Nontrivial (I a)) (φ : ∀ a, (R a → F2) × (I a → F2) → I a → V (2 ^ y a)) (v₀ : ∀ a, I a),
    Listed e R ∧ Listed e I ∧ PTime e v₀ ∧ (∀ a, Fintype.card (R a) + Fintype.card (I a) ≤ 2 ^ (8 * y a)) ∧
    UCirc e φ (fun a => 2 ^ (8 * y a)) ∧ HardOnAverage e φ v₀

end NoAdvice
