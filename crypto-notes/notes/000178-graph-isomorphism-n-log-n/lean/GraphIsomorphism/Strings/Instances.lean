import GraphIsomorphism.Oracles.Loops
import Shared.Complexity.PermGroups.Coding

/-! Strings, windows and instances of string isomorphism (Section 5.3). -/

noncomputable section

namespace GraphIsomorphism

open Complexity Equiv PermGroups

/-- The number of binary digits of `n`. It stands for `log n` in all bounds, and is never zero. -/
def lg (n : ℕ) : ℕ := Nat.log 2 n + 1

section
variable {A Ω L : Type} [Group A] [MulAction A Ω]

/-- `Iso_C^W(x, y)`: the elements of `C` that take the letters of `x` in the window `W` to equal letters of `y`. -/
def isos (C : Set A) (W : Finset Ω) (x y : Ω → L) : Set A := {g | g ∈ C ∧ ∀ p ∈ W, y (g • p) = x p}

/-- `Aut_G^W(x)`. The middle condition holds by itself if the window is invariant. -/
def aut (G : Subgroup A) (W : Finset Ω) (x : Ω → L) : Subgroup A where
  carrier := {g | g ∈ G ∧ (∀ p, g • p ∈ W ↔ p ∈ W) ∧ ∀ p ∈ W, x (g • p) = x p}
  one_mem' := ⟨G.one_mem, by simp, by simp⟩
  mul_mem' := fun ⟨hg, w, e⟩ ⟨hh, w', e'⟩ => ⟨G.mul_mem hg hh, fun p => by rw [mul_smul, w, w'],
    fun p hp => by rw [mul_smul, e _ ((w' p).2 hp), e' p hp]⟩
  inv_mem' {g} := fun ⟨hg, w, e⟩ =>
    have w' (p) : g⁻¹ • p ∈ W ↔ p ∈ W := by rw [← w, smul_inv_smul]
    ⟨G.inv_mem hg, w', fun p hp => by rw [← e _ ((w' p).2 hp), smul_inv_smul]⟩

/-- `H` is a subgroup of `G`, and `H ∩ K` is the stabilizer in `G ∩ K` of a string on `W`, namely of the one that tells
its orbits apart. This is the second condition of Definition 7.3. -/
structure CutByString (W : Finset Ω) (K G H : Subgroup A) : Prop where
  le : H ≤ G
  mem : ∀ g ∈ G, g ∈ K → (∀ p ∈ W, ∃ h ∈ H, h ∈ K ∧ h • p = g • p) → g ∈ H

end

/-- An instance of string isomorphism: a group of permutations of `V`, which also acts on `Ω`, a window, and two
strings. -/
structure Instance (V Ω L : Type) where
  group : Subgroup (Perm V)
  window : Finset Ω
  (x y : Ω → L)

namespace Instance

variable {V Ω L : Type}

instance [Coded V] [Fintype V] [DecidableEq V] [Coded Ω] [Fintype Ω] [Coded L] : Coded (Instance V Ω L) :=
  .comap (fun I => (I.group, I.window, I.x, I.y)) (by rintro ⟨⟩ ⟨⟩ h; simpa using h)

/-- The set that is to be computed. -/
def solution [MulAction (Perm V) Ω] (I : Instance V Ω L) : Set (Perm V) := isos I.group I.window I.x I.y

end Instance

variable {α : Type} {V Ω L : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  [∀ a, Coded (Ω a)] [∀ a, Fintype (Ω a)] [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)]

/-- The points can be listed, the action on the positions of the strings can be computed, and the letters are short. -/
structure Effective (e : α → Tree) (V Ω L : α → Type) [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, Coded (Ω a)]
    [∀ a, Fintype (Ω a)] [∀ a, MulAction (Perm (V a)) (Ω a)] [∀ a, Coded (L a)] : Prop where
  points : Listed e V
  positions : Listed e Ω
  action : PAct e V Ω
  letters : Bounded e L

omit [∀ a, DecidableEq (V a)] in
theorem Effective.pull {e : α → Tree} (h : Effective e V Ω L) {α' : Type} {e' : α' → Tree} (φ : α' → α)
    (hφ : PTree e' fun a => e (φ a)) : Effective e' (fun a => V (φ a)) (fun a => Ω (φ a)) fun a => L (φ a) :=
  ⟨h.points.pull φ hφ, h.positions.pull φ hφ, h.action.pull φ hφ, h.letters.pull φ hφ⟩

/-- Every instance `I` of the given kind can be solved at the price `price a I`. -/
def Solves (O : α → Oracle) (e : α → Tree) (kind : ∀ a, Instance (V a) (Ω a) (L a) → Prop)
    (price : ∀ a, Instance (V a) (Ω a) (L a) → ℕ) : Prop :=
  Computes (fun p => O p.1.1) (sub (ext e fun a => Instance (V a) (Ω a) (L a)) fun p => kind p.1 p.2)
    (fun p => price p.1.1 p.1.2) fun p => p.1.2.solution

theorem Solves.call {O : α → Oracle} {e : α → Tree} {kind : ∀ a, Instance (V a) (Ω a) (L a) → Prop} {price}
    (h : Solves O e kind price) {α' : Type} {e' : α' → Tree} (φ : α' → α)
    (I : ∀ a, Instance (V (φ a)) (Ω (φ a)) (L (φ a)))
    (hφ : PTree e' fun a => e (φ a)) (hI : PTime e' I) (ok : ∀ a, kind (φ a) (I a)) :
    Computes (fun a => O (φ a)) e' (fun a => price (φ a) (I a)) fun a => (I a).solution :=
  Computes.pull h (fun a => ⟨⟨φ a, I a⟩, ok a⟩) (hφ.node hI)

theorem Solves.pull {O : α → Oracle} {e : α → Tree} {kind : ∀ a, Instance (V a) (Ω a) (L a) → Prop} {price}
    (h : Solves O e kind price) {α' : Type} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Solves (fun a => O (φ a)) e' (fun a => kind (φ a)) fun a => price (φ a) :=
  h.call (fun p : With fun a => kind (φ a) => φ p.1.1) (fun p => p.1.2) (hφ.pull _ PTree.self.fst)
    PTree.self.snd fun p => p.2

/-- Two cosets in `Sym(V)` with at most `bound` elements each can be intersected at the given price. -/
def Intersects (O : α → Oracle) (e : α → Tree) (V : α → Type) [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] (bound price : α → ℕ) : Prop :=
  Computes (fun p => O p.1.1) (sub (ext e fun a => Set (Perm (V a)) × Set (Perm (V a))) fun p =>
      IsCoset p.2.1 ∧ IsCoset p.2.2 ∧ p.2.1.ncard ≤ bound p.1 ∧ p.2.2.ncard ≤ bound p.1)
    (fun p => price p.1.1) fun p => p.1.2.1 ∩ p.1.2.2

theorem Intersects.pull {O : α → Oracle} {e : α → Tree} {bound price : α → ℕ} (h : Intersects O e V bound price)
    {α' : Type} {e' : α' → Tree} (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Intersects (fun a => O (φ a)) e' (fun a => V (φ a)) (fun a => bound (φ a)) fun a => price (φ a) :=
  Computes.pull h (fun p : With fun a (C : Set (Perm (V (φ a))) × Set (Perm (V (φ a)))) =>
      IsCoset C.1 ∧ IsCoset C.2 ∧ C.1.ncard ≤ bound (φ a) ∧ C.2.ncard ≤ bound (φ a) => ⟨⟨φ p.1.1, p.1.2⟩, p.2⟩)
    ((hφ.pull _ PTree.self.fst).node PTree.self.snd)

end GraphIsomorphism
