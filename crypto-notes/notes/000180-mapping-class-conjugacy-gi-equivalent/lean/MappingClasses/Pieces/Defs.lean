import MappingClasses.Curves.Defs

/-!
# The pieces of a curve system

The axes of a curve system cut the universal cover into *regions*, and each region is the universal cover of a piece. To
regard the piece as a punctured surface, we collapse everything that lies beyond a boundary line of the region to one
cusp. So a piece is given by a map `c`, its *collapse*, from the cusps of the surface onto the cusps of another surface.
The fibres of `c` are the *ends* of the region. They lie over the punctures of the piece, which are its ends in the
sense of Section 7.3.

Three distinct cusps are kept apart by exactly one region, the one at the centre of the ideal triangle that they span.
So `Ccw (c x) (c y) (c z)` is our way of saying that the region of `c` is the one at the centre of `x`, `y` and `z`.
-/

noncomputable section

namespace MappingClasses

open Equiv

/-- The class `φ` maps the curves in `R` onto those in `R'`. -/
def Carries (φ : Perm Cusp) (R R' : Set (Perm Cusp)) : Prop := ∀ γ, φ * γ * φ⁻¹ ∈ R' ↔ γ ∈ R

/-- `φ` takes the region of `c` to the region of `c'`, and acts on it as `g`. -/
def Induces (c c' : Cusp → Cusp) (φ g : Perm Cusp) : Prop := ∀ x, c' (φ x) = g (c x)

/-- `Y` is a piece of the curve system `R`, and `c` collapses the universal cover onto a region over `Y`. -/
structure Triangulation.IsPiece (T : Triangulation) (R : Set (Perm Cusp)) (Y : Triangulation) (c : Cusp → Cusp) :
    Prop where
  system : T.IsCurveSystem R
  surjective : Function.Surjective c
  ccw : ∀ {x y z}, Ccw (c x) (c y) (c z) → Ccw x y z
  /-- An end of the piece is a puncture of the surface or a side of a curve. -/
  fibre : ∀ y, (∃ x, c ⁻¹' {y} = {x}) ∨ ∃ γ ∈ R, c ⁻¹' {y} = leftOf γ
  /-- No curve of `R` runs through the region. -/
  side : ∀ γ ∈ R, ∃ y, leftOf γ ⊆ c ⁻¹' {y} ∨ leftOf γ⁻¹ ⊆ c ⁻¹' {y}
  /-- The fundamental group of the piece is the stabilizer of the region. -/
  mem_deck : ∀ δ, δ ∈ Y.deck ↔ ∃ γ ∈ T.deck, Induces c c γ δ

/-- A closed path of a piece, as a closed path of the surface. -/
def Triangulation.embed (T : Triangulation) (c : Cusp → Cusp) (δ : Perm Cusp) : Perm Cusp :=
  Classical.epsilon fun γ => γ ∈ T.deck ∧ Induces c c γ δ

/-- A piece is *tight* if it is triangulated by the segments into which the curves cut the edges of the surface. This is
the triangulation `T_Y` of Section 9 of note 000179 on braids. -/
def IsTight (c : Cusp → Cusp) : Prop := ∀ ⦃x y⦄, Farey x y → c x ≠ c y → Farey (c x) (c y)

/-- A list of all the pieces of a curve system: the centre of each triangle lies in exactly one of them. -/
structure Cut (T : Triangulation) (R : Set (Perm Cusp)) where
  count : ℕ
  piece : Fin count → Triangulation
  collapse : Fin count → Cusp → Cusp
  isPiece : ∀ i, T.IsPiece R (piece i) (collapse i)
  existsUnique : ∀ x y z, FareyTriangle x y z →
    ∃! i, ∃ δ ∈ T.deck, Ccw (collapse i (δ x)) (collapse i (δ y)) (collapse i (δ z))

/-- The class `φ` takes the piece `i` to the piece `j`, and `g` is its restriction. -/
def Cut.Restricts {T T' R R'} (C : Cut T R) (C' : Cut T' R') (φ : Perm Cusp) (i : Fin C.count) (j : Fin C'.count)
    (g : Perm Cusp) : Prop :=
  IsLift (C.piece i) (C'.piece j) g ∧ ∃ δ ∈ T'.deck, Induces (C.collapse i) (C'.collapse j) (δ * φ) g

/-- `g` is a *return map*: some positive power of `f` takes the piece of `c` to itself, and restricts to `g`. The power
need not be the first. -/
def Triangulation.IsReturnMap (T : Triangulation) (f : Perm Cusp) (c : Cusp → Cusp) (g : Perm Cusp) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ δ ∈ T.deck, Induces c c (δ * f ^ n) g

/-- `R` is a *reduction* of `f`: an invariant curve system on each of whose pieces the return maps are periodic or
pseudo-Anosov. -/
structure Triangulation.IsReduction (T : Triangulation) (f : Perm Cusp) (R : Set (Perm Cusp)) : Prop where
  system : T.IsCurveSystem R
  preserves : Preserves f R
  types : ∀ Y c g, T.IsPiece R Y c → T.IsReturnMap f c g → Y.IsPeriodic g ∨ Y.IsPseudoAnosov g

variable {c c' c'' : Cusp → Cusp} {φ ψ g h : Perm Cusp} {R R' : Set (Perm Cusp)}

theorem Carries.one : Carries 1 R R := fun γ => by simp

theorem Carries.inv (hφ : Carries φ R R') : Carries φ⁻¹ R' R := fun γ => by
  rw [← hφ]
  simp [mul_assoc]

theorem Induces.one : Induces c c 1 1 := fun _ => rfl

theorem Induces.mul (hψ : Induces c' c'' ψ h) (hφ : Induces c c' φ g) : Induces c c'' (ψ * φ) (h * g) := fun x =>
  (hψ (φ x)).trans (congrArg h (hφ x))

theorem Induces.inv (hφ : Induces c c' φ g) : Induces c' c φ⁻¹ g⁻¹ := fun x => g.injective <| by
  rw [← hφ]
  simp

theorem Induces.pow (hφ : Induces c c φ g) : ∀ n : ℕ, Induces c c (φ ^ n) (g ^ n)
  | 0 => .one
  | n + 1 => by simpa only [pow_succ] using (hφ.pow n).mul hφ

theorem Induces.zpow (hφ : Induces c c φ g) : ∀ n : ℤ, Induces c c (φ ^ n) (g ^ n)
  | (n : ℕ) => by simpa using hφ.pow n
  | .negSucc n => by simpa only [zpow_negSucc] using (hφ.pow (n + 1)).inv

theorem Induces.conj (hφ : Induces c c' φ g) (hψ : Induces c c ψ h) : Induces c' c' (φ * ψ * φ⁻¹) (g * h * g⁻¹) :=
  (hφ.mul hψ).mul hφ.inv

theorem Induces.unique (onto : Function.Surjective c) (hg : Induces c c' φ g) (hh : Induces c c' φ h) : g = h :=
  Equiv.ext fun y => by
    obtain ⟨x, rfl⟩ := onto y
    rw [← hg, hh]

theorem Induces.eq_iff (hφ : Induces c c' φ g) {x y : Cusp} : c' (φ x) = g y ↔ c x = y := by
  rw [hφ, g.injective.eq_iff]

end MappingClasses
