import Lueck.Definitions.Approximation

/-!
# The group and the matrix

The objects of Sections 3 and 4. They are needed to read the statements that say which matrix and which chains do the
job, and are not needed for the main theorem or its corollaries.
-/

noncomputable section

open Polynomial Monoid Multiplicative MatrixGroups

namespace Lueck

/-- The functions on `F` that are polynomials of degree at most `d`. -/
def degreeAtMost (F : Type*) [Field F] (d : ℕ) : Submodule F (F → F) := (degreeLE F d).map (.pi fun t => leval t)

/-- A prime `p`, a power `h` of `p` with `h > 2p`, and a field `F` with `h²` elements. -/
structure Setting where
  p : ℕ
  [prime : Fact p.Prime]
  h : ℕ
  h_eq_pow : ∃ e, h = p ^ e
  h_large : 2 * p < h
  F : Type
  [field : Field F]
  [fintype : Fintype F]
  [algebra : Algebra (ZMod p) F]
  card_F : Fintype.card F = h ^ 2

namespace Setting

attribute [instance] prime field fintype algebra

variable (S : Setting)

/-- The size of the field. -/
def q : ℕ := S.h ^ 2

/-- The degree that is permitted on a line. -/
def d : ℕ := 2 * S.h

instance : CharP S.F S.p := charP_of_injective_algebraMap (algebraMap (ZMod S.p) S.F).injective S.p

theorem h_ne_zero : S.h ≠ 0 := Nat.ne_zero_of_lt S.h_large

theorem add_pow_h (s t : S.F) : (s + t) ^ S.h = s ^ S.h + t ^ S.h := by
  obtain ⟨e, he⟩ := S.h_eq_pow
  rw [he, add_pow_char_pow]

/-! ## The groups -/

/-- The free product of two copies of the additive group of `F`. The map `toMatrix` identifies it with the paper's group
of matrices. -/
abbrev G : Type := Coprod (Multiplicative S.F) (Multiplicative S.F)

/-- A step of `t` along a row. -/
def u₁ (t : S.F) : S.G := Coprod.inl (ofAdd t)

/-- A step of `t` along a column. -/
def u₂ (t : S.F) : S.G := Coprod.inr (ofAdd t)

/-- The steps as matrices over `F[z]`, whose variable Lean calls `X`. -/
def toMatrix : S.G →* SL(2, S.F[X]) :=
  Coprod.lift
    (.mk' (fun t => ⟨!![1, C (t.toAdd ^ S.h) * X; 0, 1], by simp⟩) fun s t =>
      Subtype.ext (.trans (by simp [add_pow_h, add_mul, add_comm]) (Matrix.mul_fin_two ..).symm))
    (.mk' (fun t => ⟨!![1, 0; C t.toAdd * X, 1], by simp⟩) fun s t =>
      Subtype.ext (.trans (by simp [add_mul]) (Matrix.mul_fin_two ..).symm))

/-- The point of the grid `F²` at which a walk from the origin ends: `u₁ a ↦ (a, 0)` and `u₂ b ↦ (0, b)`. -/
def position : S.G →* Multiplicative S.F × Multiplicative S.F := Coprod.toProd

/-- The closed walks, which form the fundamental group of the grid. -/
def H : Subgroup S.G := S.position.ker

/-- The walk around a rectangle. -/
def γ (a b : S.F) : S.H := ⟨S.u₁ a * S.u₂ b * S.u₁ (-a) * S.u₂ (-b), by simp [H, position, u₁, u₂]⟩

/-- The matrix of a walk modulo `z ^ m`. -/
def reduction (m : ℕ) : S.G →* SL(2, AdjoinRoot (X ^ m : S.F[X])) :=
  (Matrix.SpecialLinearGroup.map (AdjoinRoot.mk _)).comp S.toMatrix

/-- The congruence subgroup `Nₘ`. -/
abbrev N (m : ℕ) : Subgroup S.G := (S.reduction m).ker

/-- The trace to the prime field, with its value read in `F`. -/
def trace : S.F →+ S.F := (algebraMap (ZMod S.p) S.F).toAddMonoidHom.comp (Algebra.trace (ZMod S.p) S.F).toAddMonoidHom

/-- The endomorphism that replaces every step of `t` by a step of `trace t`. -/
def π : S.G →* S.G := Coprod.map S.trace.toMultiplicative S.trace.toMultiplicative

/-- The subgroup `Kⱼ`, whose cosets are the blocks. -/
abbrev K (j : ℕ) : Subgroup S.G := (S.N j).comap S.π

/-! ## Solutions -/

/-- The functions on the cover `G ⧸ N` that have degree at most `d` along every row and every column. -/
def solutions (N : Subgroup S.G) [N.Normal] : Submodule S.F (S.G ⧸ N → S.F) where
  carrier := {f | ∀ g, (fun t => f (g * S.u₁ t)) ∈ degreeAtMost S.F S.d ∧
    (fun t => f (g * S.u₂ t)) ∈ degreeAtMost S.F S.d}
  zero_mem' _ := ⟨zero_mem _, zero_mem _⟩
  add_mem' hf hf' g := ⟨add_mem (hf g).1 (hf' g).1, add_mem (hf g).2 (hf' g).2⟩
  smul_mem' a _ hf g := ⟨Submodule.smul_mem _ a (hf g).1, Submodule.smul_mem _ a (hf g).2⟩

/-- The dimension of the space of solutions, divided by the number `[H : N]` of sheets. -/
def ν (N : Subgroup S.G) [N.Normal] : ℝ := (Module.finrank S.F (S.solutions N) : ℝ) / N.relIndex S.H

/-! ## The matrix -/

/-- There is an equation for each point `(a, b)` of the grid. -/
abbrev Equation : Type := S.F × S.F

/-- The unknowns are the coefficients of the polynomials on the rows (`inl b`) and on the columns (`inr a`). -/
abbrev Unknown : Type := (S.F ⊕ S.F) × Fin (S.d + 1)

open Classical in
/-- The matrix of the equations (3.1), `∑ₖ bᵏ Y(a, k) - γ(a, b) ∑ₖ aᵏ X(b, k) = 0`. -/
def M : Matrix S.Equation S.Unknown (MonoidAlgebra S.F S.H) := .of fun
  | (a, b), (.inr a', k) => if a' = a then .single 1 (b ^ k.val) else 0
  | (a, b), (.inl b', k) => if b' = b then .single (S.γ a b) (-a ^ k.val) else 0

end Setting

end Lueck
