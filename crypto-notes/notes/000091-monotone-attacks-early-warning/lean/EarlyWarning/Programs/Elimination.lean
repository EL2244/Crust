import EarlyWarning.Programs.Calculus

/-!
# Solving linear systems

This form of Gaussian elimination takes the equations one at a time, and keeps the solutions of those so far as an affine space
`x + N c`. A new equation changes `N` by a matrix of rank one. There are no branches, so the same straight-line program
serves for systems of every rank.
-/

noncomputable section
namespace EarlyWarning
open Matrix

variable {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]

namespace Elimination

/-- A vector whose inner product with `u` is 1, unless `u` vanishes at all the listed positions. -/
def dualVector (u : κ → F) : List κ → κ → F
  | [] => 0
  | j :: rest => dualVector u rest + Pi.single j ((1 - u ⬝ᵥ dualVector u rest) * (u j)⁻¹)

theorem dotProduct_dualVector {u : κ → F} {l : List κ} (h : ∃ j ∈ l, u j ≠ 0) : u ⬝ᵥ dualVector u l = 1 := by
  induction l with
  | nil => simp at h
  | cons j rest ih =>
    rw [dualVector, dotProduct_add, dotProduct_single]
    by_cases hj : u j = 0
    · rw [hj, zero_mul, add_zero, ih (by simpa [hj] using h)]
    · rw [mul_left_comm, mul_inv_cancel₀ hj]
      ring

variable (F κ) in
/-- The pair `(x, N)` stands for the set of all `x + N c`. -/
abbrev Affine := (κ → F) × Matrix κ κ F

def point (S : Affine F κ) (c : κ → F) : κ → F := S.1 + S.2 *ᵥ c

/-- The points of `S` that satisfy `a ⬝ᵥ x = b`, if there are any. -/
def addEquation (a : κ → F) (b : F) (S : Affine F κ) : Affine F κ :=
  let z := S.2 *ᵥ dualVector (a ᵥ* S.2) Finset.univ.toList
  ((b - a ⬝ᵥ S.1) • z + S.1, S.2 - vecMulVec z (a ᵥ* S.2))

/-- Each point moves along one direction, by as much as it misses the equation. -/
theorem point_addEquation (a : κ → F) (b : F) (S : Affine F κ) (c : κ → F) :
    point (addEquation a b S) c = point S (c + (b - a ⬝ᵥ point S c) • dualVector (a ᵥ* S.2) Finset.univ.toList) := by
  simp only [point, addEquation, sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_add, mulVec_smul, dotProduct_add,
    dotProduct_mulVec]
  module

theorem range_addEquation {a x₀ : κ → F} {S : Affine F κ} (h : x₀ ∈ Set.range (point S)) (x : κ → F) :
    x ∈ Set.range (point (addEquation a (a ⬝ᵥ x₀) S)) ↔ x ∈ Set.range (point S) ∧ a ⬝ᵥ x = a ⬝ᵥ x₀ := by
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨c₀, rfl⟩ := h
    rw [point_addEquation]
    refine ⟨⟨_, rfl⟩, ?_⟩
    simp only [point, dotProduct_add, dotProduct_mulVec, dotProduct_smul, smul_eq_mul]
    by_cases hu : a ᵥ* S.2 = 0
    · simp [hu]
    · rw [dotProduct_dualVector (by simpa using Function.ne_iff.1 hu)]
      ring
  · rintro ⟨⟨c, rfl⟩, satisfied⟩
    exact ⟨c, by rw [point_addEquation, satisfied, sub_self, zero_smul, add_zero]⟩

/-- The solutions of the listed equations of `A x = b`. -/
def solutions (A : Matrix ι κ F) (b : ι → F) : List ι → Affine F κ
  | [] => (0, 1)
  | i :: rest => addEquation (A i) (b i) (solutions A b rest)

theorem range_solutions (A : Matrix ι κ F) (x₀ : κ → F) (l : List ι) (x : κ → F) :
    x ∈ Set.range (point (solutions A (A *ᵥ x₀) l)) ↔ ∀ i ∈ l, (A *ᵥ x) i = (A *ᵥ x₀) i := by
  induction l generalizing x with
  | nil => exact iff_of_true ⟨x, by simp [point, solutions]⟩ nofun
  | cons i rest ih =>
    rw [List.forall_mem_cons, ← ih, and_comm]
    exact range_addEquation (a := A i) ((ih x₀).2 fun _ _ => rfl) x

end Elimination

open Elimination

variable [Fintype ι]

/-- A solution of `A x = b`, if there is one. -/
def solveLinear (A : Matrix ι κ F) (b : ι → F) : κ → F := (solutions A b Finset.univ.toList).1

theorem mulVec_solveLinear {A : Matrix ι κ F} {b : ι → F} (solvable : ∃ x, A *ᵥ x = b) : A *ᵥ solveLinear A b = b := by
  obtain ⟨x₀, rfl⟩ := solvable
  exact funext fun i => (range_solutions A x₀ Finset.univ.toList _).1 ⟨0, by simp [point, solveLinear]⟩ i (by simp)

/-! ## The running time

Inverses are looked up in a table, which is written again each time. This is the term `6 m`. -/

variable {m : ℕ} [Fact m.Prime] [IsModulus m]

theorem Elimination.computes_dualVector (l : List κ) :
    Computes (fun u : κ → ZMod m => dualVector u l) (l.length * (4 * Fintype.card κ + 6 * m + 10)) := by
  have : NeZero m := ⟨IsModulus.pos.ne'⟩
  induction l with
  | nil => exact (IsWiring.const 0).computes.mono (by simp)
  | cons j rest ih =>
    have u : IsWiring fun p : (κ → ZMod m) × (κ → ZMod m) => p.1 := IsWiring.id.fst
    have w : IsWiring fun p : (κ → ZMod m) × (κ → ZMod m) => p.2 := IsWiring.id.snd
    have entry := ((IsWiring.const 1).computes.sub (u.computes.dotProduct w.computes)).mul
      ((Computes.table fun x : ZMod m => x⁻¹).comp (u.eval j).computes)
    have step := w.computes.vectorAdd (entry.wiring_comp (fun x => (Pi.single j x : κ → ZMod m)) (.update j (.const 0) .id))
    refine (ih.share (g := fun u w => w + (Pi.single j ((1 - u ⬝ᵥ w) * (u j)⁻¹) : κ → ZMod m)) step).mono (le_of_eq ?_)
    simp only [List.length_cons, ZMod.card, size_zmod]
    push_cast
    ring

/-- Compute `u = a N` and the amount by which `x` misses the equation, then the direction `z`, and then the new `x` and `N`. -/
theorem Elimination.computes_addEquation :
    Computes (fun p : ((κ → ZMod m) × ZMod m) × Affine (ZMod m) κ => addEquation p.1.1 p.1.2 p.2)
      (Fintype.card κ * (12 * Fintype.card κ + 6 * m + 14) + 2) := by
  have input : IsWiring fun p : ((κ → ZMod m) × ZMod m) × Affine (ZMod m) κ => p := .id
  have u : Computes (fun p : ((κ → ZMod m) × ZMod m) × Affine (ZMod m) κ => p.1.1 ᵥ* p.2.2) _ :=
    .pi fun j => input.fst.fst.computes.dotProduct (IsWiring.pi fun i => input.snd.snd.entry i j).computes
  have miss := input.fst.snd.computes.sub (input.fst.fst.computes.dotProduct input.snd.fst.computes)
  have known : IsWiring fun p : Affine (ZMod m) κ × (κ → ZMod m) × ZMod m => p := .id
  have z := known.fst.snd.computes.mulVec ((computes_dualVector Finset.univ.toList).comp known.snd.fst.computes)
  have all : IsWiring fun p : (Affine (ZMod m) κ × (κ → ZMod m) × ZMod m) × (κ → ZMod m) => p := .id
  have update := z.share (g := fun p z => (p.2.2 • z + p.1.1, p.1.2 - vecMulVec z p.2.1)) (.pair
    (.pi fun i => all.fst.snd.snd.computes.mulAdd (all.snd.eval i).computes (all.fst.fst.fst.eval i).computes)
    (.matrix fun i j => (all.fst.fst.snd.entry i j).computes.sub
      ((all.snd.eval i).computes.mul (all.fst.snd.fst.eval j).computes)))
  refine (update.comp (input.snd.computes.pair (u.pair miss))).mono (le_of_eq ?_)
  rw [Finset.length_toList, Finset.card_univ]
  ring

theorem computes_solveLinear : Computes (fun p : Matrix ι κ (ZMod m) × (ι → ZMod m) => solveLinear p.1 p.2)
    (Fintype.card ι * (Fintype.card κ * (12 * Fintype.card κ + 6 * m + 14) + 2)) := by
  have input : IsWiring fun p : Matrix ι κ (ZMod m) × (ι → ZMod m) => p := .id
  have (l : List ι) : Computes (fun p : Matrix ι κ (ZMod m) × (ι → ZMod m) => solutions p.1 p.2 l)
      (l.length * (Fintype.card κ * (12 * Fintype.card κ + 6 * m + 14) + 2)) := by
    induction l with
    | nil => exact (IsWiring.const ((0, 1) : Affine (ZMod m) κ)).computes.mono (by simp)
    | cons i rest ih =>
      have equation := (IsWiring.pi (input.fst.entry i)).prodMk (input.snd.eval i)
      exact (computes_addEquation.comp (equation.computes.pair ih)).mono (by simp [add_mul])
  simpa [solveLinear] using (this Finset.univ.toList).wiring_comp Prod.fst IsWiring.id.fst

end EarlyWarning
