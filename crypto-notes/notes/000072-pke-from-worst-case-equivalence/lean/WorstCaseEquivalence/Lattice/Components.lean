import WorstCaseEquivalence.Lattice.Center
import WorstCaseEquivalence.Lattice.ClassAverage

/-!
# A component of the group ring (Section 7.1)

Let the component `E` belong to `f` conjugate characters of degree `r`, each with multiplicity `m` in `ℂⁿ`. Then `E` has trace
`f r m`, the component has dimension `d = f r²`, and its center has dimension `f`. Here the consequences of these formulas,
and of Schur's orthogonality relations, are proved without characters, over any field whose characteristic is zero or above
`n`.
-/

noncomputable section
namespace WorstCaseEquivalence
open Equiv Matrix Module

variable {n : ℕ} {F : Type} [Field F] {G : Subgroup (Perm (Fin n))} {E P X Y z : Square F n} {φ : Operator F n}

/-- The trace form is nondegenerate on the center. -/
theorem IsCentral.eq_of_forall_trace (hF : CharAbove F n) (hX : IsCentral G X) (hY : IsCentral G Y)
    (h : ∀ z, IsCentral G z → (z * X).trace = (z * Y).trace) : X = Y :=
  sub_eq_zero.1 <| hF.eq_zero_of_forall_trace (hX.sub hY).mem fun g hg => by
    rw [← (hX.sub hY).trace_mul_classAverage hF, trace_mul_comm, mul_sub, trace_sub,
      h _ (isCentral_classAverage (groupAlgebra.perm_mem hg)), sub_self]

variable (G) in
/-- The operator commutes with permutations of the rows and of the columns. -/
structure IsInvariantOperator (φ : Operator F n) : Prop where
  left : ∀ g ∈ G, ∀ X, φ (permMatrix F g * X) = permMatrix F g * φ X
  right : ∀ g ∈ G, ∀ X, φ (X * permMatrix F g) = φ X * permMatrix F g

theorem IsInvariantOperator.mul_left (hφ : IsInvariantOperator G φ) (hY : Y ∈ groupAlgebra F G) (X : Square F n) :
    φ (Y * X) = Y * φ X :=
  groupAlgebra.induction (p := fun Y => φ (Y * X) = Y * φ X) hY (fun g hg => hφ.left g hg X)
    (fun _ _ h h' => by simp only [add_mul, map_add, h, h']) fun _ _ h => by simp only [Matrix.smul_mul, map_smul, h]

theorem IsInvariantOperator.isCentral (hφ : IsInvariantOperator G φ) (h : φ 1 ∈ groupAlgebra F G) : IsCentral G (φ 1) :=
  ⟨h, fun g hg => by rw [← hφ.left g hg, ← hφ.right g hg, mul_one, one_mul]⟩

variable (G) in
/-- The operator that sends `X` to the mean of `tr (X g⁻¹) • E g`. -/
def frameOperator (E : Square F n) : Operator F n := groupAverage F G fun g =>
  (traceLinearMap (Fin n) F F ∘ₗ LinearMap.mulRight F (permMatrix F g⁻¹)).smulRight (E * permMatrix F g)

theorem frameOperator_apply (E X : Square F n) :
    frameOperator G E X = groupAverage F G fun g => (X * permMatrix F g⁻¹).trace • (E * permMatrix F g) := groupAverage.apply _ X

theorem trace_comp_frameOperator (φ : Operator F n) (E : Square F n) : LinearMap.trace F _ (φ ∘ₗ frameOperator G E) =
    groupAverage F G fun g => (φ (E * permMatrix F g) * permMatrix F g⁻¹).trace := by
  have : φ ∘ₗ frameOperator G E = groupAverage F G fun g =>
      (traceLinearMap (Fin n) F F ∘ₗ LinearMap.mulRight F (permMatrix F g⁻¹)).smulRight (φ (E * permMatrix F g)) :=
    LinearMap.ext fun X => by
      rw [LinearMap.comp_apply, frameOperator_apply, groupAverage.map, groupAverage.apply]
      exact groupAverage.congr fun g _ => φ.map_smul ..
  rw [this, groupAverage.map]
  exact groupAverage.congr fun g _ => LinearMap.trace_smulRight ..

theorem frameOperator_mem (E X : Square F n) : frameOperator G E X ∈ component G E :=
  frameOperator_apply E X ▸ groupAverage.mem fun _ hg => Submodule.smul_mem _ _ ⟨_, groupAlgebra.perm_mem hg, rfl⟩

theorem IsCentral.invariant_frameOperator (hE : IsCentral G E) : IsInvariantOperator G (frameOperator G E) where
  left h hh X := by
    rw [frameOperator_apply, frameOperator_apply, groupAverage.mul_left, ← groupAverage.comp_mul_left hh]
    refine groupAverage.congr fun g _ => ?_
    rw [_root_.mul_inv_rev, permMatrix_mul, ← mul_assoc, trace_mul_comm]
    simp [permMatrix_mul, ← mul_assoc, hE.comm h hh]
  right h hh X := by
    rw [frameOperator_apply, frameOperator_apply, groupAverage.mul_right, ← groupAverage.comp_mul_right hh]
    refine groupAverage.congr fun g _ => ?_
    rw [mul_assoc, ← permMatrix_mul]
    simp [permMatrix_mul g, mul_assoc]

namespace IsComponent
variable (hF : CharAbove F n) (hE : IsComponent G E)
include hE

theorem mem_component : X ∈ component G E ↔ X ∈ groupAlgebra F G ∧ E * X = X :=
  ⟨by rintro ⟨Y, hY, rfl⟩; exact ⟨mul_mem hE.mem hY, by simp [← mul_assoc, hE.idem]⟩, fun h => ⟨X, h⟩⟩

theorem mul_mem_component (hY : Y ∈ groupAlgebra F G) (hX : X ∈ component G E) : Y * X ∈ component G E := by
  obtain ⟨X, hX, rfl⟩ := hX
  exact ⟨Y * X, (groupAlgebra F G).mul_mem hY hX, by simp [← mul_assoc, hE.commute hY]⟩

include hF

/-- **An invariant operator with proportional traces is a scalar** on the component. This stands for Lemma 7.3(c). -/
theorem eq_smul_of_traces {t : F} (invariant : IsInvariantOperator G φ) (range : ∀ X, φ X ∈ component G E)
    (traces : ∀ z, IsCentral G z → LinearMap.trace F _ (LinearMap.mulLeft F z ∘ₗ φ) * E.trace = t * (z * E).trace)
    (hX : X ∈ groupAlgebra F G) : (finrank F (component G E) : F) • φ X = t • (E * X) := by
  obtain ⟨mem, unit⟩ := hE.mem_component.1 (range 1)
  have central := invariant.isCentral mem
  have action {X} (hX : X ∈ groupAlgebra F G) : φ X = φ 1 * X := by rw [← central.commute hX, ← invariant.mul_left hX, mul_one]
  suffices (finrank F (component G E) : F) • φ 1 = t • E by rw [action hX, ← Matrix.smul_mul, this, Matrix.smul_mul]
  refine (central.smul _).eq_of_forall_trace hF (hE.toIsCentral.smul t) fun z hz => ?_
  have := hE.trace_proportional hF (hz.mul central) (U := component G E) (φ := LinearMap.mulLeft F z ∘ₗ φ)
    (fun X hX => (hE.mem_component.1 hX).2) (fun y hy X => hE.mul_mem_component hy.mem)
    (fun X => hE.mul_mem_component hz.mem (range X)) fun X hX => by
      rw [mul_assoc, ← action (hE.mem_component.1 hX).1]; rfl
  rw [traces z hz, mul_assoc, hE.commute mem, unit] at this
  simpa using this.symm

/-- **The matrices `E g` form a tight frame** in the component. This is Schur's orthogonality relation. -/
theorem tight_frame (hX : X ∈ groupAlgebra F G) : (finrank F (component G E) : F) • frameOperator G E X = E.trace • (E * X) := by
  refine hE.eq_smul_of_traces hF hE.invariant_frameOperator (frameOperator_mem E) (fun z _ => ?_) hX
  rw [trace_comp_frameOperator, mul_comm, groupAverage.eq_const hF (x := (z * E).trace)]
  simp [mul_assoc]

theorem finrank_ne_zero : (finrank F (component G E) : F) ≠ 0 := fun h => by
  have := hE.tight_frame hF (one_mem _)
  rw [h, zero_smul, mul_one] at this
  exact smul_ne_zero (hE.trace_ne_zero hF) hE.ne_zero this.symm

/-- **The class average of a projection is a scalar** on a component, namely the share of the component that it keeps. -/
theorem mul_classAverage_of_idem (hP : P ∈ groupAlgebra F G) (idem : P * P = P) :
    E * classAverage G P = ((E * P).trace / E.trace) • E := by
  refine (hE.toIsCentral.mul (isCentral_classAverage hP)).eq_of_forall_trace hF (hE.toIsCentral.smul _) fun z hz => ?_
  have mem := mul_mem hE.mem hP
  have unit : E * (E * P) = E * P := by rw [← mul_assoc, hE.idem]
  have idem : E * P * (E * P) = E * P := by rw [mul_assoc, ← mul_assoc P, hE.commute hP, mul_assoc, idem, unit]
  rw [← mul_assoc, (hz.mul hE.toIsCentral).trace_mul_classAverage hF, mul_assoc]
  generalize E * P = R at *
  have fixed : ∀ X ∈ LinearMap.range (LinearMap.mulLeft F R), R * X = X := by rintro _ ⟨X, rfl⟩; simp [← mul_assoc, idem]
  have stable (y) (hy : IsCentral G y) (X) : y * (R * X) ∈ LinearMap.range (LinearMap.mulLeft F R) :=
    ⟨y * X, by simp [← mul_assoc, hy.commute mem]⟩
  have trace := hE.trace_proportional hF hz (U := LinearMap.range (LinearMap.mulLeft F R)) (φ := sandwich (z * R) 1)
    (by rintro _ ⟨X, rfl⟩; simp [← mul_assoc, unit]) (by rintro y hy _ ⟨X, rfl⟩; exact stable y hy X)
    (fun X => by simpa [mul_assoc] using stable z hz X) fun X hX => by simp [mul_assoc z, fixed X hX]
  have rank := trace_of_projection (U := LinearMap.range (LinearMap.mulLeft F R)) (φ := sandwich R 1) (c := 1)
    (fun X => ⟨X, by simp⟩) fun X hX => by simp [fixed X hX]
  rw [trace_sandwich] at trace rank
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hE.trace_ne_zero hF)]
  refine mul_right_cancel₀ (hE.trace_one_ne_zero hF) ?_
  linear_combination trace - (z * E).trace * rank

end IsComponent

/-- **In place of (7.2):** `f d ≤ (tr E)²` over `ℚ`. The center lies among the matrices `E X` that commute with `G`, and the
frame counts these. -/
theorem IsComponent.finrank_centerOf_mul_le {E : Square ℚ n} (hE : IsComponent G E) :
    (finrank ℚ (centerOf G E) : ℚ) * finrank ℚ (component G E) ≤ E.trace ^ 2 := by
  let φ : Operator ℚ n := groupAverage ℚ G fun g => sandwich (permMatrix ℚ g⁻¹) (E * permMatrix ℚ g)
  have apply (X) : φ X = classAverage G (X * E) :=
    (groupAverage.apply _ X).trans (groupAverage.congr fun g _ => by simp [mul_assoc])
  have fixed {X : Square ℚ n} (comm : ∀ g ∈ G, permMatrix ℚ g * X = X * permMatrix ℚ g) (unit : X * E = X) : φ X = X := by
    rw [apply, unit]
    exact groupAverage.eq_const charAbove_rat fun g hg => by rw [mul_assoc, ← comm g hg, ← mul_assoc, permMatrix_inv_mul, one_mul]
  have le : centerOf G E ≤ LinearMap.range φ := fun z hz => ⟨z, fixed hz.1.comm ((hE.commute hz.1.mem).trans hz.2)⟩
  have rank := trace_of_projection (U := LinearMap.range φ) (φ := φ) (c := 1) (fun X => ⟨X, rfl⟩) <| by
    rintro _ ⟨X, rfl⟩
    rw [one_smul, apply X]
    refine fixed (fun g => classAverage_comm _) ((groupAverage.mul_right ..).trans (groupAverage.congr fun g hg => ?_))
    simp only [mul_assoc, hE.comm g hg]
    rw [← mul_assoc E, hE.idem]
  have trace : LinearMap.trace ℚ _ φ = (frameOperator G E 1).trace := by
    rw [frameOperator_apply, groupAverage.trace, groupAverage.map]
    simp [trace_sandwich]
  have frame := congrArg Matrix.trace (hE.tight_frame charAbove_rat (one_mem _))
  simp only [trace_smul, ← trace, rank, mul_one, smul_eq_mul] at frame
  rw [sq, ← frame, mul_comm]
  gcongr
  exact Submodule.finrank_mono le

end WorstCaseEquivalence
