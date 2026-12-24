import Tanner.Line.Dickson
import Tanner.SquareZero

/-!
# The two graphs of the introduction

The projective line and `SL₂ (K)` itself are both sets on which two families of matrices of square zero act. By
Dickson's theorem, both graphs are connected.
-/

noncomputable section

namespace Tanner
open Fintype Hypergraph MulOpposite ProjectiveLine LinearCode
open scoped MatrixGroups OnePoint

variable {F K : Type} [Field F] [Field K] [Algebra F K] {z : K} {h : ℕ}

namespace SL₂

variable (F) in
theorem isSquareZero_steps [Finite K] (z : K) : IsSquareZero (steps F z) := by
  refine .of_algebra Matrix.SpecialLinearGroup.coeMonoidHom ![!![0, z⁻¹; 0, 0], !![0, 0; 1, 0]] Subtype.val_injective
    (fun i => ?_) fun i t => ?_ <;> ext a b <;> fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [steps, Matrix.mul_apply, Algebra.smul_def (A := K), div_eq_mul_inv]

@[simp] theorem twisted_zero (t : F) :
    twisted (fun _ => h) (steps F z) 0 t = upper (algebraMap F K (t ^ h) / z) := by
  simp only [twisted, twist, Finset.prod_filter, Fin.prod_univ_two]
  simp [steps]

@[simp] theorem twisted_one (t : F) : twisted (fun _ => h) (steps F z) 1 t = lower (algebraMap F K t) := by
  simp only [twisted, twist, Finset.prod_filter, Fin.prod_univ_two]
  simp [steps]

/-- The graph on `SL₂ (K)` has no parallel edges, as only `1` is both upper and lower unitriangular. -/
theorem graph_vertices_injective (hH : (graph F z h).IsAdditive) :
    Function.Injective fun g i => (graph F z h).vertex i g := fun g g' same => by
  obtain ⟨-, t, up⟩ := hH.vertex_eq_iff.1 (congrFun same 0)
  obtain ⟨-, t', rfl⟩ := hH.vertex_eq_iff.1 (congrFun same 1)
  obtain rfl : t' = 0 := by simpa using congrArg (·.val 1 0) (mul_left_cancel up).symm
  exact (hH.zero 1 g).symm

variable [Fintype F]

/-- For `q = h²`, the twist is an involution of `F`. -/
theorem twist_involutive (hq : card F = h ^ 2) : Function.Involutive fun t : F => t ^ h := fun t =>
  show (t ^ h) ^ h = t by rw [← pow_mul, ← sq, ← hq, FiniteField.pow_card]

theorem graph_isRegular (hq : card F = h ^ 2) (hz : z ≠ 0) : (graph F z h).IsRegular := by
  refine Fin.forall_fin_two.2 ⟨fun g t t' same => ?_, fun g t t' same => ?_⟩
  · refine (twist_involutive hq).injective ((algebraMap F K).injective ((div_left_inj' hz).1 ?_))
    simpa using congrArg (·.val 0 1) (mul_left_cancel same)
  · exact (algebraMap F K).injective (by simpa using congrArg (·.val 1 0) (mul_left_cancel same))

/-- Every transitive action of `SL₂ (K)` gives a connected graph. -/
theorem connected [Fintype K] (hq : card F = h ^ 2) (hz : z ≠ 0) (generates : Algebra.adjoin F {z} = ⊤) {Ω : Type}
    [MulAction SL(2, K)ᵐᵒᵖ Ω] (transitive : ∀ ω ω' : Ω, ∃ g : SL(2, K), op g • ω = ω') :
    (ofAction (twisted (fun _ => h) (steps F z)) Ω).Connected := by
  set H := ofAction (twisted (fun _ => h) (steps F z)) Ω
  have additive : H.IsAdditive := (isSquareZero_steps F z).isAdditive (by simp [hq, sq]) Ω
  -- The elements that keep every edge in its component form a subgroup, which contains the steps.
  let G : Subgroup SL(2, K) :=
    { carrier := {g | ∀ ω ω', H.Reachable ω (op g • ω') ↔ H.Reachable ω ω'}
      one_mem' := fun ω ω' => by rw [op_one, one_smul]
      mul_mem' := fun hg hg' ω ω' => by rw [op_mul, mul_smul, hg', hg]
      inv_mem' := fun hg ω ω' => by rw [← hg, op_inv, smul_inv_smul] }
  have step (i : Fin 2) (t : F) : twisted (fun _ => h) (steps F z) i t ∈ G := fun ω ω' =>
    ⟨fun r => r.tail ⟨i, -t, additive.line_neg i ω' t⟩, fun r => r.tail ⟨i, t, rfl⟩⟩
  have large : 3 < card F := by
    have : 1 < h := lt_of_pow_lt_pow_left₀ 2 h.zero_le (hq ▸ one_lt_card (α := F))
    exact hq ▸ Nat.pow_le_pow_left this 2
  have all : G = ⊤ := eq_top_of_steps_mem large hz generates <| Fin.forall_fin_two.2
    ⟨fun t => by have := step 0 (t ^ h); rwa [twisted_zero, show (t ^ h) ^ h = t from twist_involutive hq t] at this,
      fun t => by have := step 1 t; rwa [twisted_one] at this⟩
  intro ω ω'
  obtain ⟨g, rfl⟩ := transitive ω ω'
  exact ((all ▸ Subgroup.mem_top g : g ∈ G) ω ω).2 .refl

end SL₂

variable [DecidableEq K]

/-- The action on the projective line is transitive. -/
theorem ProjectiveLine.exists_smul_eq (x y : OnePoint K) : ∃ g : SL(2, K), op g • x = y := by
  have from_infinity (x : OnePoint K) : ∃ g : SL(2, K), op g • ∞ = x := by
    cases x with
    | infty => exact ⟨1, one_smul _ _⟩
    | coe y => exact ⟨SL₂.upper 1 * SL₂.lower (y - 1), by rw [op_smul_infty]; simp [divide]⟩
  obtain ⟨g, rfl⟩ := from_infinity x
  obtain ⟨g', rfl⟩ := from_infinity y
  exact ⟨g⁻¹ * g', by rw [op_mul, mul_smul, op_inv, inv_smul_smul]⟩

/-- The code of Theorem 1.1 is the twisted code on the projective line. The first step sends `z / y` to
`z / (y + t ^ h)` and fixes `0`, and the second sends `y` to `y + t` and fixes `∞`. -/
theorem projectiveLineCode_eq (hz : z ≠ 0) (d : ℕ) : projectiveLineCode F z h (d + 1) =
    (ofAction (twisted (fun _ => h) (SL₂.steps F z)) (OnePoint K)).code fun _ => d := by
  set H := ofAction (twisted (fun _ => h) (SL₂.steps F z)) (OnePoint K)
  have first (y : K) (t : F) : H.line 0 (divide z y) t = divide z (y + algebraMap F K (t ^ h)) := by
    rw [ofAction_line, SL₂.twisted_zero]
    generalize algebraMap F K (t ^ h) = c
    by_cases hy : y = 0
    · simp [hy, hz, divide, op_smul_infty]
    · have : c / z * (z / y) + 1 = (y + c) / y := by field
      simp [hy, divide, op_smul_coe, this, div_div_div_cancel_right₀]
  have first_zero (t : F) : H.line 0 ↑(0 : K) t = ↑(0 : K) := by simp [H, op_smul_coe, divide]
  have second (x : OnePoint K) (t : F) : H.line 1 x t = x.map (· + algebraMap F K t) := by
    cases x <;> simp [H, op_smul_infty, op_smul_coe, divide]
  have points (x : OnePoint K) : x = ↑(0 : K) ∨ ∃ y, x = divide z y := by
    cases x with
    | infty => exact .inr ⟨0, by simp [divide]⟩
    | coe x => exact (eq_or_ne x 0).imp (congrArg _) fun ne => ⟨z / x, by simp [divide, hz, ne]⟩
  have const (c : F) : (fun _ => c) ∈ reedSolomon (id : F → F) (d + 1) :=
    mem_reedSolomon_succ.2 ⟨.C c, by simp, by simp⟩
  ext f
  rw [mem_code, Fin.forall_fin_two, projectiveLineCode, Submodule.mem_inf, mem_tannerCode, mem_tannerCode, and_comm]
  refine and_congr ⟨fun hf x => ?_, fun hf y => by simpa only [first] using hf (divide z y)⟩ ?_
  · obtain rfl | ⟨y, rfl⟩ := points x
    · simpa only [first_zero] using const _
    · simpa only [first] using hf y
  · simp [second, OnePoint.forall, const]

end Tanner
