import TwoWeak.Definitions.Statistical
import Shared.Algebra.Representations.Basic
import Shared.Probability.Basic
import Shared.Probability.Fourier.ComplexMean
import Shared.Quantum.Queries.Basic

/-!
# Polynomials on a group

The paper's space 𝒱ⱼ is the span of the matrix coefficients of the `j`-th tensor power of a representation `σ`. If `σ`
contains the trivial representation and its own conjugate, this span holds every polynomial of degree at most `j` in the
entries of `σ g` and their conjugates.
-/

noncomputable section
namespace TwoWeak
open Matrix Shared.Quantum
open scoped Kronecker
variable {G X Y H α : Type} [Group G] [Fintype X] [DecidableEq X]

/-- `f g` is a polynomial of degree at most `d` in the entries of `σ g` and their conjugates. -/
inductive HasDegree (σ : UnitaryRep G X) : ℕ → (G → ℂ) → Prop
  | const (d : ℕ) (c : ℂ) : HasDegree σ d fun _ => c
  | add {d f f'} : HasDegree σ d f → HasDegree σ d f' → HasDegree σ d fun g => f g + f' g
  | entry_mul {d f} (i j : X) : HasDegree σ d f → HasDegree σ (d + 1) fun g => σ g i j * f g
  | star_entry_mul {d f} (i j : X) : HasDegree σ d f → HasDegree σ (d + 1) fun g => star (σ g i j) * f g

variable {σ : UnitaryRep G X} {d e : ℕ} {f f' : G → ℂ}

namespace HasDegree

protected theorem congr (h : HasDegree σ d f) (same : ∀ g, f g = f' g) : HasDegree σ d f' := funext same ▸ h

theorem succ (h : HasDegree σ d f) : HasDegree σ (d + 1) f := by
  induction h with
  | const d c => exact const _ c
  | add _ _ ih ih' => exact ih.add ih'
  | entry_mul i j _ ih => exact ih.entry_mul i j
  | star_entry_mul i j _ ih => exact ih.star_entry_mul i j

theorem mono (h : HasDegree σ d f) (le : d ≤ e) : HasDegree σ e f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem entry (σ : UnitaryRep G X) (i j : X) : HasDegree σ 1 fun g => σ g i j :=
  ((const 0 1).entry_mul i j).congr fun _ => mul_one _

theorem const_mul (h : HasDegree σ d f) (c : ℂ) : HasDegree σ d fun g => c * f g := by
  induction h with
  | const d _ => exact const d _
  | add _ _ ih ih' => exact (ih.add ih').congr fun g => (mul_add ..).symm
  | entry_mul i j _ ih => exact (ih.entry_mul i j).congr fun g => mul_left_comm ..
  | star_entry_mul i j _ ih => exact (ih.star_entry_mul i j).congr fun g => mul_left_comm ..

theorem mul_const (h : HasDegree σ d f) (c : ℂ) : HasDegree σ d fun g => f g * c := (h.const_mul c).congr fun _ => mul_comm ..

protected theorem sum (s : Finset α) {f : α → G → ℂ} (h : ∀ a, HasDegree σ d (f a)) : HasDegree σ d fun g => ∑ a ∈ s, f a g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact const d 0
  | insert a s new ih => exact ((h a).add ih).congr fun g => (Finset.sum_insert (f := (f · g)) new).symm

protected theorem mul (h : HasDegree σ d f) (h' : HasDegree σ e f') : HasDegree σ (e + d) fun g => f g * f' g := by
  induction h with
  | const d c => exact (h'.const_mul c).mono (Nat.le_add_right e d)
  | add _ _ ih ih' => exact (ih.add ih').congr fun g => (add_mul ..).symm
  | entry_mul i j _ ih => exact (ih.entry_mul i j).congr fun g => (mul_assoc ..).symm
  | star_entry_mul i j _ ih => exact (ih.star_entry_mul i j).congr fun g => (mul_assoc ..).symm

theorem conj (h : HasDegree σ d f) : HasDegree σ d fun g => star (f g) := by
  induction h with
  | const d _ => exact const d _
  | add _ _ ih ih' => exact (ih.add ih').congr fun g => (star_add ..).symm
  | entry_mul i j _ ih => exact (ih.star_entry_mul i j).congr fun g => by simp
  | star_entry_mul i j _ ih => exact (ih.entry_mul i j).congr fun g => by simp

protected theorem re (h : HasDegree σ d f) : HasDegree σ d fun g => (f g).re :=
  ((h.add h.conj).const_mul (1 / 2 : ℝ)).congr fun g => Complex.ext (by simp; ring) (by simp)

protected theorem im (h : HasDegree σ d f) : HasDegree σ d fun g => (f g).im :=
  (h.const_mul (-Complex.I)).re.congr fun g => by simp

theorem comp_inv (h : HasDegree σ d f) : HasDegree σ d fun g => f g⁻¹ := by
  induction h with
  | const d _ => exact const d _
  | add _ _ ih ih' => exact ih.add ih'
  | entry_mul i j _ ih => exact (ih.star_entry_mul j i).congr fun g => by simp [σ.apply_inv]
  | star_entry_mul i j _ ih => exact (ih.entry_mul j i).congr fun g => by simp [σ.apply_inv]

theorem comp_mul_left (h : HasDegree σ d f) (a : G) : HasDegree σ d fun g => f (a * g) := by
  induction h with
  | const d _ => exact const d _
  | add _ _ ih ih' => exact ih.add ih'
  | entry_mul i j _ ih =>
    exact (HasDegree.sum .univ fun k => (ih.entry_mul k j).const_mul (σ a i k)).congr fun g => by
      simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  | star_entry_mul i j _ ih =>
    exact (HasDegree.sum .univ fun k => (ih.star_entry_mul k j).const_mul (star (σ a i k))).congr fun g => by
      simp only [map_mul, Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul, mul_assoc]

theorem comp_mul_right (h : HasDegree σ d f) (b : G) : HasDegree σ d fun g => f (g * b) :=
  (h.comp_inv.comp_mul_left b⁻¹).comp_inv.congr fun g => by simp

end HasDegree

/-! ## States of bounded degree -/

/-- Every amplitude of `φ g` has degree at most `d`. -/
def StateHasDegree (σ : UnitaryRep G X) (d : ℕ) (φ : G → Ket H) : Prop := ∀ i, HasDegree σ d fun g => φ g i

namespace StateHasDegree
variable {φ ψ : G → Ket H}

theorem mono (h : StateHasDegree σ d φ) (le : d ≤ e) : StateHasDegree σ e φ := fun i => (h i).mono le

theorem gate [Fintype H] (h : StateHasDegree σ d φ) (U : Op H) : StateHasDegree σ d fun g => U *ᵥ φ g :=
  fun i => HasDegree.sum .univ fun j => (h j).const_mul (U i j)

/-- A query raises the degree by that of the oracle. -/
theorem query [Fintype Y] [Fintype H] [DecidableEq H] {φ : G → Ket (Y × H)} (h : StateHasDegree σ d φ) {O : G → Op Y}
    (hO : ∀ i j, HasDegree σ e fun g => O g i j) : StateHasDegree σ (d + e) fun g => O g ⊗ₖ (1 : Op H) *ᵥ φ g :=
  fun i => HasDegree.sum .univ fun j => ((hO i.1 j.1).mul_const ((1 : Op H) i.2 j.2)).mul (h j)

protected theorem braket [Fintype H] (h : StateHasDegree σ d φ) (h' : StateHasDegree σ d ψ) :
    HasDegree σ (2 * d) fun g => braket (φ g) (ψ g) :=
  HasDegree.sum .univ fun i => ((h i).conj.mul (h' i)).mono (by omega)

protected theorem outcomeProb [Fintype H] [DecidableEq H] (h : StateHasDegree σ d φ) (E : H → Prop) :
    HasDegree σ (2 * d) fun g => outcomeProb (φ g) E :=
  ((h.gate (proj E)).braket (h.gate (proj E))).congr fun g => by rw [braket_self, outcomeProb_eq_normSq]

end StateHasDegree

section Algorithms
variable [Fintype Y] [DecidableEq Y] {O : G → Op Y} (hO : ∀ i j, HasDegree σ e fun g => O g i j) (D : QueryAlgorithm Y Bool)
include hO

theorem stateHasDegree_state : ∀ t, StateHasDegree σ (e * t) fun g => D.state (O g) t
  | 0 => fun i => (HasDegree.const 0 (D.start i)).congr fun g => (congrFun (D.state_zero (O g)) i).symm
  | t + 1 => by simpa only [D.state_succ, Nat.mul_succ] using ((stateHasDegree_state t).query hO).gate (D.step t)

theorem hasDegree_acceptance (few : e * D.queries ≤ d) : HasDegree σ (2 * d) fun g => D.acceptance (O g) :=
  ((stateHasDegree_state hO D D.queries).mono few).outcomeProb _

end Algorithms

theorem hasDegree_withInverse (σ : UnitaryRep G X) : ∀ i j, HasDegree σ 1 fun g => withInverse (σ g) i j
  | .inl i, .inl j => .entry σ i j
  | .inr i, .inr j => (HasDegree.entry σ j i).conj
  | .inl _, .inr _ | .inr _, .inl _ => .const 1 0

theorem hasDegree_parallel (σ : UnitaryRep G X) : ∀ (d : ℕ) (y x : Fin d → X), HasDegree σ d fun g => parallel d (σ g) y x
  | 0, _, _ => (HasDegree.const 0 1).congr fun g => by simp [parallel, tensorPi_apply]
  | d + 1, y, x => ((hasDegree_parallel σ d (Fin.tail y) (Fin.tail x)).entry_mul (y 0) (x 0)).congr fun g => by
    simp [parallel, tensorPi_apply, Fin.prod_univ_succ, Fin.tail]

/-! ## Matrix coefficients -/

/-- The span of the entries of `O g`, as functions of `g`. -/
def coefficients (O : G → Op Y) : Submodule ℂ (G → ℂ) := .span ℂ (.range fun (p : Y × Y) g => O g p.1 p.2)

omit [Group G] in
theorem entry_mem_coefficients (O : G → Op Y) (i j : Y) : (fun g => O g i j) ∈ coefficients O := Submodule.subset_span ⟨(i, j), rfl⟩

omit [Group G] in
theorem mem_coefficients_congr {O : G → Op Y} (h : f ∈ coefficients O) (same : ∀ g, f g = f' g) : f' ∈ coefficients O :=
  funext same ▸ h

/-- `σ` contains the trivial representation and its own conjugate, as `1 ⊕ ρ ⊕ ρ̄` does. -/
structure IsSelfContained (σ : UnitaryRep G X) : Prop where
  one : (fun _ => 1) ∈ coefficients σ
  conj : ∀ i j, (fun g => star (σ g i j)) ∈ coefficients σ

/-- The tensor power of a representation. -/
def tensorPower (σ : UnitaryRep G X) (d : ℕ) : UnitaryRep G (Fin d → X) where
  toFun g := parallel d (σ g)
  map_one' := by simp only [parallel, map_one, tensorPi_one]
  map_mul' g h := by simp only [parallel, map_mul, tensorPi_mul]
  map_inv' g := by simp only [parallel, σ.apply_inv, conjTranspose_tensorPi]

theorem mul_mem_coefficients (h : f ∈ coefficients σ) (h' : f' ∈ coefficients (tensorPower σ d)) :
    f * f' ∈ coefficients (tensorPower σ (d + 1)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h'
  rw [Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
  have mem := Submodule.smul_mem _ (c p * c' q)
    (entry_mem_coefficients (tensorPower σ (d + 1)) (Fin.cons p.1 q.1) (Fin.cons p.2 q.2))
  refine mem_coefficients_congr mem fun g => ?_
  change c p * c' q * parallel (d + 1) (σ g) _ _ = c p * σ g p.1 p.2 * (c' q * parallel d (σ g) q.1 q.2)
  simp only [parallel, tensorPi_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem HasDegree.mem_coefficients (h : HasDegree σ d f) (hσ : IsSelfContained σ) : f ∈ coefficients (tensorPower σ d) := by
  have one (d : ℕ) : (1 : G → ℂ) ∈ coefficients (tensorPower σ d) := by
    induction d with
    | zero => exact entry_mem_coefficients (tensorPower σ 0) Fin.elim0 Fin.elim0
    | succ d ih => simpa only [mul_one] using mul_mem_coefficients (f := 1) hσ.one ih
  induction h with
  | const d c => exact mem_coefficients_congr (Submodule.smul_mem _ c (one d)) fun _ => mul_one c
  | add _ _ ih ih' => exact Submodule.add_mem _ ih ih'
  | entry_mul i j _ ih => exact mul_mem_coefficients (entry_mem_coefficients σ i j) ih
  | star_entry_mul i j _ ih => exact mul_mem_coefficients (hσ.conj i j) ih

/-! ## Designs -/

/-- On polynomials of degree at most `d`, the law `ν` is invariant under multiplication. This is all that Part I uses of the
uniform distribution. -/
def IsDesign (σ : UnitaryRep G X) (d : ℕ) (ν : Law G) : Prop :=
  ∀ f : G → ℝ, HasDegree σ d (fun g => f g) → ∀ a b, (ν.ex fun g => f (a * g * b)) = ν.ex f

theorem isDesign_unif [Finite G] : IsDesign σ d (unif G) :=
  fun f _ a b => ex_unif_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight b)) f

namespace IsDesign
variable {ν : Law G} (design : IsDesign σ d ν)
include design

theorem mul_left {f : G → ℝ} (h : HasDegree σ d fun g => f g) (a : G) : (ν.ex fun g => f (a * g)) = ν.ex f := by
  simpa only [mul_one] using design f h a 1

theorem mul_right {f : G → ℝ} (h : HasDegree σ d fun g => f g) (b : G) : (ν.ex fun g => f (g * b)) = ν.ex f := by
  simpa only [one_mul] using design f h 1 b

theorem cex_mul_left (h : HasDegree σ d f) (a : G) : (ν.cex fun g => f (a * g)) = ν.cex f :=
  Complex.ext (design.mul_left h.re a) (design.mul_left h.im a)

end IsDesign

end TwoWeak
