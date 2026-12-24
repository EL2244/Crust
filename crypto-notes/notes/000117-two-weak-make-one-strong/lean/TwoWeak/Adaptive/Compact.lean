import TwoWeak.Adaptive.ManyFactors
import TwoWeak.Adaptive.Oracles
import TwoWeak.Background.Cubature
import TwoWeak.Background.Haar
import TwoWeak.Statements.Adaptive

/-!
# Compact groups and unitaries

An acceptance probability is a polynomial of bounded degree, and on such polynomials every probability measure agrees with a law
of finite support. For the Haar measure, that law is a design. So the theorems for finite support imply the general ones.
-/

noncomputable section
namespace TwoWeak
open Matrix MeasureTheory Shared.Quantum
variable {G X Y α : Type} [Group G] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {σ : UnitaryRep G X} {d Q : ℕ}

/-- The paper's representation `σ = 1 ⊕ ρ ⊕ ρ̄`. -/
def completed (ρ : UnitaryRep G X) : UnitaryRep G (Unit ⊕ X ⊕ X) where
  toFun g := withConjugate (ρ g)
  map_one' := by simp [withConjugate, either]
  map_mul' g h := by
    have conjugate : (ρ g * ρ h).map star = (ρ g).map star * (ρ h).map star := Matrix.ext fun i j => by simp [Matrix.mul_apply]
    simp only [withConjugate, either, map_mul, conjugate, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add]
  map_inv' g := by
    simp only [withConjugate, either, ρ.apply_inv, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]
    rfl

theorem isSelfContained_completed (ρ : UnitaryRep G X) : IsSelfContained (completed ρ) := by
  refine ⟨entry_mem_coefficients (completed ρ) (.inl ()) (.inl ()), fun i j => ?_⟩
  refine mem_coefficients_congr (entry_mem_coefficients (completed ρ) (i.map id Sum.swap) (j.map id Sum.swap)) fun g => ?_
  change withConjugate (ρ g) _ _ = star (withConjugate (ρ g) i j)
  rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> simp [withConjugate, either]

/-! ## From measures to laws -/

theorem HasDegree.ex (μ : Law α) {f : α → G → ℝ} (h : ∀ a, HasDegree σ d fun g => f a g) : HasDegree σ d fun g => μ.ex (f · g) :=
  (HasDegree.sum μ.support fun a => (h a).const_mul (μ.mass a)).congr fun g => by simp [μ.ex_eq_sum_support]

section Measures
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {g : Ω → G} {g' : Ω' → G}

/-- A polynomial is bounded, so it is integrable as soon as the entries are measurable. -/
protected theorem HasDegree.integrable [IsFiniteMeasure P] {f : G → ℂ} (h : HasDegree σ d f)
    (measurable : ∀ i j, Measurable fun ω => σ (g ω) i j) : Integrable (fun ω => f (g ω)) P := by
  have bounded (i j : X) : ∀ᵐ ω ∂P, ‖σ (g ω) i j‖ ≤ 1 := .of_forall fun ω => entry_norm_bound_of_unitary (σ.mem_unitaryGroup _) i j
  induction h with
  | const => exact integrable_const _
  | add _ _ ih ih' => exact ih.add ih'
  | entry_mul i j _ ih => exact ih.bdd_mul (measurable i j).aestronglyMeasurable (bounded i j)
  | star_entry_mul i j _ ih => exact ih.bdd_mul (measurable i j).aestronglyMeasurable.star (by simpa using bounded i j)

/-- The polynomials of degree at most `d` have the same mean at the random element `g` as under the law `μ`. We ask only that the
matrix of `g` be measurable, since in a compact group without a countable base a product of random elements need not be. -/
structure AgreesWith (σ : UnitaryRep G X) (d : ℕ) (P : Measure Ω) (g : Ω → G) (μ : Law G) : Prop where
  measurable : ∀ i j, Measurable fun ω => σ (g ω) i j
  integral_eq : ∀ f : G → ℝ, HasDegree σ d (fun g => f g) → ∫ ω, f (g ω) ∂P = μ.ex f

namespace AgreesWith
variable {μ μ' : Law G}

protected theorem inv (h : AgreesWith σ d P g μ) : AgreesWith σ d P (fun ω => (g ω)⁻¹) (μ.map (·⁻¹)) where
  measurable i j := by simpa only [σ.apply_inv, conjTranspose_apply] using! continuous_star.measurable.comp (h.measurable j i)
  integral_eq _ degree := h.integral_eq _ degree.comp_inv

/-- Independent elements can be replaced one at a time, by Fubini's theorem. -/
protected theorem mul [IsFiniteMeasure P] [IsFiniteMeasure P'] (h : AgreesWith σ d P g μ) (h' : AgreesWith σ d P' g' μ') :
    AgreesWith σ d (P.prod P') (fun ω => g ω.1 * g' ω.2) ((μ.prod μ').map fun a => a.1 * a.2) := by
  have measurable (i j : X) : Measurable fun ω : Ω × Ω' => σ (g ω.1 * g' ω.2) i j := by
    simp only [map_mul, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => ((h.measurable i k).comp measurable_fst).mul ((h'.measurable k j).comp measurable_snd)
  refine ⟨measurable, fun f degree => ?_⟩
  calc _ = ∫ ω, ∫ ω', f (g ω * g' ω') ∂P' ∂P := integral_prod _ (degree.integrable measurable).re
    _ = ∫ ω, μ'.ex fun b => f (g ω * b) ∂P := by simp only [h'.integral_eq _ (degree.comp_mul_left _)]
    _ = _ := h.integral_eq _ (.ex μ' degree.comp_mul_right)

protected theorem cascade [IsFiniteMeasure P] [IsFiniteMeasure P'] (h : AgreesWith σ d P g μ) (h' : AgreesWith σ d P' g' μ') :
    AgreesWith σ d (P.prod P') (fun ω => (g ω.1)⁻¹ * g' ω.2) (cascade μ μ') :=
  h.inv.mul h'

protected theorem power [IsProbabilityMeasure P] (h : AgreesWith σ d P g μ) (m : ℕ) :
    AgreesWith σ d (.pi fun _ : Fin m => P) (fun ω => (List.ofFn fun j => g (ω j)).prod) (power μ m) := by
  induction m with
  | zero => exact ⟨by simp, by simp⟩
  | succ m ih =>
    have split := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => P) 0
    simp only [List.ofFn_succ, List.prod_cons]
    exact ⟨fun i j => ((h.mul ih).measurable i j).comp split.measurable, fun f degree =>
      (split.integral_comp' _).trans (((h.mul ih).integral_eq f degree).trans (ex_power_succ μ f m).symm)⟩

theorem looksLike_iff (h : AgreesWith σ (2 * Q) P g μ) (h' : AgreesWith σ (2 * Q) P' g' μ') {O : G → Op Y} {e q : ℕ}
    (hO : ∀ i j, HasDegree σ e fun g => O g i j) (total : e * q = Q) {ε : ℝ} :
    LooksLike O q ε (fun f => ∫ ω, f (g ω) ∂P) (fun f => ∫ ω, f (g' ω) ∂P') ↔ LooksLike O q ε μ.ex μ'.ex :=
  forall₂_congr fun D few => by
    have degree := hasDegree_acceptance hO D ((Nat.mul_le_mul_left e few).trans_eq total)
    simp only [h.integral_eq _ degree, h'.integral_eq _ degree]

end AgreesWith

theorem Compact.secure_iff_looksLike [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {O : G → Op Y} {ε : ℝ} :
    Compact.Secure O Q ε P g ↔ LooksLike O Q ε (fun f => ∫ ω, f (g ω) ∂P) fun f => ∫ h, f h ∂haar G := .rfl

end Measures

section Compact
variable [TopologicalSpace G] (continuous : ∀ i j, Continuous fun g => σ g i j)
include continuous

protected theorem HasDegree.continuous {f : G → ℂ} (h : HasDegree σ d f) : Continuous f := by
  induction h with
  | const => exact continuous_const
  | add _ _ ih ih' => exact ih.add ih'
  | entry_mul i j _ ih => exact (continuous i j).mul ih
  | star_entry_mul i j _ ih => exact (continuous i j).star.mul ih

theorem continuous_completed : ∀ i j, Continuous fun g => completed σ g i j
  | .inr (.inl i), .inr (.inl j) => continuous i j
  | .inr (.inr i), .inr (.inr j) => (continuous i j).star
  | .inl _, .inl _ => continuous_const (y := (1 : ℂ))
  | .inl _, .inr _ | .inr _, .inl _ | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => continuous_const (y := (0 : ℂ))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem exists_agreesWith (μ : Measure G) [IsProbabilityMeasure μ] (d : ℕ) : ∃ ρ, AgreesWith (completed σ) d μ id ρ := by
  let τ := tensorPower (completed σ) d
  have entries (i j) : Continuous fun g => τ g i j :=
    (hasDegree_parallel (completed σ) d i j).continuous (continuous_completed continuous)
  obtain ⟨ρ, same⟩ := exists_law_ex_eq_integral μ
    (F := Sum.elim (fun (p : _ × _) g => (τ g p.1 p.2).re) fun (p : _ × _) g => (τ g p.1 p.2).im)
    (Sum.rec (fun p => Complex.continuous_re.comp (entries p.1 p.2)) fun p => Complex.continuous_im.comp (entries p.1 p.2))
  refine ⟨ρ, fun i j => (continuous_completed continuous i j).measurable, fun f degree => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (degree.mem_coefficients (isSelfContained_completed σ))
  have parts (g : G) : f g = ∑ p, (c p).re * (τ g p.1 p.2).re + ∑ p, -(c p).im * (τ g p.1 p.2).im := by
    rw [← Complex.ofReal_re (f g), ← congrFun hc g, Finset.sum_apply, Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => (Complex.mul_re _ _).trans (by ring)
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← parts, id] using
    (same (Sum.elim (fun p => (c p).re) fun p => -(c p).im)).symm

/-- Every compact group has a design of finite support. -/
theorem exists_design [IsTopologicalGroup G] (d : ℕ) :
    ∃ ν, IsDesign (completed σ) d ν ∧ AgreesWith (completed σ) d (haar G) id ν := by
  obtain ⟨ν, agrees⟩ := exists_agreesWith continuous (haar G) d
  refine ⟨ν, fun f degree a b => ?_, agrees⟩
  rw [← agrees.integral_eq f degree, ← agrees.integral_eq _ ((degree.comp_mul_right b).comp_mul_left a)]
  exact integral_haar_translate f a b

end Compact

/-! ## The theorems -/

/-- **Theorem 4.2.** -/
theorem two_weak_in_compact_groups : TwoWeakInCompactGroups := by
  intro G X _ _ _ _ _ _ _ _ ρ μ₁ μ₂ Q ε₁ ε₂ continuous _ _ secure₁ secure₂
  obtain ⟨ν, design, ideal⟩ := exists_design continuous.matrix_elem (2 * Q)
  obtain ⟨ν₁, real₁⟩ := exists_agreesWith continuous.matrix_elem μ₁ (2 * Q)
  obtain ⟨ν₂, real₂⟩ := exists_agreesWith continuous.matrix_elem μ₂ (2 * Q)
  exact ((real₁.cascade real₂).looksLike_iff ideal (hasDegree_withInverse _) (Nat.one_mul Q)).2 <|
    cascade_looksLike design (isSelfContained_completed ρ)
      ((real₁.looksLike_iff ideal (hasDegree_parallel _ Q) (Nat.mul_one Q)).1 secure₁)
      ((real₂.looksLike_iff ideal (hasDegree_parallel _ Q) (Nat.mul_one Q)).1 secure₂)

/-- **Corollary 4.6.** -/
theorem many_weak_factors : ManyWeakFactors := by
  intro G X _ _ _ _ _ _ _ _ ρ μ Q m ε continuous _ secure
  obtain ⟨ν, design, ideal⟩ := exists_design continuous.matrix_elem (2 * Q)
  obtain ⟨ν', real⟩ := exists_agreesWith continuous.matrix_elem μ (2 * Q)
  exact (((real.power m).cascade (real.power m)).looksLike_iff ideal (hasDegree_withInverse _) (Nat.one_mul Q)).2 <|
    cascade_power_looksLike design ((real.looksLike_iff ideal (hasDegree_parallel _ Q) (Nat.mul_one Q)).1 secure)
      (isSelfContained_completed ρ) m

/-- The unitary group, as a representation of itself. -/
def defining (X : Type) [Fintype X] [DecidableEq X] : UnitaryRep (unitaryGroup X ℂ) X := ⟨(·.1), rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Each of the five choices of Theorem 1.1(c) is a summand of `σ ⊕ σ⁻¹`. -/
theorem implements_five_choices (ρ : UnitaryRep G X) : QueryImplements (fun g => withInverse (withConjugate (ρ g)))
    (fun g => controlled ![1, ρ g, (ρ g)ᴴ, (ρ g).map star, (ρ g)ᵀ]) 1 := by
  let O (g : G) := withInverse (withConjugate (ρ g))
  have forward : QueryImplements O (fun g => withConjugate (ρ g)) 1 := implements_left (.oracle O)
  have backward : QueryImplements O (fun g => withConjugate (ρ g)ᴴ) 1 :=
    (implements_right (.oracle O)).congr fun g => ρ.apply_inv g ▸ ((completed ρ).map_inv' g).symm
  refine .controlled fun choice => ?_
  match choice with
  | 0 => exact implements_left forward |>.kronecker_one X |>.submatrix (Equiv.punitProd X).symm (Equiv.punitProd X).symm
      |>.congr fun _ => Matrix.ext fun _ _ => one_mul _
  | 1 => exact implements_left (implements_right forward)
  | 2 => exact implements_left (implements_right backward)
  | 3 => exact implements_right (implements_right forward)
  | 4 => exact (implements_right (implements_right backward)).congr fun _ => Matrix.ext fun _ _ => star_star _

/-- **Theorem 1.1(c).** -/
theorem two_weak_unitaries : TwoWeakUnitaries := by
  intro V _ _ μ₁ μ₂ Q ε prob₁ prob₂ secure₁ secure₂
  have secure := two_weak_in_compact_groups _ V (defining V) μ₁ μ₂ Q ε ε continuous_subtype_val prob₁ prob₂ secure₁ secure₂
  rw [Compact.secure_iff_looksLike] at secure ⊢
  exact (secure.nine_mul_sqrt (by simp)).of_implements (implements_five_choices (defining V)) (Nat.one_mul Q).le

end TwoWeak
