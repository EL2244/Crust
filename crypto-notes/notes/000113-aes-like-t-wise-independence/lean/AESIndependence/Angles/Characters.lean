import AESIndependence.Angles.Representation
import Shared.Probability.Fourier.Cube
import Shared.LinearAlgebra.Subspaces

/-!
# Characters of a group of commuting involutions

All the abelian groups in the proof add functions of some bits to other bits, so they are vector spaces over the field
with two elements. Their characters are real. A vector is the orthogonal sum of its components, one for each character,
and the average over a subgroup keeps the components whose character is trivial on that subgroup.
-/

noncomputable section
namespace AESIndependence
open scoped RealInnerProductSpace

/-- A family `N a` of commuting involutions in `G`, indexed by a vector space `A` over the field with two elements. -/
structure Involutions (A G : Type) [AddCommGroup A] [Group G] where
  /-- The member of the family, written `N a`. -/
  toFun : A → G
  map_add : ∀ a b, toFun (a + b) = toFun a * toFun b
  add_self : ∀ a : A, a + a = 0

variable {A G E : Type} [AddCommGroup A] [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

instance : CoeFun (Involutions A G) fun _ => A → G := ⟨Involutions.toFun⟩

namespace Involutions

variable (N : Involutions A G)

@[simp] protected theorem map_zero : N 0 = 1 := mul_left_cancel (a := N 0) (by rw [← N.map_add, add_zero, mul_one])

@[simp] theorem inv_eq (a : A) : (N a)⁻¹ = N a :=
  inv_eq_of_mul_eq_one_left (by rw [← N.map_add, N.add_self, N.map_zero])

/-- The subgroup that the `N a` with `a ∈ B` generate. -/
def span (B : Set A) : Subgroup G := Subgroup.closure (N '' B)

theorem mem_span {B : Set A} {a : A} (h : a ∈ B) : N a ∈ N.span B := Subgroup.subset_closure ⟨a, h, rfl⟩

theorem span_le {B : Set A} {X : Subgroup G} : N.span B ≤ X ↔ ∀ a ∈ B, N a ∈ X :=
  ⟨fun h _ ha => h (N.mem_span ha), fun h => (Subgroup.closure_le _).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)⟩

end Involutions

/-- A character `χ` takes `a` to the sign `bitSign (χ a)`. -/
abbrev Character (A : Type) [AddCommGroup A] : Type := A →+ ZMod 2

/-- Characters separate a subgroup from any element outside it. -/
theorem exists_character (h : ∀ a : A, a + a = 0) {B : AddSubgroup A} {a : A} (ha : a ∉ B) :
    ∃ χ : Character A, χ a = 1 ∧ ∀ b ∈ B, χ b = 0 := by
  let _ := AddCommGroup.zmodModule (n := 2) fun a => (two_nsmul a).trans (h a)
  obtain ⟨χ, hχ⟩ := (B.toZModSubmodule 2).exists_dual_eq_one_of_notMem (v := a) ha
  exact ⟨χ.toAddMonoidHom, hχ⟩

variable [Fintype A]

instance : Fintype (Character A) := @Fintype.ofFinite _ (Finite.of_injective _ DFunLike.coe_injective)

open Classical in
/-- A character that is not trivial has mean zero. -/
theorem sum_character (χ : Character A) : ∑ a, bitSign (χ a) = if χ = 0 then (Fintype.card A : ℝ) else 0 := by
  let ψ : AddChar A ℝ := ⟨fun a => bitSign (χ a), by simp, by simp [bitSign_add]⟩
  refine ψ.sum_eq_ite.trans (if_congr ?_ rfl rfl)
  simp only [DFunLike.ext_iff]
  exact forall_congr' fun a => bitSign_injective.eq_iff' bitSign_zero

open Classical in
/-- The dual relation: at an element other than zero, the characters have mean zero. -/
theorem sum_characters (h : ∀ a : A, a + a = 0) (a : A) :
    ∑ χ : Character A, bitSign (χ a) = if a = 0 then (Fintype.card A : ℝ) else 0 := by
  have zero (a : A) (ha : a ≠ 0) : ∑ χ : Character A, bitSign (χ a) = 0 := by
    obtain ⟨χ, hχ, -⟩ := exists_character h (B := ⊥) (a := a) (by simpa using ha)
    exact (sum_character (A := Character A) ⟨⟨fun χ => χ a, rfl⟩, fun _ _ => rfl⟩).trans
      (ite_eq_right fun eq => one_ne_zero (hχ.symm.trans (DFunLike.congr_fun eq χ)))
  split_ifs with ha
  · rw [ha, ← Fintype.sum_eq_single (0 : A) zero, Finset.sum_comm]
    simp [sum_character]
  · exact zero a ha

namespace OrthRep

variable (ρ : OrthRep G E) (N : Involutions A G) {χ ψ : Character A} {f : E}

/-- The isotypic component: the part of a vector on which `N` acts by the character `χ`. -/
def component (χ : Character A) : E →ₗ[ℝ] E := (Fintype.card A : ℝ)⁻¹ • ∑ a, bitSign (χ a) • ρ (N a)

theorem component_apply (χ : Character A) (f : E) :
    ρ.component N χ f = (Fintype.card A : ℝ)⁻¹ • ∑ a, bitSign (χ a) • ρ (N a) f := by
  simp only [component, LinearMap.smul_apply, LinearMap.sum_apply]

theorem map_component (χ : Character A) (b : A) (f : E) :
    ρ (N b) (ρ.component N χ f) = bitSign (χ b) • ρ.component N χ f := by
  rw [component_apply, map_smul, smul_comm (bitSign (χ b)), map_sum, Finset.smul_sum (r := bitSign (χ b))]
  refine congrArg _ (Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => ?_)
  simp only [Equiv.coe_addLeft, map_smul, smul_smul, map_add, bitSign_add, ← mul_assoc, bitSign_mul_self, one_mul,
    N.map_add, mul_apply]

open Classical in
theorem component_of_eigenvector (h : ∀ a, ρ (N a) f = bitSign (ψ a) • f) (χ : Character A) :
    ρ.component N χ f = if χ = ψ then f else 0 := by
  have sum := sum_character (χ - ψ)
  simp only [AddMonoidHom.sub_apply, bitSign_sub, sub_eq_zero] at sum
  simp only [component_apply, h, smul_smul, ← Finset.sum_smul, sum]
  split_ifs <;> simp

open Classical in
theorem component_component (χ ψ : Character A) (f : E) :
    ρ.component N χ (ρ.component N ψ f) = if χ = ψ then ρ.component N ψ f else 0 :=
  ρ.component_of_eigenvector N (fun a => ρ.map_component N ψ a f) χ

theorem isProjection_component (χ : Character A) : (ρ.component N χ).IsSymmetricProjection :=
  ⟨LinearMap.ext fun f => (ρ.component_component N χ χ f).trans (ite_eq_left rfl), fun f g => by
    simp only [component_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum, inner_map_left,
      N.inv_eq]⟩

theorem component_map (χ : Character A) (b : A) (f : E) :
    ρ.component N χ (ρ (N b) f) = bitSign (χ b) • ρ.component N χ f := ext_inner_right ℝ fun g => by
  have P := ρ.isProjection_component N χ
  rw [P.isSymmetric, inner_map_left, N.inv_eq, map_component, real_inner_smul_right, real_inner_smul_left,
    P.isSymmetric]

/-- A vector that `N a` fixes has no component on which `N a` changes the sign. -/
theorem component_eq_zero {a : A} (fixed : ρ (N a) f = f) (h : χ a ≠ 0) : ρ.component N χ f = 0 := by
  have flip := ρ.component_map N χ a f
  rw [fixed, (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ h, bitSign_one] at flip
  refine ext_inner_right ℝ fun g => ?_
  have := congrArg (⟪·, g⟫) flip
  simp only [real_inner_smul_left, inner_zero_left] at this ⊢
  linarith

theorem sum_component (f : E) : ∑ χ, ρ.component N χ f = f := by
  classical
  simp only [component_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_characters N.add_self]
  simp [smul_smul]

theorem sum_inner_component (f g : E) : ∑ χ, ⟪ρ.component N χ f, ρ.component N χ g⟫ = ⟪f, g⟫ := by
  simp only [(ρ.isProjection_component N _).isSymmetric _ _, (ρ.isProjection_component N _).idem, ← inner_sum,
    sum_component]

theorem sum_sq_norm_component (f : E) : ∑ χ, ‖ρ.component N χ f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using ρ.sum_inner_component N f f

variable [Finite G]

open Classical in
/-- The average over a subgroup keeps the components whose character is trivial on it. -/
theorem avg_span_component (B : Set A) (χ : Character A) (f : E) :
    ρ.avg (N.span B) (ρ.component N χ f) = if ∀ a ∈ B, χ a = 0 then ρ.component N χ f else 0 := by
  split_ifs with h
  · refine (fixed_iff_le.2 (N.span_le.2 fun a ha => ?_)).avg_eq
    exact (ρ.map_component N χ a f).trans (by rw [h a ha, bitSign_zero, one_smul])
  · push Not at h
    obtain ⟨a, ha, ne⟩ := h
    refine ρ.avg_eq_zero_iff.2 fun v hv => ?_
    rw [(ρ.isProjection_component N χ).isSymmetric, ρ.component_eq_zero N (hv _ (N.mem_span ha)) ne, inner_zero_right]

theorem avg_span (B : Set A) [DecidablePred fun χ : Character A => ∀ a ∈ B, χ a = 0] (f : E) :
    ρ.avg (N.span B) f = ∑ χ : Character A, if ∀ a ∈ B, χ a = 0 then ρ.component N χ f else 0 := by
  conv_lhs => rw [← ρ.sum_component N f, map_sum]
  exact Finset.sum_congr rfl fun χ _ => by rw [avg_span_component]; congr

theorem sq_norm_avg_span (B : Set A) [DecidablePred fun χ : Character A => ∀ a ∈ B, χ a = 0] (f : E) :
    ‖ρ.avg (N.span B) f‖ ^ 2 = ∑ χ : Character A, if ∀ a ∈ B, χ a = 0 then ‖ρ.component N χ f‖ ^ 2 else 0 := by
  rw [← (ρ.isProjection _).inner_self, avg_span, inner_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  split_ifs
  exacts [(ρ.isProjection_component N χ).inner_self f, inner_zero_right f]

end OrthRep
end AESIndependence
