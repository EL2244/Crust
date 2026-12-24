import MappingClasses.Gluing.Recognize
import MappingClasses.Sanity.Homology
import MappingClasses.Sanity.Nielsen
import MappingClasses.Sanity.Unimodular

/-!
# The mapping class group of the once-punctured torus is SL₂(ℤ)

A class has a lift that fixes the loop `a b a⁻¹ b⁻¹` around the puncture, and is determined by the images of `a` and
`b`. Nielsen's two moves on such pairs are Dehn twists, so these twists generate the group. They satisfy the relations
of SL₂(ℤ), and act on homology by the elementary matrices.
-/

noncomputable section

namespace MappingClasses

open Equiv
open FreeGroup hiding map_mul

namespace Sanity

/-- The square `a b a⁻¹ b⁻¹`. -/
def square : List (Fin 2 × Bool) := [(0, true), (1, true), (0, false), (1, false)]

theorem isBoundaryWord_square : IsBoundaryWord square := ⟨by decide, by decide, by decide, fun P chain => by
  simp [square] at chain
  simp only [Prod.forall, Fin.forall_fin_succ, Bool.forall_bool]
  simp_all⟩

local notation "M" => isBoundaryWord_square.marking

/-- The square with opposite sides identified, and with its one vertex removed. -/
abbrev torus : Surface := ⟨(M).T, false, nofun⟩

/-- It has genus one and one puncture. -/
theorem torus_type : torus.T.genus = 1 ∧ torus.T.vertices = 1 := by
  have : (M).T.size + 6 = 12 := (M).size_eq
  exact ⟨by simp only [Triangulation.genus, (M).vertices_eq]; omega, (M).vertices_eq⟩

variable {u v x y : FreeGroup (Fin 2)} {φ : Perm Cusp}

private theorem isHandle_iff : IsHandle u v ↔ lift ![u, v] (.mk square) = .mk square := by
  simp [show FreeGroup.mk square = of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ from rfl]

open Classical in
/-- The class that takes `a` to `u` and `b` to `v`. -/
private def ofPair (u v : FreeGroup (Fin 2)) : torus.Mod :=
  if h : ∃ φ, (M).Induces φ (lift ![u, v]) then torus.classOf h.choose_spec.isLift else 1

private theorem ofPair_eq (acts : (M).Induces φ (lift ![u, v])) : ofPair u v = torus.classOf acts.isLift := by
  have h : ∃ φ, (M).Induces φ (lift ![u, v]) := ⟨φ, acts⟩
  simp only [ofPair, dite_eq_left h, h.choose_spec.unique acts]

private theorem ofPair_mul (h : IsHandle u v) (h' : IsHandle x y) :
    ofPair u v * ofPair x y = ofPair (lift ![u, v] x) (lift ![u, v] y) := by
  obtain ⟨φ, acts⟩ := (M).exists_induces (isHandle_iff.1 h)
  obtain ⟨ψ, acts'⟩ := (M).exists_induces (isHandle_iff.1 h')
  have comp : (lift ![u, v]).comp (lift ![x, y]) = lift ![lift ![u, v] x, lift ![u, v] y] :=
    ext_hom _ _ (by simp [Fin.forall_fin_two])
  rw [ofPair_eq acts, ofPair_eq acts', ofPair_eq (comp ▸ acts.mul acts')]
  rfl

private theorem ofPair_inner (g : FreeGroup (Fin 2)) (hu : u = g * of 0 * g⁻¹) (hv : v = g * of 1 * g⁻¹) :
    ofPair u v = 1 := by
  have inner : lift ![u, v] = (MulAut.conj g).toMonoidHom := ext_hom _ _ (by simp [Fin.forall_fin_two, hu, hv])
  rw [ofPair_eq ⟨.of_mem ((M).iso g).2, by simp [inner]⟩]
  exact (classOf_eq_iff _ (.one _)).2 (isotopic_of_mem (S := torus) ((M).iso g).2)

private theorem exists_ofPair (g : torus.Mod) : ∃ u v, IsHandle u v ∧ ofPair u v = g := by
  obtain ⟨⟨φ, hφ : IsLift (M).T (M).T φ⟩, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨w, top⟩ := (M).exists_apply_eq_top (φ ⊤)
  obtain ⟨ψ, acts⟩ := (M).exists_action (hφ.deck_mul ((M).iso w).2)
  have eq : ψ = lift ![ψ (of 0), ψ (of 1)] := ext_hom _ _ (by simp [Fin.forall_fin_two])
  refine ⟨ψ (of 0), ψ (of 1), isHandle_iff.2 (eq ▸ acts.apply_top_iff.1 top), (ofPair_eq (eq ▸ acts)).trans ?_⟩
  exact (classOf_eq_iff (S := torus) _ hφ).2 (isotopic_of_mem (by simp))

/-! ## Generators and relations -/

/-- The move `a ↦ a b`. -/
private def L : torus.Mod := ofPair (of 0 * of 1) (of 1)

/-- The move `b ↦ b a`. -/
private def R : torus.Mod := ofPair (of 0) (of 1 * of 0)

/-- A quarter turn of the square. -/
private def σ : torus.Mod := ofPair (of 0 * of 1 * (of 0)⁻¹) (of 0)⁻¹

private theorem generated (g : torus.Mod) : g ∈ Subgroup.closure {L, R} := by
  obtain ⟨u, v, h, rfl⟩ := exists_ofPair g
  refine h.induction (P := fun u v => ofPair u v ∈ Subgroup.closure {L, R}) ?_ (fun u v h => ?_) fun u v h => ?_
  · rw [ofPair_inner 1 (by simp) (by simp)]
    exact one_mem _
  · rw [← Subgroup.mul_mem_cancel_right _ (x := L) (y := ofPair u v) (Subgroup.subset_closure (.inl rfl)), L,
      ofPair_mul h (by decide +kernel)]
    simp
  · rw [← Subgroup.mul_mem_cancel_right _ (x := R) (y := ofPair u v) (Subgroup.subset_closure (.inr rfl)), R,
      ofPair_mul h (by decide +kernel)]
    simp

private theorem inverse : R⁻¹ = ofPair (of 0) (of 1 * (of 0)⁻¹) :=
  inv_eq_of_mul_eq_one_right (by rw [R, ofPair_mul, ofPair_inner 1] <;> decide +kernel)

private theorem first : L * R⁻¹ * L = σ := by
  rw [inverse, L, σ, ofPair_mul, ofPair_mul]
  apply congrArg₂
  all_goals decide +kernel

private theorem second : R⁻¹ * L * R⁻¹ = σ := by
  rw [inverse, L, σ, ofPair_mul, ofPair_mul]
  apply congrArg₂
  all_goals decide +kernel

private theorem order : σ ^ 4 = 1 := by
  rw [σ, pow_succ, pow_succ, pow_two, ofPair_mul, ofPair_mul, ofPair_mul, ofPair_inner (.mk square)] <;> decide +kernel

private theorem exists_matrices : ∃ ρ : torus.Mod →* Matrix (Fin 2) (Fin 2) ℤ,
    ρ L = !![1, 0; 1, 1] ∧ ρ R = !![1, 1; 0, 1] ∧ ∀ g, (ρ g).det = 1 := by
  obtain ⟨ρ : torus.Mod →* _, hρ⟩ := exists_representation isBoundaryWord_square M torus.of_closed
  have matrix {u v} (h : IsHandle u v) : ρ (ofPair u v) = onHomology (lift ![u, v]) := by
    obtain ⟨φ, acts⟩ := (M).exists_induces (isHandle_iff.1 h)
    rw [ofPair_eq acts, ← hρ acts]
  have hL : ρ L = !![1, 0; 1, 1] := (matrix (by decide +kernel)).trans (by decide +kernel)
  have hR : ρ R = !![1, 1; 0, 1] := (matrix (by decide +kernel)).trans (by decide +kernel)
  exact ⟨ρ, hL, hR, fun g => (Subgroup.closure_le (Matrix.detMonoidHom.comp ρ).ker).2
    (by simp [Set.insert_subset_iff, hL, hR, Matrix.det_fin_two]) (generated g)⟩

open MatrixGroups in
/-- **The mapping class group of the once-punctured torus is SL₂(ℤ).** -/
theorem mod_torus : Nonempty (torus.Mod ≃* SL(2, ℤ)) :=
  let ⟨_, hL, hR, det⟩ := exists_matrices
  nonempty_mulEquiv first second order hL hR generated det

/-! ## Dehn twists -/

/-- The class is the Dehn twist about some curve. -/
def IsDehnTwist {S : Surface} (g : S.Mod) : Prop :=
  ∃ γ φ, ∃ h : IsLift S.T S.T φ, S.T.IsCurve γ ∧ S.T.IsTwist γ φ ∧ S.classOf h = g

private theorem isDehnTwist_ofPair (c t : FreeGroup (Fin 2)) (i : Fin 2)
    (h : IsHandle u v ∧ lift ![u, v] c = c ∧ lift ![u, v] t = c * t ∧ (exponents c i).natAbs = 1 ∧
      ∀ a, of a ∈ [c, t] ∨ (of a)⁻¹ ∈ [c, t]) : IsDehnTwist (ofPair u v ^ handedness ((M).iso c).1) := by
  obtain ⟨handle, fixed, moved, unit, basis⟩ := h
  obtain ⟨φ, acts⟩ := (M).exists_induces (isHandle_iff.1 handle)
  have mem : ∀ w ∈ [c, t], w ∈ Subgroup.closure (insert t {w | lift ![u, v] w = w}) := by
    simpa using ⟨Subgroup.subset_closure (.inr fixed), Subgroup.subset_closure (.inl rfl)⟩
  have twist := acts.transvects isBoundaryWord_square (isHandle_iff.1 handle) fixed moved
    (fun a => (basis a).elim (mem _) fun inverse => inv_mem_iff.1 (mem _ inverse)) _ unit
  refine ⟨_, _, twist.isCurve.isLift_twist, twist.isCurve, twist.isCurve.isTwist_iff.2 rfl, ?_⟩
  rw [ofPair_eq acts]
  refine (congrArg QuotientGroup.mk (Subtype.ext ?_)).trans (map_zpow (QuotientGroup.mk' torus.trivialMaps) _ _)
  simp only [Subgroup.coe_zpow, twist.eq_twist, handedness]
  split_ifs <;> simp

/-- The generators `L` and `R⁻¹` twist in the same direction, since the quarter turn takes one curve to the other. -/
private theorem isDehnTwist_generators : IsDehnTwist L ∧ IsDehnTwist R⁻¹ ∨ IsDehnTwist L⁻¹ ∧ IsDehnTwist R := by
  have left := isDehnTwist_ofPair (u := of 0 * of 1) (v := of 1) (of 1)⁻¹ (of 0)⁻¹ 1 (by decide +kernel)
  have right := isDehnTwist_ofPair (u := of 0) (v := of 1 * (of 0)⁻¹) (of 0) (of 1)⁻¹ 0 (by decide +kernel)
  rw [← L] at left
  rw [← inverse] at right
  have turn := isHandle_iff.1 (show IsHandle (of 0 * of 1 * (of 0)⁻¹) (of 0)⁻¹ by decide +kernel)
  obtain ⟨φ, acts⟩ := (M).exists_induces turn
  have same := apply_mem_leftOf_conj acts.isLift.preservesOrder (x := ⊤) (γ := ((M).iso (of 1)⁻¹).1)
  rw [(acts.conj _).trans (b := ((M).iso _).1) (c := ((M).iso (of 0)).1) (by simp), acts.apply_top_iff.2 turn] at same
  unfold handedness at left right
  split_ifs at left with side
  · exact .inr ⟨by simpa using left, by simpa [same.2 side] using right⟩
  · exact .inl ⟨by simpa using left, by simpa [mt same.1 side] using right⟩

/-- The group of the torus is generated by two Dehn twists that satisfy the braid relation. So our twists are single
twists, and turn the same way. -/
theorem braid_relation : ∃ s t : torus.Mod,
    IsDehnTwist s ∧ IsDehnTwist t ∧ s * t * s = t * s * t ∧ Subgroup.closure {s, t} = ⊤ := by
  have all {K : Subgroup torus.Mod} (left : L ∈ K) (right : R ∈ K) : K = ⊤ :=
    eq_top_iff.2 fun g _ => (Subgroup.closure_le K).2 (by simp [Set.insert_subset_iff, left, right]) (generated g)
  have braid := first.trans second.symm
  obtain ⟨left, right⟩ | ⟨left, right⟩ := isDehnTwist_generators
  · exact ⟨_, _, left, right, braid,
      all (Subgroup.subset_closure (.inl rfl)) (inv_mem_iff.1 (Subgroup.subset_closure (.inr rfl)))⟩
  · exact ⟨_, _, left, right, inv_injective (by simpa [mul_assoc] using braid),
      all (inv_mem_iff.1 (Subgroup.subset_closure (.inl rfl))) (Subgroup.subset_closure (.inr rfl))⟩

/-- A twist of the torus is not conjugate to its inverse, which is its mirror image. So our conjugators do keep the
orientation. -/
theorem exists_not_conjugate_inv : ∃ γ φ, ∃ h : IsLift torus.T torus.T φ,
    torus.T.IsCurve γ ∧ torus.T.IsTwist γ φ ∧ ¬ Conjugate ⟨torus, φ, h⟩ ⟨torus, φ⁻¹, h.inv⟩ := by
  suffices chiral : ¬ IsConj R R⁻¹ by
    obtain ⟨-, γ, φ, h, curve, twist, eq⟩ | ⟨-, γ, φ, h, curve, twist, eq⟩ := isDehnTwist_generators
    all_goals
      refine ⟨γ, φ, h, curve, twist, fun conjugate => ?_⟩
      have conj : IsConj (torus.classOf h) (torus.classOf h)⁻¹ := (conjugate_iff_isConj _ _).1 conjugate
      rw [eq] at conj
    exacts [chiral (by simpa only [inv_inv] using conj.symm), chiral conj]
  intro conjugate
  obtain ⟨ρ, -, twist, det⟩ := exists_matrices
  obtain ⟨c, eq⟩ := isConj_iff.1 conjugate
  have det := det c
  have : ρ (R * (c * R)) = ρ c := by rw [eq_mul_of_mul_inv_eq eq, mul_inv_cancel_left]
  rw [map_mul, map_mul, twist, ← Matrix.ext_iff] at this
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.forall_fin_two] at this
  simp at this
  rw [Matrix.det_fin_two, show ρ c 1 0 = 0 by omega, show ρ c 1 1 = -ρ c 0 0 by omega] at det
  linarith [mul_self_nonneg (ρ c 0 0)]

end Sanity

end MappingClasses
