import MappingClasses.Curves.Stabilizer

/-!
# Curve systems

A curve system is handled as the set of all its lifts, in both directions. To *saturate* a set of axes is to add all the
other lifts of the same curves. This file has the ways to make new systems from old ones, and the action of classes on
them.
-/

noncomputable section

namespace MappingClasses

open Equiv
open scoped Pointwise

/-- The image of a set of axes under `φ`. -/
def conjSet (φ : Perm Cusp) (R : Set (Perm Cusp)) : Set (Perm Cusp) := MulAut.conj φ • R

/-- All lifts, in both directions, of the curves in a set. -/
def Triangulation.saturate (T : Triangulation) (C : Set (Perm Cusp)) : Set (Perm Cusp) :=
  {γ | ∃ β ∈ C, T.SameCurve β γ ∨ T.SameCurve β⁻¹ γ}

variable {T T' : Triangulation} {β γ δ φ ψ f g : Perm Cusp} {C R R' : Set (Perm Cusp)} {x y : Cusp} {L : List Lift}

theorem mem_conjSet : γ ∈ conjSet φ R ↔ φ⁻¹ * γ * φ ∈ R := Set.mem_smul_set_iff_inv_smul_mem

@[simp] theorem conj_mem_conjSet : φ * γ * φ⁻¹ ∈ conjSet φ R ↔ γ ∈ R := Set.smul_mem_smul_set_iff (a := MulAut.conj φ)

@[simp] theorem conjSet_one : conjSet 1 R = R := by simp [conjSet]

theorem conjSet_mul : conjSet (φ * ψ) R = conjSet φ (conjSet ψ R) := by simp [conjSet, mul_smul]

theorem forall_mem_conjSet {P : Perm Cusp → Prop} : (∀ γ ∈ conjSet φ R, P γ) ↔ ∀ γ ∈ R, P (φ * γ * φ⁻¹) :=
  Set.forall_mem_image

theorem conjSet_eq_iff : conjSet φ R = R' ↔ ∀ γ, φ * γ * φ⁻¹ ∈ R' ↔ γ ∈ R := by
  rw [eq_comm, Set.ext_iff, (MulAut.conj φ).surjective.forall]
  simp only [MulAut.conj_apply, conj_mem_conjSet]

theorem preserves_iff : Preserves f R ↔ conjSet f R = R := conjSet_eq_iff.symm

theorem preserves_iff_mem_normalizer : Preserves f R ↔ f ∈ Subgroup.normalizer R := forall_congr' fun _ => Iff.comm

theorem Preserves.one : Preserves 1 R := preserves_iff_mem_normalizer.2 (one_mem _)

theorem Preserves.mul : Preserves f R → Preserves g R → Preserves (f * g) R := by
  simpa only [preserves_iff_mem_normalizer] using mul_mem

theorem Preserves.inv : Preserves f R → Preserves f⁻¹ R := by simpa only [preserves_iff_mem_normalizer] using inv_mem

theorem Preserves.pow : Preserves f R → ∀ n : ℕ, Preserves (f ^ n) R := by
  simpa only [preserves_iff_mem_normalizer] using pow_mem

theorem Preserves.zpow : Preserves f R → ∀ k : ℤ, Preserves (f ^ k) R := by
  simpa only [preserves_iff_mem_normalizer] using zpow_mem

namespace Triangulation

theorem subset_saturate : C ⊆ T.saturate C := fun γ mem => ⟨γ, mem, .inl (.refl γ)⟩

theorem inv_mem_saturate (h : γ ∈ T.saturate C) : γ⁻¹ ∈ T.saturate C :=
  h.imp fun β h => ⟨h.1, h.2.symm.imp (inv_inv β ▸ ·.inv) (·.inv)⟩

theorem SameCurve.mem_saturate (same : T.SameCurve γ β) (h : γ ∈ T.saturate C) : β ∈ T.saturate C :=
  h.imp fun _ h => ⟨h.1, h.2.imp (·.trans same) (·.trans same)⟩

theorem curves_eq_saturate : T.curves L = T.saturate {γ | ∃ β ∈ L, β.1 = γ} :=
  Set.ext fun _ => ⟨fun ⟨β, mem, same⟩ => ⟨_, ⟨β, mem, rfl⟩, same⟩, fun ⟨_, ⟨β, mem, eq⟩, same⟩ => ⟨β, mem, eq ▸ same⟩⟩

@[simp] theorem curves_nil : T.curves [] = ∅ := by simp [curves]

theorem curves_append (L L' : List Lift) : T.curves (L ++ L') = T.curves L ∪ T.curves L' := by
  ext
  simp only [curves, Set.mem_union, Set.mem_ofPred_eq, List.mem_append, or_and_right, exists_or]

theorem mem_curves {γ : Lift} (h : γ ∈ L) : γ.1 ∈ T.curves L := ⟨γ, h, .inl (.refl _)⟩

/-- Curves that do not cross each other form a system. -/
theorem isCurveSystem_saturate (curve : ∀ γ ∈ C, T.IsCurve γ)
    (apart : ∀ γ ∈ C, ∀ β ∈ C, ∀ δ ∈ T.deck, ¬ Crosses γ (δ * β * δ⁻¹)) : T.IsCurveSystem (T.saturate C) where
  isCurve _ := fun ⟨β, mem, same⟩ => same.elim (·.isCurve (curve β mem)) (·.isCurve (curve β mem).inv)
  inv_mem _ := inv_mem_saturate
  conj_mem _ h δ hδ := SameCurve.mem_saturate ⟨δ, hδ, rfl⟩ h
  not_crosses := by
    rintro _ ⟨γ, hγ, same⟩ _ ⟨β, hβ, same'⟩
    have key {δ ε} (hδ : δ ∈ T.deck) (hε : ε ∈ T.deck) : ¬ Crosses (δ * γ * δ⁻¹) (ε * β * ε⁻¹) := by
      simpa [mul_assoc] using
        mt (crosses_conj (preservesOrder_of_mem hδ)).1 (apart γ hγ β hβ _ (mul_mem (inv_mem hδ) hε))
    obtain ⟨δ, hδ, rfl⟩ | ⟨δ, hδ, rfl⟩ := same <;> obtain ⟨ε, hε, rfl⟩ | ⟨ε, hε, rfl⟩ := same' <;>
      simpa only [← conj_inv, crosses_inv_left, crosses_inv_right] using key hδ hε

theorem IsCurve.isCurveSystem (h : T.IsCurve γ) : T.IsCurveSystem (T.saturate {γ}) :=
  isCurveSystem_saturate (by simpa using h) (by simpa using h.simple)

theorem isCurveSystem_empty : T.IsCurveSystem ∅ := ⟨nofun, nofun, nofun, nofun⟩

theorem conjSet_saturate (hφ : IsLift T T' φ) : conjSet φ (T.saturate C) = T'.saturate (conjSet φ C) := by
  refine conjSet_eq_iff.2 fun γ =>
    ⟨fun ⟨β, mem, same⟩ => ⟨_, mem_conjSet.1 mem, ?_⟩, fun ⟨β, mem, same⟩ => ⟨_, conj_mem_conjSet.2 mem, ?_⟩⟩
  · simpa [mul_assoc] using same.imp (·.conj hφ.inv) (·.conj hφ.inv)
  · simpa only [conj_inv] using same.imp (·.conj hφ) (·.conj hφ)

namespace IsCurveSystem

variable (hR : T.IsCurveSystem R)
include hR

theorem isHyperbolic (h : γ ∈ R) : IsHyperbolic γ := (hR.isCurve γ h).isHyperbolic

theorem inv_mem_iff : γ⁻¹ ∈ R ↔ γ ∈ R := ⟨hR.inv_mem _, hR.inv_mem _⟩

theorem mem_of_sameCurve (h : γ ∈ R) (same : T.SameCurve γ β) : β ∈ R :=
  let ⟨δ, mem, eq⟩ := same
  eq ▸ hR.conj_mem γ h δ mem

theorem preserves (hδ : δ ∈ T.deck) : Preserves δ R := fun γ =>
  ⟨fun h => hR.mem_of_sameCurve h (.symm ⟨δ, hδ, rfl⟩), fun h => hR.conj_mem γ h δ hδ⟩

theorem saturate_subset (h : C ⊆ R) : T.saturate C ⊆ R := fun _ ⟨_, mem, same⟩ =>
  same.elim (hR.mem_of_sameCurve (h mem)) (hR.mem_of_sameCurve (hR.inv_mem _ (h mem)))

protected theorem saturate (h : C ⊆ R) : T.IsCurveSystem (T.saturate C) :=
  isCurveSystem_saturate (fun γ mem => hR.isCurve γ (h mem))
    fun γ hγ β hβ δ hδ => hR.not_crosses γ (h hγ) _ (hR.conj_mem β (h hβ) δ hδ)

theorem sdiff (hR' : T.IsCurveSystem R') : T.IsCurveSystem (R \ R') where
  isCurve γ h := hR.isCurve γ h.1
  inv_mem γ h := ⟨hR.inv_mem γ h.1, mt hR'.inv_mem_iff.1 h.2⟩
  conj_mem γ h δ hδ := ⟨hR.conj_mem γ h.1 δ hδ, mt (hR'.preserves hδ γ).1 h.2⟩
  not_crosses γ hγ β hβ := hR.not_crosses γ hγ.1 β hβ.1

theorem union (hR' : T.IsCurveSystem R') (apart : ∀ γ ∈ R, ∀ β ∈ R', ¬ Crosses γ β) : T.IsCurveSystem (R ∪ R') where
  isCurve γ h := h.elim (hR.isCurve γ) (hR'.isCurve γ)
  inv_mem γ h := h.imp (hR.inv_mem γ) (hR'.inv_mem γ)
  conj_mem γ h _ hδ := h.imp (hR.preserves hδ γ).2 (hR'.preserves hδ γ).2
  not_crosses := by
    rintro γ (hγ | hγ) β (hβ | hβ)
    exacts [hR.not_crosses γ hγ β hβ, apart γ hγ β hβ, mt Crosses.symm (apart β hβ γ hγ), hR'.not_crosses γ hγ β hβ]

/-- Classes take curve systems to curve systems. -/
theorem conj (hφ : IsLift T T' φ) : T'.IsCurveSystem (conjSet φ R) where
  isCurve := forall_mem_conjSet.2 fun γ h => (hR.isCurve γ h).conj hφ
  inv_mem := forall_mem_conjSet.2 fun γ h => by rwa [conj_inv, conj_mem_conjSet, hR.inv_mem_iff]
  conj_mem γ h δ hδ := by simpa [mem_conjSet, mul_assoc] using hR.conj_mem _ (mem_conjSet.1 h) _ (hφ.inv_conj_mem hδ)
  not_crosses := by simpa only [forall_mem_conjSet, crosses_conj hφ.preservesOrder] using hR.not_crosses

theorem eq_of_leftOf_eq (hγ : γ ∈ R) (hβ : β ∈ R) (eq : leftOf γ = leftOf β) : γ = β :=
  (hR.isCurve γ hγ).eq_of_leftOf_eq (hR.isCurve β hβ) eq

/-- Any two lifts of a system have nested sides. -/
theorem nested (hγ : γ ∈ R) (hβ : β ∈ R) :
    leftOf γ ⊆ leftOf β ∨ leftOf β ⊆ leftOf γ ∨ leftOf γ ⊆ leftOf β⁻¹ ∨ leftOf β⁻¹ ⊆ leftOf γ :=
  ((hR.isHyperbolic hγ).not_crosses_iff (hR.isHyperbolic hβ)).1 (hR.not_crosses γ hγ β hβ)

/-- The lifts that cross a chord are linearly ordered along it. -/
theorem subset_total (hγ : γ ∈ R) (hβ : β ∈ R) (hx : x ∈ leftOf γ) (hx' : x ∈ leftOf β) (hy : y ∉ leftOf γ)
    (hy' : y ∉ leftOf β) : leftOf γ ⊆ leftOf β ∨ leftOf β ⊆ leftOf γ :=
  (hR.isHyperbolic hγ).subset_total (hR.isHyperbolic hβ) (hR.not_crosses γ hγ β hβ) hx hx' hy hy'

end IsCurveSystem

end Triangulation

end MappingClasses
