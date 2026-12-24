import DegreeFalls.Falls.Lifting
import DegreeFalls.Guessing.Event

/-!
# The Kipnis–Shamir equations after a guess

The quadratic parts of the equations are copies of the same bilinear forms, one for each kernel vector. After a guess,
they are the terms of these forms in the free unknowns.
-/

namespace DegreeFalls.MinRank
noncomputable section
open Finset Λ Matrix

variable {M K r κ : ℕ}

/-! ## Restriction -/

namespace Subcube
variable {τ σ : Subcube K r κ} {P : BoolPoly (Unknown K r κ)}

/-- Restriction, as a linear map. -/
def restrictₗ (τ : Subcube K r κ) : BoolPoly (Unknown K r κ) →ₗ[𝔽₂] BoolPoly (Unknown K r κ) :=
  .funLeft 𝔽₂ 𝔽₂ (τ.fixed.piecewise τ.value ·)

theorem restrict_mul (τ : Subcube K r κ) (P Q : BoolPoly (Unknown K r κ)) :
    τ.restrict (P * Q) = τ.restrict P * τ.restrict Q := rfl

theorem restrict_monomial (τ : Subcube K r κ) (s : Finset (Unknown K r κ)) :
    τ.restrict (.monomial s) = (∏ v ∈ s ∩ τ.fixed, τ.value v) • BoolPoly.monomial (s \ τ.fixed) := by
  funext z
  simp only [restrict, BoolPoly.monomial, prod_ite, filter_mem_eq_inter, sdiff_eq_filter, Pi.smul_apply, smul_eq_mul]

theorem restrict_mem_supported {A B : Set (Finset (Unknown K r κ))} (hP : P ∈ BoolPoly.supported A)
    (h : ∀ s ∈ A, s \ τ.fixed ∈ B) : τ.restrict P ∈ BoolPoly.supported B := by
  refine (Submodule.span_le (p := (BoolPoly.supported B).comap τ.restrictₗ)).2 ?_ hP
  rintro _ ⟨s, hs, rfl⟩
  change τ.restrict (.monomial s) ∈ BoolPoly.supported B
  rw [restrict_monomial]
  exact Submodule.smul_mem _ _ (BoolPoly.monomial_mem_supported (h s hs))

/-- A smaller subcube fixes more unknowns, with the same values. -/
theorem points_subset_iff : σ.points ⊆ τ.points ↔ ∀ v ∈ τ.fixed, v ∈ σ.fixed ∧ σ.value v = τ.value v := by
  refine ⟨fun sub v hv => ?_, fun h z hz v hv => (hz v (h v hv).1).trans (h v hv).2⟩
  have := sub (a := fun v => if v ∈ σ.fixed then σ.value v else τ.value v + 1) (fun _ h => ite_eq_left h) v hv
  by_cases mem : v ∈ σ.fixed <;> simp_all

theorem restrict_restrict (sub : σ.points ⊆ τ.points) (P : BoolPoly (Unknown K r κ)) :
    σ.restrict (τ.restrict P) = σ.restrict P := by
  refine funext fun z => congrArg P (funext fun v => ?_)
  by_cases hv : v ∈ τ.fixed
  · simp [hv, points_subset_iff.1 sub v hv]
  · simp [hv]

/-- After a guess, the top forms are the terms of the old ones in the free unknowns. -/
theorem hasTopForms {G ι : Type} [AddCommMonoid G] [PartialOrder G] [CanonicallyOrderedAdd G] {w : Unknown K r κ → G}
    {δ : ι → G} {F : ι → BoolPoly (Unknown K r κ)} {f : ι → Λ 𝔽₂ (Unknown K r κ)} (τ : Subcube K r κ)
    (h : HasTopForms w δ univ F f) :
    HasTopForms w δ τ.fixedᶜ (fun i => τ.restrict (F i)) fun i => part {t | t ⊆ τ.fixedᶜ} (f i) where
  top i := by
    refine supported_mono ?_ (part_mem_supported_inter (h.top i))
    exact fun t ht => ⟨ht.1, ht.2.2⟩
  rest i := by
    have free (t : Finset (Unknown K r κ)) : t \ τ.fixed ⊆ τ.fixedᶜ := subset_compl_iff_disjoint_right.2 sdiff_disjoint
    rw [← sub_add_sub_cancel _ (τ.restrict (toBoolPoly (f i)))]
    refine add_mem (restrict_mem_supported (h.rest i) ?_) (map_mem_of_supported
      (τ.restrictₗ ∘ₗ toBoolPoly - toBoolPoly ∘ₗ part {t | t ⊆ τ.fixedᶜ}) (h.top i) ?_)
    · rintro t ⟨-, small, below⟩
      exact ⟨free t, (card_le_card sdiff_subset).trans small, (degree_mono w sdiff_subset).trans below⟩
    · rintro t ⟨-, two, deg⟩
      change τ.restrict (toBoolPoly (monomial t)) - toBoolPoly (part _ (monomial t)) ∈ _
      rw [toBoolPoly_monomial, restrict_monomial]
      by_cases sub : t ⊆ τ.fixedᶜ
      · have disjoint := subset_compl_iff_disjoint_right.1 sub
        rw [part_monomial_of_mem (by exact sub)]
        simp [disjoint_iff_inter_eq_empty.1 disjoint, sdiff_eq_self_of_disjoint disjoint]
      · have : #(t \ τ.fixed) < #t := card_lt_card (ssubset_of_subset_of_ne sdiff_subset fun e => sub (e ▸ free t))
        rw [part_monomial_of_notMem (by exact sub), map_zero, sub_zero]
        exact Submodule.smul_mem _ _
          (BoolPoly.monomial_mem_supported ⟨free t, by omega, (degree_mono w sdiff_subset).trans_eq deg⟩)

end Subcube

/-! ## The equations -/

/-- The multidegree of the equation `i` for the kernel vector `j`. -/
def equationDegree (p : Fin κ × Fin M) : Multidegree κ := (1, Pi.single p.1 1)

theorem Subcube.mac_eq_products (τ : Subcube K r κ) (g : Fin κ → Fin M → BoolPoly (Unknown K r κ))
    (𝒟 : Set (Multidegree κ)) :
    τ.Mac g 𝒟 = products (fun p => τ.restrict (g p.1 p.2)) (multipliers Unknown.degree equationDegree τ.fixedᶜ 𝒟) := by
  simp only [Subcube.Mac, products, multipliers, Prod.exists, Set.mem_ofPred_eq, and_assoc,
    subset_compl_iff_disjoint_right]
  rfl

private theorem dotProduct_kernelVector (h : r ≤ M) (a : Fin M → 𝔽₂) (z : Unknown K r κ → 𝔽₂) (j : Fin κ) :
    a ⬝ᵥ kernelVector z j =
      ∑ y, a (Fin.castLE h y) * z (.inr (j, y)) + a ⬝ᵥ kernelVector (0 : Unknown K r κ → 𝔽₂) j := by
  rw [← sub_eq_iff_eq_add, ← dotProduct_sub]
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun c hc => ?_) fun y => ?_).symm
  · simp [kernelVector, show ¬ c.val < r from fun lt => hc ⟨⟨c, lt⟩, rfl⟩]
  · simp [kernelVector]

/-- The quadratic parts of the Kipnis–Shamir equations are the copies of `M` bilinear forms. -/
theorem hasTopForms_kipnisShamir (h : r ≤ M) (T₀ : Matrix (Fin M) (Fin M) 𝔽₂) (T : Fin K → Matrix (Fin M) (Fin M) 𝔽₂) :
    HasTopForms Unknown.degree equationDegree univ (fun p => kipnisShamir r κ T₀ T p.1 p.2)
      (copies κ (bilinearParts h T)) := by
  constructor
  · refine fun p => sum_mem fun q _ => Submodule.smul_mem _ _ ?_
    rw [← monomial_pair Sum.inl_ne_inr]
    exact monomial_mem_supported (by simp [degree, Unknown.degree, equationDegree])
  rintro ⟨j, i⟩
  let e : Fin M → 𝔽₂ := kernelVector (0 : Unknown K r κ → 𝔽₂) j
  have expand : kipnisShamir r κ T₀ T j i = toBoolPoly (copies κ (bilinearParts h T) (j, i)) +
      ((T₀ i ⬝ᵥ e) • BoolPoly.monomial ∅ + ∑ x, (T x i ⬝ᵥ e) • BoolPoly.monomial {Sum.inl x} +
        ∑ y, T₀ i (Fin.castLE h y) • BoolPoly.monomial {Sum.inr (j, y)}) := by
    simp only [copies, onCopy, bilinearParts, ← monomial_pair Sum.inl_ne_inr, map_sum, map_smul, toBoolPoly_monomial]
    funext z
    have row : (T₀ + ∑ l, z (.inl l) • T l) i = T₀ i + ∑ l, z (.inl l) • T l i := by
      ext c
      simp [Matrix.sum_apply, Finset.sum_apply]
    change (T₀ + ∑ l, z (.inl l) • T l) i ⬝ᵥ kernelVector z j = _
    simp only [row, add_dotProduct, sum_dotProduct, smul_dotProduct]
    simp only [dotProduct_kernelVector h _ z, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, BoolPoly.monomial,
      prod_pair Sum.inl_ne_inr, prod_singleton, prod_empty, smul_eq_mul, Fintype.sum_prod_type, mul_add, mul_sum,
      sum_add_distrib, mul_left_comm (z (.inl _)), mul_comm (z (.inl _)) (_ ⬝ᵥ _)]
    ring
  rw [expand, add_sub_cancel_left]
  refine add_mem (add_mem ?_ (sum_mem fun x _ => ?_)) (sum_mem fun y _ => ?_) <;>
    exact Submodule.smul_mem _ _ (BoolPoly.monomial_mem_supported (by simp [degree, Unknown.degree, equationDegree]))

end
end DegreeFalls.MinRank
