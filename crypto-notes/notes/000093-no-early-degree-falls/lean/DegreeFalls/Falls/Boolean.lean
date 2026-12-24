import DegreeFalls.MinRank.Definitions
import DegreeFalls.Regularity.Ring
import Shared.Algebra.MvPolynomial.Cube

/-!
# Boolean polynomials

The monomials are a basis of the Boolean polynomials. So these and `Λ` are the same vector space, with two products that
agree in their top terms.
-/

namespace DegreeFalls
noncomputable section
open Finset

variable {V : Type} {A B C : Set (Finset V)} {P Q : BoolPoly V}

namespace BoolPoly

@[simp] theorem monomial_empty : (monomial ∅ : BoolPoly V) = 1 := rfl

theorem mul_self (P : BoolPoly V) : P * P = P := funext fun x => (by decide : ∀ a : 𝔽₂, a * a = a) (P x)

theorem monomial_mul [DecidableEq V] (s t : Finset V) : monomial s * monomial t = monomial (s ∪ t) := by
  have split (s t : Finset V) (h : s ⊆ t) : monomial (t \ s) * monomial s = monomial t := funext fun _ => prod_sdiff h
  calc monomial s * monomial t = monomial (s ∪ t) * monomial (s ∩ t) := funext fun _ => prod_union_inter.symm
    _ = monomial (s ∪ t) := by rw [← split (s ∩ t) (s ∪ t) inter_subset_union, mul_assoc, mul_self]

/-- The sums of monomials in `A`. -/
def supported (A : Set (Finset V)) : Submodule 𝔽₂ (BoolPoly V) := Submodule.span 𝔽₂ (monomial '' A)

theorem monomial_mem_supported {s : Finset V} (h : s ∈ A) : monomial s ∈ supported A :=
  Submodule.subset_span ⟨s, h, rfl⟩

theorem supported_mono (h : A ⊆ B) : supported A ≤ supported B := Submodule.span_mono (Set.image_mono h)

theorem mul_mem_of_supported {N : Submodule 𝔽₂ (BoolPoly V)} (hP : P ∈ supported A) (h : ∀ s ∈ A, monomial s * Q ∈ N) :
    P * Q ∈ N :=
  (Submodule.span_le (p := N.comap (LinearMap.mulRight 𝔽₂ Q))).2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) hP

theorem mul_mem_supported [DecidableEq V] (hP : P ∈ supported A) (hQ : Q ∈ supported B)
    (h : ∀ s ∈ A, ∀ t ∈ B, s ∪ t ∈ C) : P * Q ∈ supported C := by
  refine mul_mem_of_supported hP fun s hs => ?_
  rw [mul_comm]
  refine mul_mem_of_supported hQ fun t ht => ?_
  rw [mul_comm, monomial_mul]
  exact monomial_mem_supported (h s hs t ht)

theorem hasDegreeLE_iff {d : ℕ} : HasDegreeLE P d ↔ P ∈ supported {s | #s ≤ d} :=
  SetLike.ext_iff.1 (lowDegreeIn_eq_span_prod (d := d) rangesOverCube_zmod_two.quadratic) P

end BoolPoly

/-- Reads a combination of monomials as a Boolean polynomial. -/
def Λ.toBoolPoly : Λ 𝔽₂ V →ₗ[𝔽₂] BoolPoly V := Λ.basis.constr 𝔽₂ BoolPoly.monomial

open Λ

@[simp] theorem Λ.toBoolPoly_monomial (s : Finset V) : toBoolPoly (monomial s) = BoolPoly.monomial s := by
  rw [← coe_basis, toBoolPoly, Module.Basis.constr_basis]

theorem Λ.map_toBoolPoly_supported (A : Set (Finset V)) : (supported 𝔽₂ A).map toBoolPoly = BoolPoly.supported A := by
  simp only [supported, BoolPoly.supported, Submodule.map_span, Set.image_image, toBoolPoly_monomial]

theorem Λ.toBoolPoly_mem_supported {u : Λ 𝔽₂ V} (hu : u ∈ supported 𝔽₂ A) : toBoolPoly u ∈ BoolPoly.supported A :=
  map_toBoolPoly_supported A ▸ Submodule.mem_map_of_mem hu

variable [DecidableEq V]

/-- The two products differ only where two monomials share a variable. -/
theorem Λ.toBoolPoly_mul_sub_mem {u v : Λ 𝔽₂ V} (hu : u ∈ supported 𝔽₂ A) (hv : v ∈ supported 𝔽₂ B)
    (h : ∀ s ∈ A, ∀ t ∈ B, #(s ∪ t) < #s + #t → s ∪ t ∈ C) :
    toBoolPoly u * toBoolPoly v - toBoolPoly (u * v) ∈ BoolPoly.supported C := by
  refine map_mem_of_supported
    (LinearMap.mulRight 𝔽₂ (toBoolPoly v) ∘ₗ toBoolPoly - toBoolPoly ∘ₗ LinearMap.mulRight 𝔽₂ v) hu fun s hs => ?_
  refine map_mem_of_supported (LinearMap.mulLeft 𝔽₂ (toBoolPoly (monomial s)) ∘ₗ toBoolPoly -
    toBoolPoly ∘ₗ LinearMap.mulLeft 𝔽₂ (monomial s)) hv fun t ht => ?_
  change toBoolPoly (monomial s) * toBoolPoly (monomial t) - toBoolPoly (monomial s * monomial t) ∈ _
  rw [toBoolPoly_monomial, toBoolPoly_monomial, BoolPoly.monomial_mul]
  by_cases disjoint : Disjoint s t
  · rw [← monomial_union disjoint, toBoolPoly_monomial, sub_self]
    exact zero_mem _
  · rw [monomial_mul_eq_zero disjoint, map_zero, sub_zero]
    have := card_union_add_card_inter s t
    have := card_pos.2 (not_disjoint_iff_nonempty_inter.1 disjoint)
    exact BoolPoly.monomial_mem_supported (h s hs t ht (by omega))

/-! ## Coefficients -/

namespace BoolPoly

/-- The coefficient of the monomial `s`, by Möbius inversion. -/
def coeff (s : Finset V) : BoolPoly V →ₗ[𝔽₂] 𝔽₂ := ∑ t ∈ s.powerset, LinearMap.proj fun v => if v ∈ t then 1 else 0

theorem coeff_apply (s : Finset V) (P : BoolPoly V) :
    coeff s P = ∑ t ∈ s.powerset, P fun v => if v ∈ t then 1 else 0 := LinearMap.sum_apply _ _ _

theorem coeff_monomial (s r : Finset V) : coeff s (monomial r) = if r = s then 1 else 0 := by
  have value (t : Finset V) : monomial r (fun v => if v ∈ t then 1 else 0) = if r ⊆ t then 1 else 0 := by
    simp only [monomial, prod_boole, subset_iff]
  simp only [coeff_apply, value]
  by_cases sub : s ⊆ r
  · rw [sum_eq_single_of_mem s (mem_powerset_self s) fun t ht ne =>
      ite_eq_right fun h => ne (Subset.antisymm (mem_powerset.1 ht) (sub.trans h))]
    exact if_congr ⟨fun h => Subset.antisymm h sub, fun h => h ▸ Subset.rfl⟩ rfl rfl
  · -- A variable of `s` outside `r` pairs off the terms.
    obtain ⟨v, hs, hr⟩ := not_subset.1 sub
    rw [ite_eq_right (c := r = s) fun h => hr (h ▸ hs), ← insert_erase hs, sum_powerset_insert (notMem_erase v s)]
    simp only [subset_insert_iff, erase_eq_of_notMem hr]
    exact CharTwo.add_self_eq_zero _

theorem coeff_toBoolPoly (s : Finset V) (u : Λ 𝔽₂ V) : coeff s (toBoolPoly u) = Λ.coeff s u :=
  map_eq_of_supported (coeff s ∘ₗ toBoolPoly) _ (mem_supported_univ u) fun t _ => by
    rw [LinearMap.comp_apply, toBoolPoly_monomial, coeff_monomial, Λ.coeff_monomial]

variable [Fintype V]

theorem exists_toBoolPoly_eq (P : BoolPoly V) : ∃ u, toBoolPoly u = P := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (fun u v e => Λ.ext fun s => by rw [← coeff_toBoolPoly, e, coeff_toBoolPoly]) P
  simp [Module.finrank_eq_card_basis (Λ.basis (k := 𝔽₂) (V := V))]

theorem mem_supported : P ∈ supported A ↔ ∀ s ∉ A, coeff s P = 0 := by
  rw [← map_toBoolPoly_supported]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa only [coeff_toBoolPoly] using Λ.mem_supported.1 hu
  · obtain ⟨u, rfl⟩ := exists_toBoolPoly_eq P
    exact fun h => ⟨u, Λ.mem_supported.2 (by simpa only [coeff_toBoolPoly] using h), rfl⟩

theorem mem_monomials {s : Finset V} : s ∈ P.monomials ↔ coeff s P ≠ 0 := by
  rw [monomials, mem_filter, ← coeff_apply, and_iff_right (mem_univ s)]
  exact (by decide : ∀ a : 𝔽₂, a = 1 ↔ a ≠ 0) _

theorem mem_supported_iff_monomials : P ∈ supported A ↔ ∀ s ∈ P.monomials, s ∈ A := by
  simp only [mem_supported, mem_monomials]
  exact forall_congr' fun _ => not_imp_comm

/-- A Boolean polynomial is the sum of its monomials. -/
theorem sum_monomials (P : BoolPoly V) : ∑ s ∈ P.monomials, monomial s = P := by
  obtain ⟨u, rfl⟩ := exists_toBoolPoly_eq P
  conv_rhs => rw [← sum_coeff_smul_monomial u, map_sum]
  simp only [monomials, sum_filter, ← coeff_apply, coeff_toBoolPoly, map_smul, toBoolPoly_monomial]
  refine sum_congr rfl fun s _ => ?_
  rcases (by decide : ∀ a : 𝔽₂, a = 0 ∨ a = 1) (Λ.coeff s u) with h | h <;> simp [h]

end BoolPoly

end
end DegreeFalls
