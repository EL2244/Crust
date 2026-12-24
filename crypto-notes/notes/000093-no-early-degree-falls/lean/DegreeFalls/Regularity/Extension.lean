import DegreeFalls.Regularity.Syzygies

/-!
# Regularity on an extension

The rule (Extension) of Section 5.1: a list that is regular on a submodule and on the quotient is regular on the whole
module. The submodules that we need are direct sums of shifted copies of one quotient ring.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {k V G ι κ : Type} [CommRing k] [AddCommMonoid G] [DecidableEq G]

theorem Λ.coeff_mul_monomial [DecidableEq V] (u : Λ k V) (μ t : Finset V) :
    coeff t (u * monomial μ) = if μ ⊆ t then coeff (t \ μ) u else 0 := by
  induction u using Λ.induction_on with
  | monomial s =>
    by_cases h : Disjoint s μ
    · rw [← monomial_union h, coeff_monomial, coeff_monomial, ← ite_and]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro rfl
        exact ⟨subset_union_right, (union_sdiff_cancel_right h).symm⟩
      · rintro ⟨sub, rfl⟩
        exact sdiff_union_of_subset sub
    · rw [monomial_mul_eq_zero h, map_zero, coeff_monomial, ite_eq_right (c := s = t \ μ) fun e => h (e ▸ sdiff_disjoint),
        ite_self]
  | add u v hu hv => rw [add_mul, map_add, hu, hv]; split_ifs <;> simp
  | smul c u hu => rw [smul_mul_assoc, map_smul, hu]; split_ifs <;> simp

variable [CharP k 2] {w : V → G} {δ : ι → G} {T : Set G} {I J : Ideal (Λ k V)} {f : ι → Λ k V} {S : Finset ι} {e : G}

/-- **(Extension)** Let the forms `μ m` generate a submodule of `Λ / I` that is a direct sum of copies of `Λ / J`. A
list that is regular on these copies and on the quotient is regular on `Λ / I`. -/
theorem Regular.extension (h : Graded w δ I f) {μ : κ → Λ k V} {A : Finset κ} (hμ : ∀ m, μ m ∈ forms k w e)
    (direct : ∀ c : κ → Λ k V, ∑ m ∈ A, c m * μ m ∈ I ↔ ∀ m ∈ A, c m ∈ J)
    (submodule : Regular w δ (shift T e) J f S) (quotient : Regular w δ T (I ⊔ idealOf μ A) f S) :
    Regular w δ T I f S := by
  intro u hu syzygy
  have h' : Graded w δ (I ⊔ idealOf μ A) f := { h with ideal := h.ideal.sup (isHomogeneous_idealOf hμ A) }
  -- Up to a trivial syzygy, `u` lies in the submodule, where it has the coordinates `c`.
  obtain ⟨U, symm, deg, hU⟩ := (quotient u hu (Ideal.mem_sup_left syzygy)).exists_matrix h' hu
  choose! c hdeg hc using fun i hi => h.ideal.exists_multipliers hμ
    (sub_mem (hu i hi) (sum_mem fun j _ => mul_mem_piece (deg i j) (h.form j))) (hU i hi)
  -- Each coordinate is a syzygy on `Λ / J`.
  have each : ∀ m ∈ A, ∑ i ∈ S, c i m * f i ∈ J := by
    refine (direct _).1 ?_
    convert sub_mem syzygy (sum_mem fun i hi => I.mul_mem_right (f i) (hc i hi)) using 1
    simp only [sub_mul, sum_sub_distrib, sum_symmetric symm, h.mul_self, mul_zero, sum_const_zero,
      sub_zero, sub_sub_cancel]
    simp only [sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _)
  choose! U' symm' hU' using fun m hm =>
    submodule (c · m) (fun i hi => by rw [shift_comm]; exact hdeg i hi m) (each m hm)
  refine ⟨fun i j => U i j + ∑ m ∈ A, U' m i j * μ m, fun i j => ?_, fun i hi => ?_⟩
  · exact congrArg₂ _ (symm i j) (sum_congr rfl fun m hm => by rw [symm' m hm])
  · have swap : ∑ j ∈ S, ∑ m ∈ A, U' m i j * μ m * f j = ∑ m ∈ A, ∑ j ∈ S, U' m i j * f j * μ m :=
      sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    convert add_mem (hc i hi) ((direct _).2 fun m hm => hU' m hm i hi) using 1
    simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, sum_mul, swap]
    ring

/-- (Extension) for a ring whose basis is a family `Δ` of monomials. Each member of `Δ` is either in `rest`, or it is
the product of exactly one monomial in `A` with a member of `link`. -/
theorem Regular.of_monomials [DecidableEq V] (h : Graded w δ ⊥ f) {Δ rest link : Set (Finset V)} (hΔ : IsLowerSet Δ)
    (A : Finset (Finset V)) (deg : ∀ μ ∈ A, degree w μ = e) (distinct : ∀ μ ∈ A, ∀ μ' ∈ A, μ ∪ μ' ∈ Δ → μ = μ')
    (hlink : ∀ μ ∈ A, ∀ s, s ∈ link ↔ Disjoint s μ ∧ s ∪ μ ∈ Δ) (hrest : ∀ s, s ∈ rest ↔ s ∈ Δ ∧ ∀ μ ∈ A, ¬ μ ⊆ s)
    (submodule : Regular w δ (shift T e) (outside k link) f S) (quotient : Regular w δ T (outside k rest) f S) :
    Regular w δ T (outside k Δ) f S := by
  refine Regular.extension (μ := fun μ : A => monomial μ.1) (A := univ) { h with ideal := isHomogeneous_outside w Δ }
    (fun μ => monomial_mem_supported (deg μ.1 μ.2)) (fun c => ?_) submodule ?_
  · have lower (μ : A) : IsLowerSet link := fun s t (le : t ⊆ s) hs => by
      rw [hlink μ.1 μ.2] at hs ⊢
      exact ⟨hs.1.mono_left le, hΔ (union_subset_union le Subset.rfl) hs.2⟩
    constructor
    · intro mem μ _
      refine (mem_outside (lower μ)).2 fun s hs => ?_
      obtain ⟨disjoint, hs⟩ := (hlink μ.1 μ.2 s).1 hs
      have := (mem_outside hΔ).1 mem _ hs
      rwa [map_sum, sum_eq_single_of_mem μ (mem_univ _) fun μ' _ ne => (coeff_mul_monomial _ _ _).trans <|
        ite_eq_right fun sub => ne (Subtype.ext (distinct _ μ'.2 _ μ.2 (hΔ (union_subset sub subset_union_right) hs))),
        coeff_mul_monomial, ite_eq_left subset_union_right, union_sdiff_cancel_right disjoint] at this
    · refine fun mem => sum_mem fun μ hμ => (mem_outside_iff_supported hΔ).2 ?_
      refine mul_mem_supported ((mem_outside_iff_supported (lower μ)).1 (mem μ hμ))
        (monomial_mem_supported (Set.mem_singleton μ.1)) ?_
      rintro s hs _ rfl disjoint hΔ
      exact hs ((hlink μ.1 μ.2 s).2 ⟨disjoint, hΔ⟩)
  · convert quotient using 1
    refine le_antisymm (sup_le (outside_anti fun s hs => ((hrest s).1 hs).1)
      (idealOf_le.2 fun μ _ => monomial_mem_outside fun hμ => ((hrest _).1 hμ).2 μ.1 μ.2 Subset.rfl))
      (outside_le.2 fun s hs => ?_)
    by_cases mem : s ∈ Δ
    · obtain ⟨μ, hμ, sub⟩ : ∃ μ ∈ A, μ ⊆ s := by simpa [hrest, mem] using hs
      rw [← sdiff_union_of_subset sub, monomial_union sdiff_disjoint]
      exact Ideal.mem_sup_right
        (Ideal.mul_mem_left _ _ (mem_idealOf (f := fun μ : A => monomial μ.1) (mem_univ ⟨μ, hμ⟩)))
    · exact Ideal.mem_sup_left (monomial_mem_outside mem)

end
end DegreeFalls
