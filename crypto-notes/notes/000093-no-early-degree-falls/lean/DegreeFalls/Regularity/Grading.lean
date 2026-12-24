import DegreeFalls.Regularity.Ring

/-!
# Degrees, forms and homogeneous ideals

Each variable `v` has a degree `w v` in a commutative monoid `G`, such as `ℕ` for the total degree or `ℕ × ℕ` for
bidegrees. This makes `Λ` a graded algebra. "Up to a degree" is expressed by a set `T` of degrees.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {k V G ι : Type} [CommRing k] [AddCommMonoid G]

/-! ## Sets of degrees -/

/-- The degrees that lie in `T` after `e` is added. -/
def shift (T : Set G) (e : G) : Set G := (· + e) ⁻¹' T

@[simp] theorem mem_shift {T : Set G} {d e : G} : d ∈ shift T e ↔ d + e ∈ T := Iff.rfl

@[simp] theorem shift_zero (T : Set G) : shift T 0 = T := by ext; simp

theorem shift_shift (T : Set G) (e e' : G) : shift (shift T e) e' = shift T (e' + e) := by ext; simp [add_assoc]

theorem shift_comm (T : Set G) (e e' : G) : shift (shift T e) e' = shift (shift T e') e := by
  rw [shift_shift, shift_shift, add_comm]

section
variable [Preorder G] [CanonicallyOrderedAdd G] {T : Set G} (hT : IsLowerSet T) (e : G)
include hT

theorem _root_.IsLowerSet.shift_subset : shift T e ⊆ T := fun _ => hT le_self_add

protected theorem _root_.IsLowerSet.shift : IsLowerSet (shift T e) := hT.preimage add_left_mono

end

/-! ## Forms -/

/-- The degree of a monomial. -/
def degree (w : V → G) (s : Finset V) : G := ∑ v ∈ s, w v

theorem degree_union [DecidableEq V] (w : V → G) {s t : Finset V} (h : Disjoint s t) :
    degree w (s ∪ t) = degree w s + degree w t := sum_union h

theorem degree_mono [PartialOrder G] [CanonicallyOrderedAdd G] (w : V → G) {s t : Finset V} (h : s ⊆ t) :
    degree w s ≤ degree w t := sum_le_sum_of_subset h

theorem degree_union_le [PartialOrder G] [CanonicallyOrderedAdd G] [DecidableEq V] (w : V → G) (s t : Finset V) :
    degree w (s ∪ t) ≤ degree w s + degree w t := le_self_add.trans_eq sum_union_inter

@[simp] theorem degree_one (s : Finset V) : degree (fun _ => 1) s = #s := by simp [degree]

/-- The variables on the left have bidegree `(1, 0)`, and those on the right `(0, 1)`. -/
def bidegree {α β : Type} : α ⊕ β → ℕ × ℕ := Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)

@[simp] theorem degree_bidegree {α β : Type} (s : Finset (α ⊕ β)) : degree bidegree s = (#s.toLeft, #s.toRight) := by
  simp [degree, sum_sum_eq_sum_toLeft_add_sum_toRight, bidegree]

variable (k) in
/-- The combinations of the monomials whose degree is in `T`. -/
abbrev piece (w : V → G) (T : Set G) : Submodule k (Λ k V) := supported k {s | degree w s ∈ T}

variable (k) in
/-- The forms of degree `d`, that is, the homogeneous elements. -/
abbrev forms (w : V → G) (d : G) : Submodule k (Λ k V) := piece k w {d}

/-- The terms whose degree is in `T`. -/
abbrev component (w : V → G) (T : Set G) : Λ k V →ₗ[k] Λ k V := part {s | degree w s ∈ T}

variable {w : V → G} {T T' : Set G} {d e : G} {u g : Λ k V}

theorem piece_mono (h : T ⊆ T') : piece k w T ≤ piece k w T' := supported_mono fun _ hs => h hs

theorem monomial_mem_forms (w : V → G) (s : Finset V) : monomial s ∈ forms k w (degree w s) :=
  monomial_mem_supported rfl

theorem var_mem_forms (w : V → G) (v : V) : var v ∈ forms k w (w v) := by
  have := monomial_mem_forms (k := k) w {v}
  rwa [monomial_singleton, degree, sum_singleton] at this

theorem mul_mem_piece (hu : u ∈ piece k w (shift T e)) (hg : g ∈ forms k w e) : u * g ∈ piece k w T := by
  classical
  refine mul_mem_supported hu hg fun s hs t (ht : degree w t = e) hst => ?_
  rwa [Set.mem_ofPred_eq, degree_union w hst, ht]

theorem mul_mem_forms (hu : u ∈ forms k w d) (hg : g ∈ forms k w e) : u * g ∈ forms k w (d + e) :=
  mul_mem_piece (piece_mono (fun _ h => congrArg (· + e) h) hu) hg

instance : SetLike.GradedMonoid (forms k w) where
  one_mem := monomial_mem_forms w ∅
  mul_mem _ _ _ _ := mul_mem_forms

theorem prod_mem_forms {f : ι → Λ k V} {δ : ι → G} (hf : ∀ i, f i ∈ forms k w (δ i)) (S : Finset ι) :
    ∏ i ∈ S, f i ∈ forms k w (∑ i ∈ S, δ i) :=
  SetLike.prod_mem_graded (forms k w) δ f fun i _ => hf i

instance [DecidableEq G] : GradedAlgebra (forms k w) := DirectSum.IsInternal.gradedAlgebra <| by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_) (eq_top_iff.2 fun u _ => ?_)
  · have others : ⨆ e ≠ d, forms k w e ≤ piece k w {d}ᶜ :=
      iSup₂_le fun e ne => piece_mono (Set.singleton_subset_iff.2 ne)
    exact Submodule.disjoint_def.2 fun u hu mem => (part_eq_self hu).symm.trans (part_eq_zero (others mem))
  · exact map_mem_of_supported LinearMap.id (mem_supported_univ u) fun s _ =>
      Submodule.mem_iSup_of_mem _ (monomial_mem_forms w s)

theorem mul_self_of_mem_forms [CharP k 2] (hg : g ∈ forms k w e) (he : e ≠ 0) : g * g = 0 :=
  Λ.mul_self_eq_zero <| supported_mono (fun s (hs : degree w s = e) =>
    nonempty_iff_ne_empty.2 fun h => he (by rw [← hs, h]; rfl)) hg

theorem component_mul (hg : g ∈ forms k w e) (T : Set G) (u : Λ k V) :
    component w T (u * g) = component w (shift T e) u * g := by
  conv_lhs => rw [← part_add_part_compl {s | degree w s ∈ shift T e} u, add_mul, map_add]
  have others : part {s | degree w s ∈ shift T e}ᶜ u * g ∈ supported k {s | degree w s ∈ T}ᶜ :=
    mul_mem_piece (T := Tᶜ) (part_mem_supported {s | degree w s ∈ shift T e}ᶜ u) hg
  rw [part_eq_self (mul_mem_piece (part_mem_supported _ u) hg), part_eq_zero others, add_zero]

/-- Multipliers can be split according to the degrees of their products. -/
theorem exists_sum_components [Fintype V] (w : V → G) (δ : ι → G) (S : Finset ι) (T : Set G) :
    ∃ A : Finset G, (∀ d ∈ A, d ∈ T) ∧
      ∀ i ∈ S, ∀ u ∈ piece k w (shift T (δ i)), ∑ d ∈ A, component w (shift {d} (δ i)) u = u := by
  classical
  let A : Finset G := {d ∈ (univ ×ˢ S).image fun p : Finset V × ι => degree w p.1 + δ p.2 | d ∈ T}
  refine ⟨A, fun d hd => (mem_filter.1 hd).2, fun i hi u hu => ?_⟩
  rw [← LinearMap.sum_apply]
  refine map_eq_of_supported _ LinearMap.id hu fun s hs => ?_
  have hA : degree w s + δ i ∈ A := mem_filter.2 ⟨mem_image.2 ⟨(s, i), by simpa using hi, rfl⟩, hs⟩
  rw [LinearMap.sum_apply, sum_eq_single_of_mem _ hA]
  · exact part_monomial_of_mem rfl
  · exact fun d _ hd => part_monomial_of_notMem (Ne.symm hd)

/-! ## The ideal of a list -/

/-- The ideal generated by the members `S` of the list `f`. -/
def idealOf (f : ι → Λ k V) (S : Finset ι) : Ideal (Λ k V) := Ideal.span (f '' S)

variable {f : ι → Λ k V} {S S' : Finset ι} {I : Ideal (Λ k V)} {δ : ι → G}

theorem mem_idealOf {i : ι} (hi : i ∈ S) : f i ∈ idealOf f S := Ideal.subset_span ⟨i, hi, rfl⟩

theorem idealOf_le : idealOf f S ≤ I ↔ ∀ i ∈ S, f i ∈ I := Ideal.span_le.trans Set.image_subset_iff

@[simp] theorem idealOf_empty : idealOf f ∅ = ⊥ := by simp [idealOf]

@[simp] theorem idealOf_singleton (i : ι) : idealOf f {i} = Ideal.span {f i} := by simp [idealOf]

theorem idealOf_union [DecidableEq ι] : idealOf f (S ∪ S') = idealOf f S ⊔ idealOf f S' := by
  simp only [idealOf, coe_union, Set.image_union, Ideal.span_union]

theorem idealOf_insert [DecidableEq ι] (i : ι) : idealOf f (insert i S) = idealOf f S ⊔ Ideal.span {f i} := by
  rw [insert_eq, idealOf_union, idealOf_singleton, sup_comm]

theorem sum_mul_mem_idealOf (c : ι → Λ k V) : ∑ i ∈ S, c i * f i ∈ idealOf f S :=
  sum_mem fun _ hi => Ideal.mul_mem_left _ _ (mem_idealOf hi)

theorem mem_sup_idealOf : u ∈ I ⊔ idealOf f S ↔ ∃ c : ι → Λ k V, u - ∑ i ∈ S, c i * f i ∈ I := by
  refine ⟨fun h => ?_, fun ⟨c, hc⟩ => Submodule.mem_sup.2 ⟨_, hc, _, sum_mul_mem_idealOf c, sub_add_cancel _ _⟩⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (Λ k V)).1 hb
  exact ⟨c, by simpa using ha⟩

/-! ## Homogeneous ideals -/

section
variable [DecidableEq G]

theorem isHomogeneous_idealOf (hf : ∀ i, f i ∈ forms k w (δ i)) (S : Finset ι) :
    (idealOf f S).IsHomogeneous (forms k w) :=
  Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun i _ => ⟨_, hf i⟩)

theorem _root_.Ideal.IsHomogeneous.component_mem (hI : I.IsHomogeneous (forms k w)) (T : Set G) (hu : u ∈ I) :
    component w T u ∈ I := by
  classical
  rw [← DirectSum.sum_support_decompose (forms k w) u, map_sum]
  refine sum_mem fun d _ => ?_
  have form := (DirectSum.decompose (forms k w) u d).2
  by_cases hd : d ∈ T
  · rw [part_eq_self (piece_mono (Set.singleton_subset_iff.2 hd) form)]
    exact hI d hu
  · rw [part_eq_zero (A := {s | degree w s ∈ T}) (piece_mono (T' := Tᶜ) (Set.singleton_subset_iff.2 hd) form)]
    exact zero_mem _

/-- A combination of the forms can be written with multipliers of the right degrees. -/
theorem _root_.Ideal.IsHomogeneous.exists_multipliers (hI : I.IsHomogeneous (forms k w))
    (hf : ∀ i, f i ∈ forms k w (δ i)) (hu : u ∈ piece k w T) (mem : u ∈ I ⊔ idealOf f S) :
    ∃ c : ι → Λ k V, (∀ i, c i ∈ piece k w (shift T (δ i))) ∧ u - ∑ i ∈ S, c i * f i ∈ I := by
  obtain ⟨c, hc⟩ := mem_sup_idealOf.1 mem
  refine ⟨fun i => component w (shift T (δ i)) (c i), fun i => part_mem_supported _ _, ?_⟩
  have := hI.component_mem T hc
  rwa [map_sub, map_sum, part_eq_self hu, sum_congr rfl fun i _ => component_mul (hf i) T (c i)] at this

/-- The setting for regularity: a homogeneous ideal `I`, and a list of forms `f` of the nonzero degrees `δ`. -/
structure Graded (w : V → G) (δ : ι → G) (I : Ideal (Λ k V)) (f : ι → Λ k V) : Prop where
  ideal : I.IsHomogeneous (forms k w)
  form : ∀ i, f i ∈ forms k w (δ i)
  ne_zero : ∀ i, δ i ≠ 0

theorem Graded.sup_idealOf (h : Graded w δ I f) (S : Finset ι) : Graded w δ (I ⊔ idealOf f S) f :=
  { h with ideal := h.ideal.sup (isHomogeneous_idealOf h.form S) }

theorem Graded.mul_self [CharP k 2] (h : Graded w δ I f) (i : ι) : f i * f i = 0 :=
  mul_self_of_mem_forms (h.form i) (h.ne_zero i)

end

/-! ## Monomial ideals -/

variable (k) in
/-- The ideal generated by the monomials outside `Δ`. If `Δ` is closed under divisors, then `Δ` is a basis of the
quotient ring. -/
def outside (Δ : Set (Finset V)) : Ideal (Λ k V) := Ideal.span (monomial '' Δᶜ)

variable {Δ Δ' : Set (Finset V)}

theorem monomial_mem_outside {s : Finset V} (hs : s ∉ Δ) : monomial s ∈ outside k Δ := Ideal.subset_span ⟨s, hs, rfl⟩

theorem outside_le : outside k Δ ≤ I ↔ ∀ s ∉ Δ, monomial s ∈ I := Ideal.span_le.trans Set.image_subset_iff

theorem outside_anti (h : Δ ⊆ Δ') : outside k Δ' ≤ outside k Δ :=
  outside_le.2 fun _ hs => monomial_mem_outside fun hs' => hs (h hs')

@[simp] theorem outside_univ : outside k (Set.univ : Set (Finset V)) = ⊥ := by simp [outside]

theorem isHomogeneous_outside [DecidableEq G] (w : V → G) (Δ : Set (Finset V)) :
    (outside k Δ).IsHomogeneous (forms k w) :=
  Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun s _ => ⟨_, monomial_mem_forms w s⟩)

theorem mem_outside_iff_supported (hΔ : IsLowerSet Δ) : u ∈ outside k Δ ↔ u ∈ supported k Δᶜ := by
  classical
  refine ⟨fun hu => ?_, fun hu => Submodule.span_subset_span k _ _ hu⟩
  induction hu using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span hu
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul c u _ hu =>
    exact mul_mem_supported (mem_supported_univ c) hu fun s _ t ht _ h => ht (hΔ subset_union_right h)

theorem mem_outside (hΔ : IsLowerSet Δ) : u ∈ outside k Δ ↔ ∀ s ∈ Δ, coeff s u = 0 := by
  simp only [mem_outside_iff_supported hΔ, mem_supported, Set.mem_compl_iff, not_not]

end
end DegreeFalls
