import DegreeFalls.Definitions

/-!
# The ring of top terms

The monomials are a basis of `Λ k V`, and two of them multiply to zero if they share a variable. In characteristic `2`
this is the exterior algebra: every element without a constant term has square zero.
-/

namespace DegreeFalls.Λ
noncomputable section
open Finset

variable {k V W : Type} [CommRing k] {A B C : Set (Finset V)} {u v : Λ k V} {s t : Finset V}

/-! ## Substitution -/

/-- The class of a polynomial. -/
def mk : MvPolynomial V k →ₐ[k] Λ k V := Ideal.Quotient.mkₐ k (squares k V)

theorem mk_surjective : Function.Surjective (mk : MvPolynomial V k → Λ k V) := Ideal.Quotient.mk_surjective

theorem mk_X (v : V) : mk (MvPolynomial.X v) = (var v : Λ k V) := rfl

theorem mk_eq_zero {p : MvPolynomial V k} : mk p = 0 ↔ p ∈ squares k V := Ideal.Quotient.eq_zero_iff_mem

@[simp] theorem var_mul_self (v : V) : (var v * var v : Λ k V) = 0 := by
  rw [← mk_X, ← map_mul, mk_eq_zero, ← sq]
  exact Ideal.subset_span ⟨v, rfl⟩

/-- Substitutes elements of square zero for the variables. -/
def lift {R : Type} [CommRing R] [Algebra k R] (x : V → R) (hx : ∀ v, x v * x v = 0) : Λ k V →ₐ[k] R :=
  Ideal.Quotient.liftₐ (squares k V) (MvPolynomial.aeval x) <|
    show squares k V ≤ RingHom.ker (MvPolynomial.aeval x) from
      Ideal.span_le.2 (Set.range_subset_iff.2 fun v => by simp [sq, hx])

@[simp] theorem lift_var {R : Type} [CommRing R] [Algebra k R] (x : V → R) (hx : ∀ v, x v * x v = 0) (v : V) :
    lift x hx (var v : Λ k V) = x v :=
  MvPolynomial.aeval_X (R := k) x v

theorem algHom_ext {R : Type} [CommRing R] [Algebra k R] {φ ψ : Λ k V →ₐ[k] R} (h : ∀ v, φ (var v) = ψ (var v)) :
    φ = ψ :=
  (AlgHom.cancel_right mk_surjective).1 (MvPolynomial.algHom_ext h)

/-- Renames the variables. -/
def rename (φ : V → W) : Λ k V →ₐ[k] Λ k W := lift (fun v => var (φ v)) fun _ => var_mul_self _

@[simp] theorem rename_var (φ : V → W) (v : V) : rename φ (var v : Λ k V) = var (φ v) := lift_var _ _ _

/-! ## Monomials -/

@[simp] theorem monomial_empty : (monomial ∅ : Λ k V) = 1 := prod_empty

@[simp] theorem monomial_singleton (v : V) : (monomial {v} : Λ k V) = var v := prod_singleton _ _

theorem monomial_pair [DecidableEq V] {v v' : V} (h : v ≠ v') : (monomial {v, v'} : Λ k V) = var v * var v' :=
  prod_pair h

theorem monomial_union [DecidableEq V] (h : Disjoint s t) : (monomial (s ∪ t) : Λ k V) = monomial s * monomial t :=
  prod_union h

theorem monomial_mul_eq_zero (h : ¬ Disjoint s t) : (monomial s * monomial t : Λ k V) = 0 := by
  classical
  obtain ⟨v, hs, ht⟩ := not_disjoint_iff.1 h
  rw [monomial, monomial, ← mul_prod_erase _ _ hs, ← mul_prod_erase _ _ ht, mul_mul_mul_comm, var_mul_self, zero_mul]

/-! ## Combinations of given monomials -/

theorem monomial_mem_supported (h : s ∈ A) : monomial s ∈ supported k A := Submodule.subset_span ⟨s, h, rfl⟩

theorem supported_mono (h : A ⊆ B) : supported k A ≤ supported k B := Submodule.span_mono (Set.image_mono h)

@[elab_as_elim]
theorem supported_induction {motive : Λ k V → Prop} (hu : u ∈ supported k A)
    (monomial : ∀ s ∈ A, motive (monomial s)) (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u + v)) (smul : ∀ (c : k) u, motive u → motive (c • u)) :
    motive u := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨s, hs, rfl⟩ := hu; exact monomial s hs
  | zero => exact zero
  | add u v _ _ hu hv => exact add u v hu hv
  | smul c u _ hu => exact smul c u hu

/-- A linear map takes a combination of monomials into any subspace that contains the images of these monomials. -/
theorem map_mem_of_supported {E : Type} [AddCommGroup E] [Module k E] (φ : Λ k V →ₗ[k] E) {N : Submodule k E}
    (hu : u ∈ supported k A) (h : ∀ s ∈ A, φ (monomial s) ∈ N) : φ u ∈ N :=
  (Submodule.span_le (p := N.comap φ)).2 (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) hu

theorem map_eq_of_supported {E : Type} [AddCommGroup E] [Module k E] (φ ψ : Λ k V →ₗ[k] E)
    (hu : u ∈ supported k A) (h : ∀ s ∈ A, φ (monomial s) = ψ (monomial s)) : φ u = ψ u :=
  LinearMap.eqOn_span (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) hu

theorem mul_mem_supported [DecidableEq V] (hu : u ∈ supported k A) (hv : v ∈ supported k B)
    (h : ∀ s ∈ A, ∀ t ∈ B, Disjoint s t → s ∪ t ∈ C) : u * v ∈ supported k C := by
  refine map_mem_of_supported (LinearMap.mulRight k v) hu fun s hs => ?_
  refine map_mem_of_supported (LinearMap.mulLeft k (monomial s)) hv fun t ht => ?_
  change monomial s * monomial t ∈ _
  by_cases hst : Disjoint s t
  · rw [← monomial_union hst]
    exact monomial_mem_supported (h s hs t ht hst)
  · rw [monomial_mul_eq_zero hst]
    exact zero_mem _

/-! ## The monomials are a basis -/

theorem mem_supported_univ (u : Λ k V) : u ∈ supported k Set.univ := by
  classical
  obtain ⟨p, rfl⟩ := mk_surjective u
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← monomial_empty]
    exact Submodule.smul_mem _ _ (monomial_mem_supported trivial)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, mk_X, ← monomial_singleton]
    exact mul_mem_supported hp (monomial_mem_supported (Set.mem_univ _)) fun _ _ _ _ _ => trivial

/-- A multiple of squares has no term in which all exponents are at most `1`. -/
private theorem coeff_eq_zero_of_mem_squares {p : MvPolynomial V k} (hp : p ∈ squares k V) {e : V →₀ ℕ}
    (he : ∀ v, e v ≤ 1) : p.coeff e = 0 := by
  simp only [squares, MvPolynomial.X_pow_eq_monomial] at hp
  rw [Set.range_comp' (MvPolynomial.monomial · (1 : k)), MvPolynomial.mem_ideal_span_monomial_image] at hp
  by_contra nonzero
  obtain ⟨_, ⟨v, rfl⟩, le⟩ := hp e (MvPolynomial.mem_support_iff.2 nonzero)
  simpa using (le v).trans (he v)

theorem linearIndependent_monomial : LinearIndependent k (monomial : Finset V → Λ k V) := by
  classical
  let e (s : Finset V) : V →₀ ℕ := ∑ v ∈ s, Finsupp.single v 1
  have e_apply (s : Finset V) (v : V) : e s v = if v ∈ s then 1 else 0 := by
    simp [e, Finsupp.single_apply]
  have e_inj (s t : Finset V) : e s = e t ↔ s = t := by
    refine ⟨fun h => Finset.ext fun v => ?_, congrArg e⟩
    have := e_apply s v
    rw [h, e_apply] at this
    split_ifs at this <;> tauto
  have mk_e (s : Finset V) : mk (MvPolynomial.monomial (e s) (1 : k)) = monomial s := by
    rw [MvPolynomial.monomial_sum_one, map_prod]
    rfl
  refine linearIndependent_iff'.2 fun S c hc s hs => ?_
  have : ∑ t ∈ S, c t • MvPolynomial.monomial (e t) (1 : k) ∈ squares k V := by
    rw [← mk_eq_zero, map_sum, ← hc]
    exact sum_congr rfl fun t _ => by rw [map_smul, mk_e]
  have := coeff_eq_zero_of_mem_squares this (e := e s) fun v => by rw [e_apply]; split_ifs <;> omega
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, e_inj, hs] using this

/-- The basis of monomials. -/
def basis : Module.Basis (Finset V) k (Λ k V) :=
  .mk linearIndependent_monomial fun u _ => by simpa [supported] using mem_supported_univ u

@[simp] theorem coe_basis : ⇑(basis : Module.Basis (Finset V) k (Λ k V)) = monomial := Module.Basis.coe_mk _ _

instance [Fintype V] : Module.Finite k (Λ k V) := Module.Finite.of_basis basis

@[elab_as_elim]
theorem induction_on {motive : Λ k V → Prop} (u : Λ k V) (monomial : ∀ s, motive (monomial s))
    (add : ∀ u v, motive u → motive v → motive (u + v)) (smul : ∀ (c : k) u, motive u → motive (c • u)) :
    motive u :=
  supported_induction (mem_supported_univ u) (fun s _ => monomial s) (by simpa using smul 0 _ (monomial ∅)) add smul

/-! ## Coefficients -/

/-- The coefficient of the monomial `s`. -/
def coeff (s : Finset V) : Λ k V →ₗ[k] k := basis.coord s

theorem coeff_monomial [DecidableEq V] (s t : Finset V) : coeff s (monomial t : Λ k V) = if t = s then 1 else 0 := by
  rw [← coe_basis]
  exact basis.repr_self_apply t s

@[ext] theorem ext (h : ∀ s, coeff s u = coeff s v) : u = v := basis.ext_elem_iff.2 h

theorem sum_coeff_smul_monomial [Fintype V] (u : Λ k V) : ∑ s, coeff s u • monomial s = u := by
  rw [← coe_basis]
  exact basis.sum_repr u

theorem mem_supported : u ∈ supported k A ↔ ∀ s ∉ A, coeff s u = 0 := by
  rw [supported, ← coe_basis, basis.mem_span_image]
  exact ⟨fun h s hs => by_contra fun hc => hs (h (Finsupp.mem_support_iff.2 hc)),
    fun h s hs => by_contra fun hc => Finsupp.mem_support_iff.1 hs (h s hc)⟩

open Classical in
/-- The terms whose monomials are in `A`. -/
def part (A : Set (Finset V)) : Λ k V →ₗ[k] Λ k V := basis.constr k fun s => if s ∈ A then monomial s else 0

theorem part_monomial_of_mem (h : s ∈ A) : part A (monomial s : Λ k V) = monomial s := by
  conv_lhs => rw [← coe_basis, part, Module.Basis.constr_basis]
  exact ite_eq_left h

theorem part_monomial_of_notMem (h : s ∉ A) : part A (monomial s : Λ k V) = 0 := by
  conv_lhs => rw [← coe_basis, part, Module.Basis.constr_basis]
  exact ite_eq_right h

theorem part_eq_self (hu : u ∈ supported k A) : part A u = u :=
  map_eq_of_supported _ LinearMap.id hu fun _ hs => part_monomial_of_mem hs

theorem part_eq_zero (hu : u ∈ supported k Aᶜ) : part A u = 0 :=
  map_eq_of_supported _ 0 hu fun _ hs => part_monomial_of_notMem hs

theorem part_mem_supported_inter (hu : u ∈ supported k B) : part A u ∈ supported k (A ∩ B) := by
  refine map_mem_of_supported _ hu fun s hs => ?_
  by_cases h : s ∈ A
  · rw [part_monomial_of_mem h]
    exact monomial_mem_supported ⟨h, hs⟩
  · rw [part_monomial_of_notMem h]
    exact zero_mem _

theorem part_mem_supported (A : Set (Finset V)) (u : Λ k V) : part A u ∈ supported k A :=
  supported_mono Set.inter_subset_left (part_mem_supported_inter (mem_supported_univ u))

theorem part_add_part_compl (A : Set (Finset V)) (u : Λ k V) : part A u + part Aᶜ u = u := by
  refine map_eq_of_supported (part A + part Aᶜ) LinearMap.id (mem_supported_univ u) fun s _ => ?_
  by_cases h : s ∈ A
  · simp [part_monomial_of_mem h, part_monomial_of_notMem (A := Aᶜ) (not_not.2 h)]
  · simp [part_monomial_of_notMem h, part_monomial_of_mem (A := Aᶜ) h]

/-! ## Characteristic two -/

variable [CharP k 2]

instance : CharP (Λ k V) 2 := by
  classical
  refine charP_of_injective_algebraMap (R := k) (fun a b h => ?_) 2
  have := congrArg (coeff ∅) h
  simp only [Algebra.algebraMap_eq_smul_one, ← monomial_empty, map_smul, coeff_monomial] at this
  simpa using this

theorem mul_self_eq_zero (hu : u ∈ supported k {s | s.Nonempty}) : u * u = 0 := by
  refine supported_induction hu (fun s ⟨v, hv⟩ => monomial_mul_eq_zero (not_disjoint_iff.2 ⟨v, hv, hv⟩))
    (mul_zero _) (fun u v hu hv => ?_) fun c u hu => ?_
  · linear_combination hu + hv + CharTwo.add_self_eq_zero (u * v)
  · rw [smul_mul_assoc, mul_smul_comm, hu, smul_zero, smul_zero]

end
end DegreeFalls.Λ
