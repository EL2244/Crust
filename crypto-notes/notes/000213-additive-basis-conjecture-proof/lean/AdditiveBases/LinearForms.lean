import AdditiveBases.Statements
import AdditiveBases.Levels
import AdditiveBases.LinearForms.Contraction
/-!
# 6. Products of linear forms

The levels are chosen as in Section 5, with "the subproducts span" in place of "the subset sums cover". The levels above the
gap contain a nonzero product of full length, whose subproducts span a quotient of the truncated algebra (Lemma 6.2). Going
down, each level makes the subproducts span a larger quotient. In the end they span the whole algebra, so one of them
involves the top monomial.

The paper's induction picks out a product of full length at every level. Here only the spanning is carried along, and the product
is picked once, at the end.
-/
namespace AdditiveBases
open Finset Module MvPolynomial
variable {E F : Type*} [Field F] {n q : ℕ} {v : E → Fin n → F} {A A' : Set (Fin n → F)} {T T' : Finset E}

variable (q v A T) in
/-- The products over the subsets of `T` span the truncated algebra modulo the forms in `A`. -/
def SubproductsSpan : Prop := Submodule.span F (formProduct v '' {U | U ⊆ T}) ⊔ (relations q A).restrictScalars F = ⊤

theorem subproductsSpan_iff : SubproductsSpan q v A T ↔
    ∀ θ, relations q A ≤ annihilator θ → (∀ U ⊆ T, θ (formProduct v U) = 0) → θ = 0 := by
  constructor
  · intro spans θ hθ vanishes
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← spans]
    exact sup_le (Submodule.span_le.2 (Set.image_subset_iff.2 vanishes)) (le_annihilator.1 hθ)
  · refine fun h => by_contra fun proper => ?_
    obtain ⟨θ, nonzero, kills⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 proper)
    exact nonzero (h θ (le_annihilator.2 fun g hg => kills (Submodule.mem_sup_right hg))
      fun U hU => kills (Submodule.mem_sup_left (Submodule.subset_span ⟨U, hU, rfl⟩)))

theorem SubproductsSpan.mono (spans : SubproductsSpan q v A T) (le : T ⊆ T') : SubproductsSpan q v A T' :=
  subproductsSpan_iff.2 fun θ hθ vanishes => subproductsSpan_iff.1 spans θ hθ fun U hU => vanishes U (hU.trans le)

variable {p k : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **Lemma 6.2**, in the quotient by any forms `A`. The subproducts of a nonzero product of full length span the algebra. -/
theorem subproductsSpan_of_full_length (nonzero : formProduct v T ∉ relations (p ^ k) A)
    (full : (p ^ k - 1) * codim (Submodule.span F A) ≤ #T) : SubproductsSpan (p ^ k) v A T := by
  have stuck (a : Fin n → F) (_ : a ∈ Set.univ) : linearForm a * formProduct v T ∈ relations (p ^ k) A :=
    mem_relations_of_long (by omega) ((isHomogeneous_linearForm a).mul (isHomogeneous_formProduct v T))
  refine subproductsSpan_iff.2 fun θ hθ vanishes => LinearMap.ext fun f => ?_
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial α c =>
    -- A monomial is a product of linear forms.
    rw [monomial_eq, C_mul', map_smul, apply_eq_zero_of_stuck nonzero stuck hθ vanishes, smul_zero, LinearMap.zero_apply]
    refine prod_mem fun i _ => pow_mem (Submonoid.subset_closure ?_) _
    exact ⟨_, Set.mem_univ _, linearForm_single i⟩

variable [DecidableEq E]

/-- Steps 2 and 3: a product that is stuck supplies the directions in `A'`. If the subproducts of `T'` span modulo `A'`, then
with its help they span modulo `A`. -/
theorem SubproductsSpan.descend (spans : SubproductsSpan (p ^ k) v A' T') (disjoint : Disjoint T' T)
    (nonzero : formProduct v T ∉ relations (p ^ k) A)
    (stuck : ∀ a ∈ A', linearForm a * formProduct v T ∈ relations (p ^ k) A) : SubproductsSpan (p ^ k) v A (T' ∪ T) := by
  refine subproductsSpan_iff.2 fun θ hθ vanishes => by_contra fun ne => ?_
  -- Twist `θ` by members of `A'` for as long as it stays nonzero. The result is a functional modulo `A'`.
  obtain ⟨m, ⟨hm, survives⟩, last⟩ :=
    exists_stuck (fun m => m ∈ Submonoid.closure (linearForm '' A') ∧ m ∉ annihilator θ)
      (M := homogeneousSubmodule _ F 1) (fun a : A' => isHomogeneous_linearForm a.1)
      ⟨one_mem _, by rwa [← twist_eq_zero, twist_one]⟩ fun m long h =>
        h.2 ((mul_one m).symm ▸ hθ (mem_relations_of_long (Nat.lt_succ_self _) ((homogeneousSubmodule_one_pow _ _).le long)))
  have descends : relations (p ^ k) A' ≤ annihilator (twist m θ) := by
    refine relations_le.2 ⟨fun a ha f => ?_, fun i => annihilator_le_twist (hθ (X_pow_mem_relations i))⟩
    rw [twist_apply, mul_left_comm, ← mul_assoc]
    exact not_and_not_right.1 (last ⟨a, ha⟩) (mul_mem (Submonoid.subset_closure ⟨a, ha, rfl⟩) hm) f
  -- It vanishes on the subproducts of `T'`, because `m` is a combination of subproducts of `T`.
  refine survives (twist_eq_zero.1 (subproductsSpan_iff.1 spans _ descends fun U' hU' => ?_))
  rw [twist_apply, mul_comm, ← twist_apply]
  refine apply_eq_zero_of_stuck nonzero stuck (hθ.trans annihilator_le_twist) (fun U hU => ?_) hm
  rw [twist_apply, formProduct, formProduct, ← prod_union (disjoint.mono hU' hU)]
  exact vanishes _ (union_subset_union hU' hU)

/-- Step 1: Lemma 4.1 applies. -/
theorem isIndependence_formProduct (v : E → Fin n → F) :
    IsIndependence fun S T : Finset E => formProduct v T ∉ relations (p ^ k) (v '' S) where
  empty _ := one_notMem_relations (pow_ne_zero k hp.out.ne_zero)
  hereditary h hS hT zero :=
    h (Ideal.mem_of_dvd _ (prod_dvd_prod_of_subset _ _ _ hT) (relations_mono (Set.image_mono hS) zero))
  union {S T T'} disjoint h h' := by
    rw [formProduct, prod_union disjoint]
    exact formProduct_mul_notMem (Set.image_mono subset_union_left) (fun e he => ⟨e, mem_union_right S he, rfl⟩) h h'

variable [Fintype E]

/-- Under the hypothesis of Theorem 6.1, the subproducts span the whole truncated algebra. -/
theorem subproductsSpan_univ
    (many : ∀ W : Submodule F (Fin n → F), W ≠ ⊤ → 2 * (p ^ k - 1) * codim W - 1 ≤ outside W (univ.val.map v)) :
    SubproductsSpan (p ^ k) v ∅ univ := by
  obtain ⟨lev, t, rest⟩ := choose_levels (isIndependence_formProduct (p := p) (k := k) v)
  suffices claim : ∀ j ≤ t, SubproductsSpan (p ^ k) v (v '' below lev j) (below lev (j + 1))ᶜ by
    simpa using (claim 0 t.zero_le).mono (subset_univ _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    -- One of the two products above the gap has full length.
    let W := Submodule.span F (v '' below lev t)
    have count : 2 * ((p ^ k - 1) * codim W) - 1 ≤ #(below lev t)ᶜ := by
      by_cases all : W = ⊤
      · simp [all, codim_top]
      · exact mul_assoc 2 _ (codim W) ▸
          (many W all).trans (outside_le_card_compl fun e he => Submodule.subset_span ⟨e, he, rfl⟩)
    obtain ⟨R, hR, full, nonzero⟩ := exists_large_half (P := fun R => formProduct v R ∉ _) rest.above count
    exact (subproductsSpan_of_full_length nonzero full).mono (rest.gap ▸ hR)
  | of_succ j hj ih =>
    refine (ih.descend (disjoint_left.2 fun e => by simp; omega) (rest.rule j) ?_).mono fun e => by simp; omega
    rintro _ ⟨e, he, rfl⟩
    have := not_not.1 (rest.stuck j hj e he)
    rwa [formProduct, prod_insert (mt mem_level.1 (mem_below.1 he).ne)] at this

/-- Theorem 6.1, for a family. -/
theorem exists_full_product (hq : q = p ^ k)
    (many : ∀ W : Submodule F (Fin n → F), W ≠ ⊤ → 2 * (q - 1) * codim W - 1 ≤ outside W (univ.val.map v)) :
    ∃ U, #U = (q - 1) * n ∧ (formProduct v U).coeff (allExponents n (q - 1)) ≠ 0 := by
  have spans : SubproductsSpan q v ∅ univ := by subst hq; exact subproductsSpan_univ many
  have pos : 0 < q := hq ▸ Nat.pow_pos hp.out.pos
  -- The top coefficient is a nonzero functional on the truncated algebra, so it is nonzero on some subproduct.
  let top := lcoeff F (allExponents n (q - 1))
  have descends : relations q ∅ ≤ annihilator top := relations_le.2 ⟨by simp, fun i f => by
    rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right fun le => by have := le i; simp at this; omega]⟩
  obtain ⟨U, nonzero⟩ : ∃ U, top (formProduct v U) ≠ 0 := by
    by_contra! none
    have zero := subproductsSpan_iff.1 spans top descends fun U _ => none U
    simpa [top] using LinearMap.congr_fun zero (monomial (allExponents n (q - 1)) 1)
  refine ⟨U, ?_, nonzero⟩
  rw [← degree_allExponents, not_imp_comm.1 (isHomogeneous_formProduct v U).coeff_eq_zero nonzero]

/-- **Theorem 6.1.** -/
theorem products_of_linear_forms : ProductsOfLinearForms := by
  intro F _ p k q n _ hp hq B many
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, v, rfl⟩ := exists_family B
  obtain ⟨U, size, nonzero⟩ := exists_full_product hq many
  exact ⟨U.val.map v, Multiset.map_le_map (val_le_iff.2 (subset_univ U)), by rwa [Multiset.card_map],
    by rwa [Multiset.map_map]⟩

theorem bases_contain_full_product : BasesContainFullProduct := fun F _ p k q n _ hp hq b =>
  products_of_linear_forms F p k q n hp hq (pool b) fun W _ =>
    (Nat.sub_le _ 1).trans (pool_eq_map b ▸ mul_codim_le_outside (fun i => (b i).span_eq) W)

end AdditiveBases
