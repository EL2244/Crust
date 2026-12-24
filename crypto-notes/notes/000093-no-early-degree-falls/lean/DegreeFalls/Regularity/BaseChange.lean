import DegreeFalls.Regularity.Syzygies

/-!
# Regularity does not depend on the field

A list of forms over `k` is regular over a larger field `K` if and only if it is regular over `k`. Both directions
follow by applying linear maps `K → k` to the coefficients.
-/

namespace DegreeFalls
noncomputable section
open Finset Λ

variable {k K V G ι : Type} [Field k] [Field K] [Algebra k K] [AddCommMonoid G] {A Δ : Set (Finset V)}

namespace Λ

variable (K) in
/-- An element over `k`, as an element over the larger field `K`. -/
def extend : Λ k V →+* Λ K V :=
  Ideal.quotientMap (squares K V) (MvPolynomial.map (algebraMap k K)) <|
    Ideal.span_le.2 (Set.range_subset_iff.2 fun v => Ideal.subset_span ⟨v, by simp⟩)

theorem extend_mk (p : MvPolynomial V k) : extend K (mk p) = mk (p.map (algebraMap k K)) := rfl

@[simp] theorem extend_var (v : V) : extend K (var v : Λ k V) = var v := by
  rw [← mk_X, extend_mk, MvPolynomial.map_X, mk_X]

@[simp] theorem extend_smul (c : k) (u : Λ k V) : extend K (c • u) = algebraMap k K c • extend K u := by
  obtain ⟨p, rfl⟩ := mk_surjective u
  rw [← map_smul, extend_mk, extend_mk, ← map_smul]
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

@[simp] theorem extend_monomial (s : Finset V) : extend K (monomial s : Λ k V) = monomial s := by
  simp [monomial, map_prod]

theorem coeff_extend (s : Finset V) (u : Λ k V) : coeff s (extend K u) = algebraMap k K (coeff s u) := by
  classical
  induction u using Λ.induction_on with
  | monomial t => rw [extend_monomial, coeff_monomial, coeff_monomial]; split_ifs <;> simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | smul c u hu => simp only [extend_smul, map_smul, hu, smul_eq_mul, map_mul]

theorem extend_mem_supported {u : Λ k V} (hu : u ∈ supported k A) : extend K u ∈ supported K A :=
  mem_supported.2 fun s hs => by rw [coeff_extend, mem_supported.1 hu s hs, map_zero]

variable [Fintype V] (ℓ : K →ₗ[k] k)

/-- Applies `ℓ` to every coefficient. -/
def project : Λ K V →+ Λ k V :=
  .mk' (fun u => ∑ s, ℓ (coeff s u) • monomial s) fun u v => by simp only [map_add, add_smul, sum_add_distrib]

theorem project_apply (u : Λ K V) : project ℓ u = ∑ s, ℓ (coeff s u) • monomial s := rfl

theorem coeff_project (s : Finset V) (u : Λ K V) : coeff s (project ℓ u) = ℓ (coeff s u) := by
  classical
  simp [project_apply, coeff_monomial]

theorem project_mem_supported {u : Λ K V} (hu : u ∈ supported K A) : project ℓ u ∈ supported k A :=
  mem_supported.2 fun s hs => by rw [coeff_project, mem_supported.1 hu s hs, map_zero]

theorem project_mul_extend (u : Λ K V) (v : Λ k V) : project ℓ (u * extend K v) = project ℓ u * v := by
  have scalar (c : K) (v : Λ k V) : project ℓ (c • extend K v) = ℓ c • v := Λ.ext fun s => by
    rw [coeff_project, (coeff s).map_smul c, (coeff s).map_smul (ℓ c), coeff_extend, smul_eq_mul c, mul_comm c,
      ← Algebra.smul_def, ℓ.map_smul]
    exact mul_comm _ _
  conv_lhs => rw [← sum_coeff_smul_monomial u, sum_mul, map_sum]
  rw [project_apply ℓ u, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, ← scalar, map_mul, extend_monomial]

end Λ

variable [Fintype V] {w : V → G} {δ : ι → G} {T : Set G} {f : ι → Λ k V} {S : Finset ι}

/-- A list over `k` is regular over `K` if and only if it is regular over `k`. -/
theorem regular_extend_iff (hΔ : IsLowerSet Δ) :
    Regular w δ T (outside K Δ) (fun i => extend K (f i)) S ↔ Regular w δ T (outside k Δ) f S := by
  classical
  have up (u : Λ k V) (hu : u ∈ outside k Δ) : extend K u ∈ outside K Δ :=
    (mem_outside_iff_supported hΔ).2 (extend_mem_supported ((mem_outside_iff_supported hΔ).1 hu))
  have down (ℓ : K →ₗ[k] k) (u : Λ K V) (hu : u ∈ outside K Δ) : project ℓ u ∈ outside k Δ :=
    (mem_outside_iff_supported hΔ).2 (project_mem_supported ℓ ((mem_outside_iff_supported hΔ).1 hu))
  constructor
  · intro reg
    obtain ⟨ℓ, hℓ⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
    refine reg.of_retract (extend K) (project ℓ) (Λ.ext fun s => ?_) (project_mul_extend ℓ) up (down ℓ)
      fun _ _ => extend_mem_supported
    rw [coeff_project, ← map_one (extend K : Λ k V →+* Λ K V), coeff_extend]
    exact LinearMap.congr_fun hℓ _
  · intro reg u hu syzygy
    -- Each coordinate of the syzygy, in a basis of `K`, is a syzygy over `k`.
    let b := Module.Basis.ofVectorSpace k K
    have each (j) : TrivialMod (outside K Δ) (fun i => extend K (f i)) S
        fun i => b j • extend K (project (b.coord j) (u i)) := by
      obtain ⟨U, symm, hU⟩ := reg (fun i => project (b.coord j) (u i)) (fun i hi => project_mem_supported _ (hu i hi))
        (by simpa only [map_sum, project_mul_extend] using down (b.coord j) _ syzygy)
      refine ⟨fun i l => b j • extend K (U i l), fun i l => by simp only [symm i l], fun i hi => ?_⟩
      simpa only [map_sub, map_sum, map_mul, smul_sub, smul_sum, smul_mul_assoc] using
        Submodule.smul_of_tower_mem _ (b j) (up _ (hU i hi))
    let J := (S ×ˢ univ).biUnion fun p : ι × Finset V => (b.repr (coeff p.2 (u p.1))).support
    refine (TrivialMod.sum (A := J) fun j _ => each j).congr fun i hi => (mem_outside hΔ).2 fun s _ => ?_
    have sub : (b.repr (coeff s (u i))).support ⊆ J := fun j hj => mem_biUnion.2 ⟨(i, s), by simpa using hi, hj⟩
    rw [map_sub, sub_eq_zero, Finset.sum_apply, map_sum]
    conv_lhs => rw [← b.linearCombination_repr (coeff s (u i)), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ sub (fun j a => a • b j) fun _ _ => zero_smul k _]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, coeff_extend, coeff_project, Algebra.smul_def]
    exact mul_comm _ _

theorem regular_extend_bot_iff : Regular w δ T ⊥ (fun i => extend K (f i)) S ↔ Regular w δ T ⊥ f S := by
  simpa only [outside_univ] using regular_extend_iff (K := K) (w := w) (δ := δ) (T := T) (f := f) (S := S)
    isLowerSet_univ

end
end DegreeFalls
