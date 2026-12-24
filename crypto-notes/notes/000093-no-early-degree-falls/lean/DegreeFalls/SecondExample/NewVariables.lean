import DegreeFalls.Regularity.Derivative
import DegreeFalls.SecondExample.Lists

/-!
# Old and new variables

Section 10 repeatedly adjoins a set `N` of new variables to a ring `C`. We keep one ring `Λ / I` that has all the
variables from the start. If `I` does not involve the new variables, then this ring is `C ⊗ Λ(N)` for
`C = Λ / (I + N)`. In place of the tensor product we use only that such an ideal is closed under the partial
derivatives with respect to the new variables.
-/

namespace DegreeFalls.SecondExample
noncomputable section
open Finset Λ

variable {k V G ι : Type} [Field k] [DecidableEq V] [AddCommMonoid G] {w : V → G} {T : Set G} {N : Finset V}
  {u F : Λ k V} {v : V}

/-! ## Elements of degree `0` and `1` in the new variables -/

variable (k) in
/-- The elements in which no new variable occurs. -/
def old (N : Finset V) : Subalgebra k (Λ k V) :=
  (supported k {s | Disjoint s N}).toSubalgebra (monomial_mem_supported (s := ∅) (disjoint_empty_left N))
    fun _ _ ha hb => mul_mem_supported ha hb fun _ hs _ ht _ => disjoint_union_left.2 ⟨hs, ht⟩

variable (k) in
/-- The elements that are linear in the new variables: the space `kN ⊗ C`. -/
def linearIn (N : Finset V) : Submodule k (Λ k V) := Submodule.span k {F | ∃ v ∈ N, ∃ a ∈ old k N, F = var v * a}

theorem var_mem_old (hv : v ∉ N) : var v ∈ old k N := by
  rw [← monomial_singleton]
  exact monomial_mem_supported (disjoint_singleton_left.2 hv)

theorem var_mul_mem_linearIn (hv : v ∈ N) (hu : u ∈ old k N) : var v * u ∈ linearIn k N :=
  Submodule.subset_span ⟨v, hv, u, hu, rfl⟩

omit [DecidableEq V] in
theorem monomial_mem_idealOf_var {s : Finset V} (meets : ¬ Disjoint s N) : (monomial s : Λ k V) ∈ idealOf var N := by
  obtain ⟨v, hs, hN⟩ := not_disjoint_iff.1 meets
  exact Ideal.prod_mem _ hs (mem_idealOf hN)

/-- Setting the new variables to zero. -/
theorem exists_old_part (N : Finset V) (hu : u ∈ piece k w T) :
    ∃ u₀ ∈ old k N, u₀ ∈ piece k w T ∧ u - u₀ ∈ idealOf var N := by
  refine ⟨part {s | Disjoint s N} u, part_mem_supported _ u,
    supported_mono Set.inter_subset_right (part_mem_supported_inter hu), ?_⟩
  rw [sub_eq_of_eq_add' (part_add_part_compl _ u).symm]
  exact map_mem_of_supported LinearMap.id (N := (idealOf var N).restrictScalars k) (part_mem_supported _ u)
    fun _ => monomial_mem_idealOf_var

variable [CharP k 2]

theorem pderiv_eq_zero (hu : u ∈ old k N) (hv : v ∈ N) : pderiv v u = 0 :=
  map_eq_of_supported (pderiv v).toLinearMap 0 hu fun s (hs : Disjoint s N) =>
    (pderiv_monomial v s).trans (ite_eq_right (disjoint_right.1 hs hv))

theorem pderiv_mul_old (a : Λ k V) (hu : u ∈ old k N) (hv : v ∈ N) : pderiv v (a * u) = pderiv v a * u := by
  rw [pderiv_mul, pderiv_eq_zero hu hv, mul_zero, add_zero]

theorem pderiv_mem_old (hF : F ∈ linearIn k N) (hv : v ∈ N) : pderiv v F ∈ old k N := by
  refine (Submodule.span_le (p := (supported k {s | Disjoint s N}).comap (pderiv v).toLinearMap)).2 ?_ hF
  rintro _ ⟨v', -, a, ha, rfl⟩
  change pderiv v (var v' * a) ∈ old k N
  rw [pderiv_mul_old _ ha hv, pderiv_var]
  split_ifs
  exacts [mul_mem (one_mem _) ha, mul_mem (zero_mem _) ha]

/-- Euler's identity. -/
theorem sum_pderiv_mul_var (hF : F ∈ linearIn k N) : ∑ v ∈ N, pderiv v F * var v = F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨v', hv', a, ha, rfl⟩ := hF
    rw [sum_congr rfl fun v hv => by rw [pderiv_mul_old _ ha hv, pderiv_var]]
    simp [hv', mul_comm a]
  | zero => simp
  | add F F' _ _ h h' => simp only [map_add, add_mul, sum_add_distrib, h, h']
  | smul c F _ h => simp only [Derivation.map_smul, smul_mul_assoc, ← smul_sum, h]

/-! ## Ideals that do not involve the new variables -/

/-- The ideal does not involve the new variables. -/
def IsOld (N : Finset V) (I : Ideal (Λ k V)) : Prop := ∀ v ∈ N, ∀ u ∈ I, pderiv v u ∈ I

variable {I J : Ideal (Λ k V)} {f : ι → Λ k V} {S : Finset ι} {δ : ι → G}

omit [DecidableEq V] in
theorem IsOld.sup (hI : IsOld N I) (hJ : IsOld N J) : IsOld N (I ⊔ J) := fun v hv u hu => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (hI v hv a ha)) (Ideal.mem_sup_right (hJ v hv b hb))

theorem isOld_idealOf (h : ∀ i ∈ S, f i ∈ old k N) : IsOld N (idealOf f S) := fun _ hv _ =>
  derivation_mem_span _ (Set.forall_mem_image.2 fun i hi => by simp [pderiv_eq_zero (h i hi) hv])

/-- Whether a monomial belongs to `Δ` does not depend on its containing `v`. This holds for the unmarked variables. -/
def Unrestricted (Δ : Set (Finset V)) (v : V) : Prop := ∀ s ∈ Δ, insert v s ∈ Δ

theorem isOld_outside {Δ : Set (Finset V)} (h : ∀ v ∈ N, Unrestricted Δ v) : IsOld N (outside k Δ) := by
  refine fun v hv _ => derivation_mem_span _ (Set.forall_mem_image.2 fun s hs => ?_)
  rw [pderiv_monomial]
  split_ifs with mem
  · exact monomial_mem_outside fun hΔ => hs (insert_erase mem ▸ h v hv _ hΔ)
  · exact zero_mem _

/-- Taylor's formula: elements that vanish at `N = 0`, with all their derivatives, are zero. -/
theorem IsOld.subset_of_closed (hI : IsOld N I) {A : Set (Λ k V)} (closed : ∀ v ∈ N, ∀ u ∈ A, pderiv v u ∈ A)
    (vanish : ∀ u ∈ A, u ∈ I ⊔ idealOf var N) : ∀ u ∈ A, u ∈ I := by
  induction N using Finset.induction_on with
  | empty => simpa using vanish
  | insert v N hv ih =>
    refine ih (fun v' h => hI v' (mem_insert_of_mem h)) (fun v' h => closed v' (mem_insert_of_mem h)) fun u hu => ?_
    have hJ : IsOld {v} (I ⊔ idealOf var N) :=
      IsOld.sup (fun v' h => hI v' (mem_singleton.1 h ▸ mem_insert_self v N))
        (isOld_idealOf fun v' h => var_mem_old fun e => hv (mem_singleton.1 e ▸ h))
    have times (u) (hu : u ∈ A) : u * var v ∈ I ⊔ idealOf var N := by
      have := vanish u hu
      rw [idealOf_insert, ← sup_assoc] at this
      simpa using sup_span_le_colon (var_mul_self v) this
    simpa [pderiv_var, mul_comm] using
      sub_mem (hJ v (mem_singleton_self v) _ (times u hu)) (times _ (closed v (mem_insert_self v N) u hu))

/-- The ring `C` is a subring of `Λ / I`. -/
theorem IsOld.mem_of_old (hI : IsOld N I) (hu : u ∈ old k N) (mem : u ∈ I ⊔ idealOf var N) : u ∈ I := by
  refine hI.subset_of_closed (A := {u | u ∈ old k N ∧ u ∈ I ⊔ idealOf var N}) (fun v hv u hu => ?_) (fun _ h => h.2) u
    ⟨hu, mem⟩
  rw [pderiv_eq_zero hu.1 hv]
  exact ⟨zero_mem _, zero_mem _⟩

/-- Old forms that are regular on `Λ / I` are regular on `C`. -/
theorem IsOld.regular_mod (hI : IsOld N I) (hf : ∀ i, f i ∈ old k N) (reg : Regular w δ T I f S) :
    Regular w δ T (I ⊔ idealOf var N) f S := by
  intro u hu syzygy
  choose! u₀ hold deg near using fun i hi => exists_old_part N (hu i hi)
  have mem : ∑ i ∈ S, u₀ i * f i ∈ I ⊔ idealOf var N := by
    simpa [sub_mul] using
      sub_mem syzygy (Ideal.mem_sup_right (sum_mem fun i hi => Ideal.mul_mem_right (f i) _ (near i hi)))
  obtain ⟨U, symm, hU⟩ := reg u₀ deg (hI.mem_of_old (sum_mem fun i hi => mul_mem (hold i hi) (hf i)) mem)
  exact TrivialMod.congr (u := u₀) ⟨U, symm, fun i hi => Ideal.mem_sup_left (hU i hi)⟩
    fun i hi => Ideal.mem_sup_right (near i hi)

/-- Distinct new variables are a regular list. -/
theorem IsOld.regular_var [DecidableEq G] [PartialOrder G] [CanonicallyOrderedAdd G] (hI : IsOld N I)
    (hT : IsLowerSet T) {x : ι → V} (injective : Function.Injective x) (new : ∀ i, x i ∈ N)
    (h : Graded w δ I fun i => var (x i)) (S : Finset ι) : Regular w δ T I (fun i => var (x i)) S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact regular_empty
  | insert j S hj ih =>
    refine (regular_insert h hT hj).2 ⟨ih, fun u _ mem => ?_⟩
    have hJ : IsOld {x j} (I ⊔ idealOf (fun i => var (x i)) S) :=
      IsOld.sup (fun v hv => hI v (mem_singleton.1 hv ▸ new j))
        (isOld_idealOf fun i hi => var_mem_old fun e => hj (injective (mem_singleton.1 e) ▸ hi))
    have := hJ _ (mem_singleton_self _) _ mem
    rw [pderiv_mul, pderiv_var, ite_eq_left rfl, mul_one] at this
    exact (Ideal.add_mem_iff_right _ (Ideal.mem_sup_right (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩))).1
      (Ideal.mem_sup_left this)

end
end DegreeFalls.SecondExample
