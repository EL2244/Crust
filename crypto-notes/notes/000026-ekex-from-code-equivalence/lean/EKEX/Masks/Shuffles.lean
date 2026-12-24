import EKEX.Hiding
import Shared.Algebra.Codes.Equivalence
import Shared.Probability.Uniform

/-! # Permutations that fix marked coordinates, and changes of sign -/

noncomputable section
namespace EKEX.Masks
open LinearCode (mem_restrict_perm)
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {A S : Finset I} {π σ : Equiv.Perm I} {U : Code p I} {a : I}

theorem mem_fixingSubgroup : π ∈ fixingSubgroup (Equiv.Perm I) (A : Set I) ↔ ∀ i ∈ A, π i = i := mem_fixingSubgroup_iff _

theorem shuffle_eq_law (A : Finset I) : shuffle A = law fun π : fixingSubgroup (Equiv.Perm I) (A : Set I) => π.1 := by
  simp only [shuffle, ← mem_fixingSubgroup]
  rw [uniformOn, ite_eq_left ⟨1, one_mem _⟩, unif_cond_eq_law]

theorem fixes_of_mem (h : π ∈ (shuffle A).support) : ∀ i ∈ A, π i = i := by
  rw [shuffle_eq_law, mem_support_law] at h
  obtain ⟨σ, rfl⟩ := h
  exact mem_fixingSubgroup.1 σ.2

theorem apply_notMem (h : ∀ i ∈ A, π i = i) (ha : a ∉ A) : π a ∉ A := fun m => ha (π.injective (h _ m) ▸ m)

theorem inv_fixes (h : ∀ i ∈ A, π i = i) : ∀ i ∈ A, π⁻¹ i = i := fun i hi => π.symm_apply_eq.2 (h i hi).symm

theorem swap_fixes {b : I} (ha : a ∉ A) (hb : b ∉ A) : ∀ i ∈ A, Equiv.swap a b i = i :=
  fun _ hi => Equiv.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hi)) fun e => hb (e ▸ hi)

theorem ex_shuffle_left (h : ∀ i ∈ A, σ i = i) (φ : Equiv.Perm I → ℝ) :
    ((shuffle A).ex fun π => φ (σ * π)) = (shuffle A).ex φ := by
  rw [shuffle_eq_law, ex_law, ex_law]
  exact ex_unif_comp (law_mul_left (Subtype.mk σ (mem_fixingSubgroup.2 h))) fun π => φ π.1

theorem ex_shuffle_right (h : ∀ i ∈ A, σ i = i) (φ : Equiv.Perm I → ℝ) :
    ((shuffle A).ex fun π => φ (π * σ)) = (shuffle A).ex φ := by
  rw [shuffle_eq_law, ex_law, ex_law]
  exact ex_unif_comp (law_mul_right (Subtype.mk σ (mem_fixingSubgroup.2 h))) fun π => φ π.1

theorem ex_shuffle_inv_mul (h : ∀ i ∈ A, σ i = i) (φ : Equiv.Perm I → ℝ) :
    ((shuffle A).ex fun π => φ (π⁻¹ * σ)) = (shuffle A).ex φ := by
  rw [shuffle_eq_law, ex_law, ex_law]
  exact (ex_unif_comp (law_inv (Ω := fixingSubgroup (Equiv.Perm I) (A : Set I))) fun π => φ (π.1 * σ)).trans
    (ex_unif_comp (law_mul_right (Subtype.mk σ (mem_fixingSubgroup.2 h))) fun π => φ π.1)

/-- After a shuffle, only the values on the marked coordinates are remembered. -/
theorem ex_shuffle_congr {σ' : Equiv.Perm I} (h : ∀ i ∈ A, σ i = σ' i) (φ : Equiv.Perm I → ℝ) :
    ((shuffle A).ex fun π => φ (σ * π)) = (shuffle A).ex fun π => φ (σ' * π) := by
  rw [← ex_shuffle_left (σ := σ'⁻¹ * σ) (fun i hi => σ'.symm_apply_eq.2 (h i hi)) fun π => φ (σ' * π)]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem restrict_mul (U : Code p I) (π σ : Equiv.Perm I) : (U.restrict π).restrict σ = U.restrict ⇑(π * σ) :=
  Submodule.ext fun _ => by simp only [mem_restrict_perm]; rfl

theorem restrict_one (U : Code p I) : U.restrict ⇑(1 : Equiv.Perm I) = U := Submodule.ext fun _ => mem_restrict_perm

theorem sign_mul_sign_mul (b : Bool) (x : ZMod p) : sign b * (sign b * x) = x := by cases b <;> simp [sign]

theorem mem_negateOn {x : I → ZMod p} : x ∈ negateOn S U ↔ (fun i => sign (i ∈ S) * x i) ∈ U := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    convert (show c ∈ U from hc) using 1
    exact funext fun i => sign_mul_sign_mul _ (c i)
  · exact fun h => ⟨_, h, funext fun i => sign_mul_sign_mul _ (x i)⟩

theorem negateOn_negateOn : negateOn S (negateOn S U) = U :=
  Submodule.ext fun _ => by simp only [mem_negateOn, sign_mul_sign_mul]

theorem negateOn_insert (h : a ∉ S) : negateOn (insert a S) U = negateOn {a} (negateOn S U) := by
  refine Submodule.ext fun x => ?_
  simp only [mem_negateOn]
  refine iff_of_eq (congrArg (· ∈ U) (funext fun i => ?_))
  by_cases e : i = a <;> simp [e, h, sign]

theorem restrict_negateOn : (negateOn {a} U).restrict π = negateOn {π⁻¹ a} (U.restrict π) := by
  refine Submodule.ext fun x => ?_
  have (i : I) : π.symm i = π⁻¹ a ↔ i = a := π.symm.injective.eq_iff
  simp only [mem_negateOn, mem_restrict_perm, Function.comp_def, Finset.mem_singleton, this]

variable {q : ℕ} {pair : Fin q × Bool ↪ I}

theorem mem_keptBy {x : I → ZMod p} :
    x ∈ keptBy pair U ↔ x ∈ U ∧ ∀ k, x (pair (k, false)) + ι * x (pair (k, true)) = 0 :=
  and_congr_right' funext_iff

theorem keptBy_restrict (h : ∀ k, π (pair k) = pair k) : keptBy pair (U.restrict π) = (keptBy pair U).restrict π := by
  have h' (k) : π.symm (pair k) = pair k := π.symm_apply_eq.2 (h k).symm
  exact Submodule.ext fun _ => by simp only [mem_keptBy, mem_restrict_perm, Function.comp_apply, h']

theorem keptBy_negateOn (h : ∀ k, pair k ∉ S) : keptBy pair (negateOn S U) = negateOn S (keptBy pair U) := by
  have h' (k) : (sign (pair k ∈ S) : ZMod p) = 1 := by simp [sign, h k]
  exact Submodule.ext fun _ => by simp only [mem_keptBy, mem_negateOn, h', one_mul]

end EKEX.Masks
