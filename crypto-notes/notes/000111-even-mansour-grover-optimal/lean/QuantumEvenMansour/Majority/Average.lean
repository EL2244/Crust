import QuantumEvenMansour.Majority.Vote
import QuantumEvenMansour.Basic.Paths

/-! # Averaging over the permutations of a set

When the permutations act on a finite set, the average over those of `U` is an orthogonal projector. -/

noncomputable section
namespace QuantumEvenMansour.Majority
open Equiv Finset
open scoped BigOperators
variable {X Ω : Type} [DecidableEq X] {U : Finset X} {σ τ : Perm X}

theorem mem_permsOfFinset : σ ∈ permsOfFinset U ↔ ∀ a, a ∉ U → σ a = a :=
  mem_perms_of_finset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem one_mem_permsOfFinset : 1 ∈ permsOfFinset U := mem_permsOfFinset.2 fun _ _ => rfl

theorem mul_mem_permsOfFinset (hσ : σ ∈ permsOfFinset U) (hτ : τ ∈ permsOfFinset U) : σ * τ ∈ permsOfFinset U :=
  mem_permsOfFinset.2 fun a ha => by rw [Perm.mul_apply, mem_permsOfFinset.1 hτ a ha, mem_permsOfFinset.1 hσ a ha]

theorem inv_mem_permsOfFinset (hσ : σ ∈ permsOfFinset U) : σ⁻¹ ∈ permsOfFinset U :=
  mem_permsOfFinset.2 fun a ha => σ.symm_apply_eq.2 (mem_permsOfFinset.1 hσ a ha).symm

theorem swap_mem_permsOfFinset {a b : X} (ha : a ∈ U) (hb : b ∈ U) : swap a b ∈ permsOfFinset U :=
  mem_permsOfFinset.2 fun _ hc => swap_apply_of_ne_of_ne (fun h => hc (h ▸ ha)) fun h => hc (h ▸ hb)

theorem apply_mem_of_mem_permsOfFinset (hσ : σ ∈ permsOfFinset U) (a : X) : σ a ∈ U ↔ a ∈ U := by
  rw [mem_permsOfFinset] at hσ
  refine not_iff_not.1 ⟨fun h => ?_, fun h => by rwa [hσ a h]⟩
  rwa [σ.injective (hσ _ h)] at h

theorem expect_permsOfFinset_const (a : ℝ) : 𝔼 _σ ∈ permsOfFinset U, a = a := expect_const ⟨1, one_mem_permsOfFinset⟩ a

theorem expect_permsOfFinset_mul (hσ : σ ∈ permsOfFinset U) (hτ : τ ∈ permsOfFinset U) (φ : Perm X → ℝ) :
    𝔼 α ∈ permsOfFinset U, φ (σ * α * τ) = 𝔼 α ∈ permsOfFinset U, φ α := by
  refine expect_equiv ((Equiv.mulLeft σ).trans (Equiv.mulRight τ))
    (fun α => ⟨fun h => mul_mem_permsOfFinset (mul_mem_permsOfFinset hσ h) hτ, fun h => ?_⟩) fun _ _ => rfl
  simpa [mul_assoc] using
    mul_mem_permsOfFinset (mul_mem_permsOfFinset (inv_mem_permsOfFinset hσ) h) (inv_mem_permsOfFinset hτ)

/-- The permutations of `X` act on `Ω` from the right. -/
structure IsAction (act : Perm X → Ω → Ω) : Prop where
  one : ∀ ω, act 1 ω = ω
  mul : ∀ σ τ ω, act σ (act τ ω) = act (τ * σ) ω

/-- The average over the permutations of `U`. -/
def average (act : Perm X → Ω → Ω) (U : Finset X) : Operator Ω where
  toFun f ω := 𝔼 σ ∈ permsOfFinset U, f (act σ ω)
  map_add' _ _ := funext fun _ => expect_add_distrib _ _ _
  map_smul' a _ := funext fun _ => (mul_expect _ _ a).symm

variable {act : Perm X → Ω → Ω}

theorem average_apply (f : Ω → ℝ) (ω : Ω) : average act U f ω = 𝔼 σ ∈ permsOfFinset U, f (act σ ω) := rfl

theorem IsAction.average_act (h : IsAction act) (hσ : σ ∈ permsOfFinset U) (f : Ω → ℝ) (ω : Ω) :
    average act U f (act σ ω) = average act U f ω := by
  simpa only [average_apply, h.mul, mul_one] using expect_permsOfFinset_mul hσ one_mem_permsOfFinset fun α => f (act α ω)

/-- An invariant factor can be taken out. -/
theorem average_mul {u : Ω → ℝ} (fixed : ∀ σ ∈ permsOfFinset U, ∀ ω, u (act σ ω) = u ω) (f : Ω → ℝ) (ω : Ω) :
    average act U (fun ω => u ω * f ω) ω = u ω * average act U f ω := by
  rw [average_apply, average_apply, mul_expect]
  exact expect_congr rfl fun σ hσ => by rw [fixed σ hσ]

theorem average_of_fixed {f : Ω → ℝ} {ω : Ω} (fixed : ∀ σ ∈ permsOfFinset U, f (act σ ω) = f ω) : average act U f ω = f ω :=
  (expect_congr rfl fixed).trans (expect_permsOfFinset_const _)

variable [Fintype Ω]

theorem IsAction.expect_average (h : IsAction act) (f : Ω → ℝ) : 𝔼 ω : Ω, average act U f ω = 𝔼 ω : Ω, f ω := by
  have (σ : Perm X) : 𝔼 ω : Ω, f (act σ ω) = 𝔼 ω : Ω, f ω :=
    expect_comp ⟨act σ, act σ⁻¹, fun ω => by simp [h.mul, h.one], fun ω => by simp [h.mul, h.one]⟩ f
  simp only [average_apply]
  rw [expect_comm]
  simp only [this, expect_permsOfFinset_const]

/-- Every average is orthogonal to every deviation from an average. -/
theorem IsAction.pythagoras (h : IsAction act) (U : Finset X) (f g : Ω → ℝ) :
    𝔼 ω : Ω, (average act U f ω + (g ω - average act U g ω)) ^ 2 =
      𝔼 ω : Ω, average act U f ω ^ 2 + 𝔼 ω : Ω, (g ω - average act U g ω) ^ 2 := by
  refine expect_add_sq ?_
  have := h.expect_average (U := U) fun ω => average act U f ω * g ω
  simp only [average_mul fun σ hσ => h.average_act hσ f] at this
  simp only [mul_sub, expect_sub_distrib, this, sub_self]

theorem IsAction.expect_sq_eq (h : IsAction act) (U : Finset X) (f : Ω → ℝ) :
    𝔼 ω : Ω, f ω ^ 2 = 𝔼 ω : Ω, average act U f ω ^ 2 + 𝔼 ω : Ω, (f ω - average act U f ω) ^ 2 := by
  rw [← h.pythagoras]
  exact expect_congr rfl fun _ _ => by ring

theorem IsAction.expect_average_sq_le (h : IsAction act) (U : Finset X) (f : Ω → ℝ) :
    𝔼 ω : Ω, average act U f ω ^ 2 ≤ 𝔼 ω : Ω, f ω ^ 2 :=
  (le_add_of_nonneg_right (by positivity)).trans (h.expect_sq_eq U f).ge

theorem IsAction.expect_deviation_sq_le (h : IsAction act) (U : Finset X) (f : Ω → ℝ) :
    𝔼 ω : Ω, (f ω - average act U f ω) ^ 2 ≤ 𝔼 ω : Ω, f ω ^ 2 :=
  (le_add_of_nonneg_left (by positivity)).trans (h.expect_sq_eq U f).ge

end QuantumEvenMansour.Majority
