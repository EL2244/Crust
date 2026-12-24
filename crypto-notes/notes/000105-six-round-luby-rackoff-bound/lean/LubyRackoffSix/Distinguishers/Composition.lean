import LubyRackoffSix.Distinguishers.Ratio
import LubyRackoffSix.Outer.FirstRound
import Shared.Probability.Coupling

/-!
# Cutting a cascade in two

The relative probability of a transcript under `μ ≫ ν` is the mean, over uniform distinct blocks `y` at the cut, of the product
of the relative probabilities on the two sides. The bound for six rounds is poor when the blocks `y` often agree in one half, but
a single random round next to the cut makes that rare.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function

variable {G H A ι : Type} [Fintype ι]

section
variable [Fintype A] [Nonempty A] {x z : ι → A}

variable (ι A) in
/-- The uniform law on tuples of pairwise distinct blocks. -/
def distinctBlocks : Law (ι → A) := (unif (ι → A)).cond Injective

theorem injective_of_mem_distinctBlocks (hx : Injective x) {y : ι → A} (hy : y ∈ (distinctBlocks A ι).support) : Injective y :=
  ((Law.mem_support_cond (pr_unif_pos ⟨x, hx⟩)).1 hy).2

theorem ex_distinctBlocks (hx : Injective x) (F : (ι → A) → ℝ) :
    (distinctBlocks A ι).ex F = (unif (A ≃ A)).ex fun π => F fun i => π (x i) := by
  rw [distinctBlocks, ← law_perm_comp hx, ex_law]

/-- `relativeProb μ x` is the density of the images of `x`. -/
theorem ex_images_eq (μ : Law (A ≃ A)) (hx : Injective x) (F : (ι → A) → ℝ) :
    ((distinctBlocks A ι).ex fun y => relativeProb μ x y * F y) = μ.ex fun π => F fun i => π (x i) := by
  classical
  have room : ((Fintype.card A).descFactorial (Fintype.card ι) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 (Fintype.card_le_of_injective x hx)).ne'
  rw [← μ.ex_map (fun π i => π (x i)) F, Law.ex_eq_sum_mass, Law.ex_eq_sum_mass]
  refine sum_congr rfl fun y _ => ?_
  have mass : (μ.map fun π i => π (x i)).mass y = transcriptProb μ x y := μ.pr_congr fun _ => funext_iff
  rw [mass, distinctBlocks, ← law_perm_comp hx, mass_law_perm_comp hx, relativeProb]
  split_ifs with hy
  · field_simp
  · rw [transcriptProb, μ.pr_eq_zero fun π h => hy fun i j e => hx (π.injective (by rw [h, h, e])), zero_mul, zero_mul]

/-- Likewise `relativeProb μ · z` is the density of the preimages of `z`. -/
theorem ex_preimages_eq (μ : Law (A ≃ A)) (hz : Injective z) (F : (ι → A) → ℝ) :
    ((distinctBlocks A ι).ex fun y => relativeProb μ y z * F y) = μ.ex fun π => F fun i => π.symm (z i) := by
  have inverse (y : ι → A) : transcriptProb (μ.map Equiv.symm) z y = transcriptProb μ y z :=
    μ.pr_congr fun π => forall_congr' fun _ => π.symm_apply_eq.trans eq_comm
  simpa only [relativeProb, inverse, Law.ex_map] using ex_images_eq (μ.map Equiv.symm) hz F

theorem ex_relativeProb_from (μ : Law (A ≃ A)) (hx : Injective x) :
    ((distinctBlocks A ι).ex fun y => relativeProb μ x y) = 1 := by
  simpa only [mul_one, Law.ex_const] using ex_images_eq μ hx fun _ => 1

theorem ex_relativeProb_to (μ : Law (A ≃ A)) (hz : Injective z) :
    ((distinctBlocks A ι).ex fun y => relativeProb μ y z) = 1 := by
  simpa only [mul_one, Law.ex_const] using ex_preimages_eq μ hz fun _ => 1

theorem relativeProb_andThen (μ ν : Law (A ≃ A)) (hx : Injective x) :
    relativeProb (μ ≫ ν) x z = (distinctBlocks A ι).ex fun y => relativeProb μ x y * relativeProb ν y z := by
  rw [ex_images_eq μ hx, relativeProb, transcriptProb_forward, ← Law.ex_const_mul]
  rfl

/-- If no tuple of images loses more than a fraction `η` of its probability, then no event gains more than `η`. -/
theorem pr_images_le {μ : Law (A ≃ A)} {η : ℝ} (hx : Injective x) (nonneg : 0 ≤ η)
    (h : ∀ y, Injective y → 1 - η ≤ relativeProb μ x y) (E : (ι → A) → Prop) :
    (μ.pr fun π => E fun i => π (x i)) ≤ ((unif (A ≃ A)).pr fun π => E fun i => π (x i)) + η := by
  have pointwise (y) (hy : y ∈ (distinctBlocks A ι).support) :
      relativeProb μ x y * 𝟙[E y] ≤ 𝟙[E y] + (relativeProb μ x y - 1 + η) := by
    have := h y (injective_of_mem_distinctBlocks hx hy)
    by_cases hE : E y
    · rw [ind_pos hE]; linarith
    · rw [ind_neg hE]; linarith
  have mean := (distinctBlocks A ι).ex_mono_support pointwise
  simp only [Law.ex_add, Law.ex_sub, Law.ex_const, ex_relativeProb_from μ hx, sub_self, zero_add] at mean
  rwa [ex_images_eq μ hx, ex_distinctBlocks hx] at mean

end

/-! ## Agreements in one half at the cut -/

variable [Group G] [Group H] [Fintype G] [Fintype H] {x z : ι → G × H}

/-- After six rounds, the second halves rarely agree. Only the last round is used. -/
theorem ex_agreements_after (hx : Injective x) :
    ((Ψ₆ G H).ex fun π => agreements fun i => (π (x i)).2) ≤ Fintype.card ι ^ 2 / halfSize G H :=
  (Ψ₅ G H).ex_le_const fun π =>
    ex_agreements_le (.of_injective (π.injective.comp hx)) (Nat.cast_pos.2 halfSize_pos) (Nat.cast_le.2 halfSize_le_right)

/-- Before six rounds, the first halves rarely agree. Only the first round is used. -/
theorem ex_agreements_before (hz : Injective z) :
    ((Ψ₆ G H).ex fun π => agreements fun i => (π.symm (z i)).1) ≤ Fintype.card ι ^ 2 / halfSize G H := by
  refine (Law.ex_comm (randomRound G H) (Ψ₅ H G) fun π σ => agreements fun i => (π.symm (σ.symm (z i))).1).trans_le ?_
  refine (Ψ₅ H G).ex_le_const fun σ => ?_
  refine (ex_unif_comp law_inv fun f : H → G => agreements fun i => (σ.symm (z i)).2 * f (σ.symm (z i)).1).trans_le ?_
  exact ex_agreements_le (Distinct.of_injective (σ.symm.injective.comp hz)).symm (Nat.cast_pos.2 halfSize_pos)
    (Nat.cast_le.2 halfSize_le_left)

/-- Uniform distinct blocks stay so under six rounds, and therefore obey the same bound. -/
theorem ex_agreements_distinctBlocks (hx : Injective x) :
    ((distinctBlocks (G × H) ι).ex fun y => agreements fun i => (y i).2) ≤ Fintype.card ι ^ 2 / halfSize G H := by
  let F (π : Equiv.Perm (G × H)) : ℝ := agreements fun i => (π (x i)).2
  calc _ = (unif _).ex F := ex_distinctBlocks hx _
    _ = (Ψ₆ G H).ex fun π => (unif _).ex fun σ => F (π * σ) := by simp only [ex_unif_comp (law_mul_left _) F, Law.ex_const]
    _ ≤ _ := by
      rw [Law.ex_comm]
      exact Law.ex_le_const _ fun σ => ex_agreements_after (σ.injective.comp hx)

end LubyRackoffSix
