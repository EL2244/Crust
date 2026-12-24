import Froberg.Quadrics.Derivative
/-!
# The product rule (Lemma 6.7)

Let Aᵢ act on the derivative as Aᵢ ⊗ qᵢ. If each Aᵢ b were divided out with all its multiples by polynomials in
t, the cokernel would be the derivative of the old cokernel. In fact only the multiples of qᵢ are reached, and
dᵢ remainders are missed. But the maps commute and the qᵢ are coprime, so nothing is missed when b lies in the
image of another map.
-/
noncomputable section
namespace Froberg
open Module Submodule
open Polynomial hiding coeff
open PowerSeries (coeff)
open scoped TensorProduct

variable {F M α : Type*} [Field F] [AddCommGroup M] [Module F M] {G : ℕ → Submodule F M} {A : α → End F M}
  {d : α → ℕ}

theorem apply_tmul_mem_images (A' : α → End F (M ⊗[F] F[X])) (i : α) {c e : ℕ} {b : M} {g : F[X]} (hb : b ∈ G c)
    (hg : g ∈ degreeLT F c) (he : c + d i = e + 1) : A' i (b ⊗ₜ g) ∈ images (derived G) A' d e := by
  cases c with
  | zero => simp [show g = 0 by simpa using mem_degreeLT_iff.1 hg]
  | succ c => exact mem_images (G := derived G) i (tmul_mem_polys hb hg) (by omega)

variable [∀ e, FiniteDimensional F (G e)]

/-- Any cokernel of the derivative consists of at most e + 1 copies of the old cokernel, and of what is missed
of I ⊗ Pₑ, where I is the sum of the old images. -/
theorem cokerDim_derived_le (raises : ∀ i, Raises G (A i) (d i)) {β : Type*} (A' : β → End F (M ⊗[F] F[X]))
    (d' : β → ℕ) (e : ℕ) : cokerDim (derived G) A' d' e ≤ (e + 1) * cokerDim G A d (e + 1) +
      dimModulo (polys (images G A d (e + 1)) (e + 1)) (images (derived G) A' d' e) :=
  have : FiniteDimensional F (images G A d (e + 1)) := finiteDimensional_of_le (images_le_component raises)
  (dimModulo_le_add _ _ _).trans (Nat.add_le_add_right (dimModulo_polys_le _) _)

/-- A family without its member `i`. -/
abbrev others {X : Type*} (A : α → X) (i : α) : {l // l ≠ i} → X := A ∘ Subtype.val

variable [Fintype α] {q : α → F[X]}

/-- **Lemma 6.7.** The loss for Aᵢ is at most dᵢ times the cokernel of the other maps. -/
theorem product_rule_coeff (raises : ∀ i, Raises G (A i) (d i)) (comm : ∀ i l, Commute (A i) (A l))
    (hq : IsCoprimeFamily q d) (e : ℕ) :
    cokerDim (derived G) (fun i => tensorMap (A i) (q i)) d e ≤ (e + 1) * cokerDim G A d (e + 1) +
      ∑ i with d i ≤ e + 1, d i * cokerDim G (others A i) (others d i) (e + 1 - d i) := by
  refine (cokerDim_derived_le raises _ d e).trans (Nat.add_le_add_left ?_ _)
  set J := images (derived G) (fun i => tensorMap (A i) (q i)) d e
  have reached (i) {c b g} (hb : b ∈ G c) (hg : g ∈ degreeLT F c) (he : c + d i = e + 1) : A i b ⊗ₜ (q i * g) ∈ J :=
    tensorMap_tmul (A i) (q i) b g ▸ apply_tmul_mem_images (fun i => tensorMap (A i) (q i)) i hb hg he
  -- Count with the maps b ↦ Aᵢ b ⊗ tᵃ for a < dᵢ.
  refine (dimModulo_le_sum (Finset.sigma {i | d i ≤ e + 1} fun i => Finset.range (d i))
    (fun c => tensorWith (X ^ c.2) ∘ₗ A c.1) (fun c => G (e + 1 - d c.1))
    (fun c => images G (others A c.1) (others d c.1) (e + 1 - d c.1)) ?factors ?spans).trans_eq
    (by simp [Finset.sum_sigma, cokerDim])
  case factors =>
    rintro ⟨i, a⟩ mem v - hv
    obtain ⟨hi, ha⟩ : d i ≤ e + 1 ∧ a < d i := by simpa using mem
    refine map_mem_of_mem_images _ hv ?_
    rintro ⟨l, ne⟩ c he b hb
    change c + d l = e + 1 - d i at he
    obtain ⟨u, hu, w, hw, sum⟩ := exists_combination (k := c) (hq.monic i) (hq.coprime ne.symm)
      (X_pow_mem_degreeLT (by omega : a < e + 1)) (by rw [hq.natDegree, hq.natDegree]; omega)
    rw [hq.natDegree] at hu hw
    change A i (A l b) ⊗ₜ (X ^ a) ∈ J
    rw [sum, TensorProduct.tmul_add]
    exact add_mem (reached i (raises l c b hb) hu (by omega))
      ((comm l i).apply_comm b ▸ reached l (raises i c b hb) hw (by omega))
  case spans =>
    refine fun E hJ h => polys_le fun g hg v hv => map_mem_of_mem_images (tensorWith g) hv fun i c he b hb => ?_
    obtain ⟨r, hr, u, hu, rfl⟩ := exists_remainder (k := c) (hq.monic i) hg (by rw [hq.natDegree, he])
    rw [hq.natDegree] at hr
    rw [LinearMap.flip_apply, map_add]
    refine add_mem (tmul_mem_of_powers hr fun a ha => h ⟨i, a⟩ ?_ b ?_) (hJ (reached i hb hu he))
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
      omega
    · rwa [← he, Nat.add_sub_cancel]

omit [Fintype α] in
/-- **Inequality (6.2).** Omitting the map Aᵢ multiplies the series of the cokernel by at most 1 / (1 - z^dᵢ). -/
theorem cokerSeries_others_le (raises : ∀ i, Raises G (A i) (d i)) (comm : ∀ i l, Commute (A i) (A l)) {i : α}
    (hd : 1 ≤ d i) : cokerSeries G (others A i) (others d i) ≼ (1 - z ^ d i)⁻¹ * cokerSeries G A d := by
  have one_more := cokerSeries_omit_le (Subtype.val : {l // l ≠ i} → α) i
    (fun l => (eq_or_ne l i).imp_right fun h => ⟨⟨l, h⟩, rfl⟩) raises fun l => comm i l
  have : (1 - z ^ d i) * cokerSeries G (others A i) (others d i) ≼ cokerSeries G A d := fun e => by
    rw [sub_mul, one_mul, map_sub, sub_le_iff_le_add, ← map_add]
    exact one_more e
  have := this.mul_left (nonneg_inv_one_sub hd)
  rwa [← mul_assoc, mul_comm _ (1 - z ^ d i), one_sub_mul_inv hd, one_mul] at this

/-- The series G = ∑ᵢ dᵢ z^(dᵢ-1) / (1 - z^dᵢ), which is minus the logarithmic derivative of ∏ᵢ (1 - z^dᵢ). -/
def lossSeries (d : α → ℕ) : PowerSeries ℝ := ∑ i, (d i : ℝ) • (z ^ (d i - 1) * (1 - z ^ d i)⁻¹)

/-- **The product rule.** If the old cokernel has the series H, then the new one has at most H' + G H. -/
theorem product_rule (raises : ∀ i, Raises G (A i) (d i)) (comm : ∀ i l, Commute (A i) (A l))
    (hq : IsCoprimeFamily q d) (hd : ∀ i, 1 ≤ d i) :
    cokerSeries (derived G) (fun i => tensorMap (A i) (q i)) d ≼
      d⁄dz (cokerSeries G A d) + lossSeries d * cokerSeries G A d := calc
  _ ≼ d⁄dz (cokerSeries G A d) + ∑ i, (d i : ℝ) • (z ^ (d i - 1) * cokerSeries G (others A i) (others d i)) := by
    intro e
    have index (i) : e - (d i - 1) = e + 1 - d i := by have := hd i; omega
    simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_X_pow_mul', index, Finset.sum_filter, mul_comm] using
      (Nat.cast_le (α := ℝ)).2 (product_rule_coeff raises comm hq e)
  _ ≼ _ := by
    simp only [lossSeries, Finset.sum_mul, smul_mul_assoc, mul_assoc]
    exact (CoeffLE.refl _).add (.sum fun i _ =>
      ((cokerSeries_others_le raises comm (hd i)).mul_left (nonneg_z_pow _)).smul (Nat.cast_nonneg _))

end Froberg
