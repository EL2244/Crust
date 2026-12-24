import AdditiveBases.Background.Families
/-!
# Products in the group ring

The dictionary of Section 2.1. A product of factors `X^v - 1` covers only subset sums, and a factor that makes it zero
reveals a period.
-/
noncomputable section
namespace AdditiveBases
open Finset AddMonoidAlgebra

/-- The group ring F_p[Γ]. The symbol X^g is `single g 1`, and its coefficient in `f` is `f.coeff g`. -/
abbrev GroupRing (p : ℕ) (Γ : Type*) := AddMonoidAlgebra (ZMod p) Γ

variable {p : ℕ} {E Γ Δ : Type*} [AddCommGroup Γ] [AddCommGroup Δ] {v : E → Γ} {T : Finset E}

variable (p) in
/-- The factor X^g - 1. The paper's P_T is `∏ e ∈ T, factor p (v e)`. -/
def factor (g : Γ) : GroupRing p Γ := single g 1 - 1

@[simp] theorem factor_zero : factor p (0 : Γ) = 0 := sub_self _

theorem factor_add (g h : Γ) : factor p (g + h) = factor p g + factor p h + factor p g * factor p h := by
  have : (single (g + h) 1 : GroupRing p Γ) = single g 1 * single h 1 := by rw [single_mul_single, one_mul]
  simp only [factor, this]
  ring

/-- A factor shifts the coefficients and subtracts the originals. -/
theorem coeff_factor_mul (g x : Γ) (f : GroupRing p Γ) : (factor p g * f).coeff x = f.coeff (-g + x) - f.coeff x := by
  rw [factor, sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, one_mul]

/-- In characteristic `p`, (X^g - 1)^q = X^(qg) - 1 for every power `q` of `p`. -/
theorem factor_pow [Fact p.Prime] (g : Γ) (k : ℕ) : factor p g ^ p ^ k = factor p (p ^ k • g) := by
  have : CharP (GroupRing p Γ) p := charP_of_injective_ringHom (f := singleZeroRingHom) single_right_injective p
  rw [factor, sub_pow_char_pow, single_pow, one_pow, one_pow, factor]

theorem map_factor (φ : Γ →+ Δ) (g : Γ) : mapDomainRingHom (ZMod p) φ (factor p g) = factor p (φ g) := by
  rw [factor, map_sub, map_one]
  exact congrArg (· - 1) mapDomain_single

/-- The image of a product in another group ring is the product over the images. -/
theorem map_product (φ : Γ →+ Δ) :
    mapDomainRingHom (ZMod p) φ (∏ e ∈ T, factor p (v e)) = ∏ e ∈ T, factor p (φ (v e)) := by
  simp only [map_prod, map_factor]

theorem product_ne_zero_of_map (φ : Γ →+ Δ) (h : ∏ e ∈ T, factor p (φ (v e)) ≠ 0) : ∏ e ∈ T, factor p (v e) ≠ 0 :=
  fun zero => h (by rw [← map_product, zero, _root_.map_zero])

/-! ## Expanding a product -/

theorem coeff_product [DecidableEq E] [DecidableEq Γ] (g : Γ) :
    (∏ e ∈ T, factor p (v e)).coeff g = ∑ U ∈ T.powerset, if ∑ e ∈ U, v e = g then (-1) ^ #(T \ U) else 0 := by
  have (g : Γ) : factor p g = single g 1 + single 0 (-1) := by rw [factor, single_neg, ← one_def, sub_eq_add_neg]
  simp only [this, prod_add, prod_single, single_mul_single, coeff_sum, coeff_single]
  simp [Finsupp.single_apply]

/-- A covered element is a subset sum. -/
theorem mem_subsetSums_of_covered {g : Γ} (h : (∏ e ∈ T, factor p (v e)).coeff g ≠ 0) : g ∈ subsetSums v T := by
  classical
  rw [coeff_product] at h
  obtain ⟨U, hU, term⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨U, mem_powerset.1 hU, by_contra fun ne => term (ite_eq_right ne)⟩

/-- If only the empty subset has sum zero, the product covers zero. -/
theorem product_ne_zero_of_zeroSumFree [Fact p.Prime] (free : ∀ U ⊆ T, ∑ e ∈ U, v e = 0 → U = ∅) :
    ∏ e ∈ T, factor p (v e) ≠ 0 := by
  classical
  intro zero
  have := coeff_product (p := p) (v := v) (T := T) 0
  rw [zero, sum_eq_single_of_mem ∅ (empty_mem_powerset T) fun U hU ne => ite_eq_right (mt (free U (mem_powerset.1 hU)) ne)] at this
  simpa using this.symm

/-! ## Periods -/

/-- The periods of the coefficients of `f` form a subgroup. -/
def periods (f : GroupRing p Γ) : AddSubgroup Γ where
  carrier := {g | Function.Periodic f.coeff g}
  zero_mem' := Function.periodic_with_period_zero _
  add_mem' := Function.Periodic.add_period
  neg_mem' := Function.Periodic.neg

/-- **A product that vanishes reveals a period.** -/
theorem mem_periods {g : Γ} {f : GroupRing p Γ} (h : factor p g * f = 0) : g ∈ periods f := fun x => by
  have := coeff_factor_mul g (g + x) f
  rw [h, neg_add_cancel_left, add_comm] at this
  exact (sub_eq_zero.1 this.symm).symm

/-- **A product that is stuck covers a coset.** Suppose that modulo `H` the product over `T` is nonzero, but no member of `A`
can join it. Then, up to errors in `H`, the subset sums of `T` include a coset of the subgroup that `A` generates. -/
theorem covers_coset {H : AddSubgroup Γ} {A : Set Γ} (nonzero : ∏ e ∈ T, factor p (v e : Γ ⧸ H) ≠ 0)
    (stuck : ∀ a ∈ A, factor p (a : Γ ⧸ H) * ∏ e ∈ T, factor p (v e : Γ ⧸ H) = 0) :
    ∃ c, ∀ h ∈ AddSubgroup.closure A, ∃ s ∈ subsetSums v T, c + h - s ∈ H := by
  set f := ∏ e ∈ T, factor p (v e : Γ ⧸ H)
  obtain ⟨c, covered⟩ : ∃ c : Γ, f.coeff c ≠ 0 :=
    QuotientAddGroup.exists_mk.1 (Finsupp.ne_iff.1 (mt coeff_eq_zero.1 nonzero))
  have periodic : AddSubgroup.closure A ≤ (periods f).comap (QuotientAddGroup.mk' H) :=
    (AddSubgroup.closure_le _).2 fun a ha => mem_periods (stuck a ha)
  exact ⟨c, fun h hh => exists_sub_mem_of_mem_subsetSums (mem_subsetSums_of_covered ((periodic hh c).trans_ne covered))⟩

end AdditiveBases
