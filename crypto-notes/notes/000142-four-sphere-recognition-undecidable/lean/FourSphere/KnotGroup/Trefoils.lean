import FourSphere.Groups.Defs
import FourSphere.KnotGroup.Dials
import FourSphere.KnotGroup.TriangleGroup

/-!
# The groups of the twist-spun trefoils

The group `Π(n)` of the `n`-twist-spun trefoil is the universal block of period `n`. This gives the automorphism `θ` of
Lemma 3.1(b). The order of the letter, in parts (c) and (d), is read off from two concrete blocks.
-/
namespace FourSphere

open scoped MatrixGroups

variable {G : Type} [Group G] {n : ℕ} {a : ℤ → G} {μ μ' : G}

/-- In terms of `y = μ'⁻¹ μ`, the braid relation reads `a₀ = a₁ a₂⁻¹`. -/
theorem braid_iff : μ * μ' * μ = μ' * μ * μ' ↔ μ'⁻¹ * μ = (μ'⁻¹ * μ) ^ᶜ μ * ((μ'⁻¹ * μ) ^ᶜ μ ^ᶜ μ)⁻¹ := by
  have : (μ'⁻¹ * μ) ^ᶜ μ * ((μ'⁻¹ * μ) ^ᶜ μ ^ᶜ μ)⁻¹ = (μ * μ' * μ)⁻¹ * (μ' * μ * μ') * (μ'⁻¹ * μ) := by
    simp [conjBy, mul_assoc]
  rw [this, right_eq_mul, inv_mul_eq_one]

/-- Two meridians of a twist-spun trefoil give a block. -/
theorem IsBlock.of_braid (braid : μ * μ' * μ = μ' * μ * μ') (period : Commute (μ ^ n) μ') :
    IsBlock n (fun i : ℤ => (μ'⁻¹ * μ) ^ᶜ (μ ^ i)) μ :=
  .of_element (braid_iff.1 braid) (period.inv_right.mul_right ((Commute.refl μ).pow_left n))

namespace BlockGroup

/-- The dial of `Π(n)`. -/
def dial (n : ℕ) (i : ℤ) : BlockGroup n := ((PresentedGroup.of 1)⁻¹ * BlockGroup.μ n) ^ᶜ (BlockGroup.μ n ^ i)

theorem isBlock (n : ℕ) : IsBlock n (dial n) (BlockGroup.μ n) := by
  refine .of_braid ?_ (show _ = _ from ?_) <;> simp only [BlockGroup.μ, ← PresentedGroup.mk_of, ← map_pow, ← map_mul]
  exacts [PresentedGroup.mk_eq_mk_of_mul_inv_mem (.inl rfl), PresentedGroup.mk_eq_mk_of_mul_inv_mem (.inr rfl)]

/-- The meridian and the dial generate `Π(n)`. -/
theorem generated (S : Subgroup (BlockGroup n)) (hμ : BlockGroup.μ n ∈ S) (hy : dial n 0 ∈ S) (g) : g ∈ S := by
  refine PresentedGroup.generated_by _ S (fun i => ?_) g
  fin_cases i
  · exact hμ
  · simpa [dial] using mul_mem hμ (inv_mem hy)

end BlockGroup

/-- Every block is an image of `Π(n)`. -/
theorem IsBlock.exists_hom (b : IsBlock n a μ) :
    ∃ φ : BlockGroup n →* G, φ (BlockGroup.μ n) = μ ∧ ∀ i, φ (BlockGroup.dial n i) = a i := by
  have y : (μ * (a 0)⁻¹)⁻¹ * μ = a 0 := by simp
  have braid := (braid_iff (μ := μ) (μ' := μ * (a 0)⁻¹)).2 (by rw [y, b.shifts, b.shifts]; exact b.rel 0)
  have period : Commute (μ ^ n) (μ * (a 0)⁻¹) := ((Commute.refl μ).pow_left n).mul_right <| by
    simpa using b.centralizes (b.zpow_shifts n) dvd_rfl 0
  refine ⟨PresentedGroup.toGroup (f := ![μ, μ * (a 0)⁻¹]) ?_, PresentedGroup.toGroup.of _, fun i => ?_⟩
  · rintro _ (rfl | rfl) <;> simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exacts [braid, period]
  · simp [BlockGroup.dial, BlockGroup.μ, b.eq_conjBy i]

open BlockGroup (dial) in
/-- **Lemma 3.1(b).** The automorphism `θ` that reflects the dial. -/
theorem exists_reflection (n : ℕ) : ∃ θ : BlockGroup n →* BlockGroup n, (∀ g, θ (θ g) = g) ∧
    θ (BlockGroup.μ n) = (BlockGroup.μ n)⁻¹ ∧ θ (letter (dial n)) = (letter (dial n))⁻¹ ∧
    (θ (dial n 0))⁻¹ * dial n 0 = letter (dial n) := by
  have b := BlockGroup.isBlock n
  obtain ⟨θ, hμ, ha⟩ := b.reflect.exists_hom
  refine ⟨θ, BlockGroup.generated ((θ.comp θ).eqLocus (.id _)) (show θ (θ _) = _ by simp [hμ])
    (show θ (θ _) = _ by simp [ha]), hμ, ?_, ?_⟩
  · rw [map_letter, letter, ha, ha, ← mul_inv_rev, b.mul_eq_letter _ _]
  · rw [ha, inv_inv, b.mul_eq_letter _ _]

/-- **Lemma 3.1(c).** The letter of period 3 has order 2. The block used is `SL(2, 3)`, whose dial generates the
quaternion group. -/
theorem exists_finite_block : ∃ (K : Type) (_ : Group K) (_ : Finite K) (a : ℤ → K) (μ : K),
    IsBlock 3 a μ ∧ orderOf (letter a) = 2 := by
  obtain ⟨μ, μ', braid, cube, ne⟩ : ∃ μ μ' : SL(2, ZMod 3),
      μ * μ' * μ = μ' * μ * μ' ∧ μ ^ 3 = 1 ∧ μ'⁻¹ * μ * (μ'⁻¹ * μ) ≠ 1 :=
    ⟨⟨!![1, 1; 0, 1], by simp⟩, ⟨!![1, 0; -1, 1], by simp⟩, by decide +kernel⟩
  have b := IsBlock.of_braid (n := 3) braid (cube ▸ .one_left μ')
  exact ⟨_, inferInstance, inferInstance, _, μ, b,
    orderOf_eq_prime ((pow_two _).trans b.letter_sq) (by simpa [letter, zpow_ofNat, cube] using ne)⟩

/-- **Lemma 3.1(d).** From the period 7 on, the letter has infinite order. In a central extension of the triangle group
it is the sixth power of the meridian. -/
theorem infiniteOrder_letter (large : 7 ≤ n) : ¬IsOfFinOrder (letter (BlockGroup.dial n)) := by
  obtain ⟨G, _, α, μ, two, three, central, infinite⟩ := exists_triangle_extension large
  have inv : α⁻¹ = α := inv_eq_of_mul_eq_one_right two
  have twice (g) : α * (α * g) = g := by rw [← mul_assoc, two, one_mul]
  have thrice (g) : α * (μ⁻¹ * (α * g)) = μ * (α * (μ * g)) := by
    conv_lhs => rw [← one_mul (α * g), ← three]
    simp [pow_succ, mul_assoc, twice]
  have self := (Commute.refl μ).pow_left n
  obtain ⟨φ, -, eq⟩ := (IsBlock.of_element (μ := μ) (y := μ * α * μ * μ) (by simp [conjBy, mul_assoc, inv, thrice])
    (((self.mul_right central).mul_right self).mul_right self)).exists_hom
  have : φ (letter (BlockGroup.dial n)) = μ ^ 6 := by
    simp [letter, eq, conjBy, zpow_ofNat, pow_succ, mul_assoc, twice]
  exact fun finite => infinite ((this ▸ φ.isOfFinOrder finite).of_pow (by decide))

end FourSphere
