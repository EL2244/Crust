import AESIndependence.AnySBox.NearlyOrthogonal
import AESIndependence.AnySBox.RootAngles

/-!
# Scalings of one word before and after the matrix

For a matrix over the field, scaling one word after it by `c` is a map `x ↦ x + (c - 1) φ(x) u` of the column before it.
We show that these maps have squared cosine about `√(3 / q)` with the scalings of the word `o` (Lemma 11.1(b)).

The paper computes a trace. Here we factor the map into an element of `X₋` and an element of `X₊`. Scalings on the two
sides make the first factor the same for all `c`, and the second then has the parameter `ξ (c - 1)² / c`, which takes no
value more than twice. So the images of a vector are nearly orthogonal.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Subgroup (normalizer)
open scoped RealInnerProductSpace
open Equiv Finset

private theorem mem_normalizer_of_slide {G κ : Type} [Group G] {X : Subgroup G} {x : κ → G} {g : G}
    (mem : ∀ g, g ∈ X ↔ ∃ t, x t = g) (e : κ ≃ κ) (slide : ∀ t, x t * g = g * x (e t)) : g ∈ normalizer X := by
  refine Subgroup.mem_normalizer_iff.2 fun k => ?_
  rw [mem, mem, e.surjective.exists]
  exact exists_congr fun t => by rw [eq_mul_inv_iff_mul_eq, slide, mul_right_inj]

namespace Roots

variable {ι F : Type} [DecidableEq ι] [Field F] (R : Roots ι F)

/-- The elements of `X₊`. -/
def up : F → Perm (ι → F) := root _ _ R.ψ_zero

/-- The elements of `X₋`. -/
def down : F → Perm (ι → F) := root R.v (.proj R.o) R.v_zero

/-- The scalings of the word `o`. -/
def scaling : Fˣ →* Perm (ι → F) := (onPart R.o).comp scale

/-- The group `H` of (11.2). -/
abbrev group : Subgroup (Perm (ι → F)) := R.plus ⊔ R.minus ⊔ R.scaling.range

/-! ## Coordinates

All these maps move a column `x` within a plane. Its point with coordinates `(A, B)` has the word `A` at `o`, and has
`B v` added to the other words. -/

def point (x : ι → F) (A B : F) : ι → F := x + (A - x R.o) • Pi.single R.o 1 + B • R.v

theorem point_apply (x : ι → F) (A B : F) : R.point x A B R.o = A := by simp [point, R.v_zero]

theorem ψ_point (x : ι → F) (A B : F) : R.ψ (R.point x A B) = R.ψ x + B * R.ψ R.v := by simp [point, R.ψ_zero]

theorem up_point (t : F) (x : ι → F) (A B : F) :
    R.up t (R.point x A B) = R.point x (A + t * (R.ψ x + B * R.ψ R.v)) B := by
  rw [up, root_apply, ψ_point]; ext; simp [point]; ring

theorem down_point (t : F) (x : ι → F) (A B : F) : R.down t (R.point x A B) = R.point x A (B + t * A) := by
  show R.point x A B + (t * R.point x A B R.o) • R.v = _
  rw [point_apply]; ext; simp [point]; ring

theorem scaling_point (c : Fˣ) (x : ι → F) (A B : F) : R.scaling c (R.point x A B) = R.point x (c * A) B := by
  ext i
  by_cases h : i = R.o <;> simp [scaling, onPart_apply, point, h, R.v_zero]

theorem ext_point {g h : Perm (ι → F)} (same : ∀ x A, g (R.point x A 0) = h (R.point x A 0)) : g = h :=
  Equiv.ext fun x => by simpa [point] using same x (x R.o)

theorem up_mul_scaling (t : F) (c : Fˣ) : R.up t * R.scaling c = R.scaling c * R.up (↑c⁻¹ * t) :=
  R.ext_point fun x A => by simp [up_point, scaling_point, mul_add, mul_assoc]

theorem down_mul_scaling (t : F) (c : Fˣ) : R.down t * R.scaling c = R.scaling c * R.down (c * t) :=
  R.ext_point fun x A => by simp [down_point, scaling_point, mul_assoc, mul_left_comm]

theorem isRootGroup_plus : IsRootGroup R.scaling.range R.plus R.up where
  mem _ := mem_adding_multiples _
  add := root_add _
  normal := by
    rintro _ ⟨c, rfl⟩
    exact mem_normalizer_of_slide (x := R.up) (fun _ => mem_adding_multiples _) (scale c⁻¹) (R.up_mul_scaling · c)
  transitive t ht := ⟨_, ⟨.mk0 t ht, rfl⟩, by simp [up_mul_scaling, ht]⟩

theorem isRootGroup_minus : IsRootGroup R.scaling.range R.minus R.down where
  mem _ := mem_adding_multiples _
  add := root_add _
  normal := by
    rintro _ ⟨c, rfl⟩
    exact mem_normalizer_of_slide (x := R.down) (fun _ => mem_adding_multiples _) (scale c) (R.down_mul_scaling · c)
  transitive t ht := ⟨_, ⟨.mk0 t⁻¹ (inv_ne_zero ht), rfl⟩, by rw [down_mul_scaling, Units.val_mk0, inv_mul_cancel₀ ht]⟩

/-! ## The factorisation -/

/-- `H` contains the invertible maps `x ↦ x + r ψ(x) v`, and they normalise `X₊` and the scalings. -/
theorem exists_middle {r : F} {γ : Fˣ} (hγ : γ = 1 + r * R.ψ R.v) :
    ∃ m ∈ R.group, m ∈ normalizer R.plus ∧ m ∈ normalizer R.scaling.range ∧
      ∀ x A B, m (R.point x A B) = R.point x A (B + r * (R.ψ x + B * R.ψ R.v)) := by
  have up (t : F) : R.up t ∈ R.group :=
    Subgroup.mem_sup_left (Subgroup.mem_sup_left ((R.isRootGroup_plus.mem _).2 ⟨t, rfl⟩))
  have down (t : F) : R.down t ∈ R.group :=
    Subgroup.mem_sup_left (Subgroup.mem_sup_right ((R.isRootGroup_minus.mem _).2 ⟨t, rfl⟩))
  obtain ⟨m, mem, value⟩ : ∃ m ∈ R.group, ∀ x A B, m (R.point x A B) = R.point x A (B + r * (R.ψ x + B * R.ψ R.v)) := by
    obtain ⟨t, ht⟩ : ∃ t, γ * t = r := ⟨_, mul_inv_cancel_left₀ γ.ne_zero r⟩
    refine ⟨R.down (-γ) * R.up (-t) * R.down 1 * R.scaling γ * R.up t,
      mul_mem (mul_mem (mul_mem (mul_mem (down _) (up _)) (down _)) (Subgroup.mem_sup_right ⟨γ, rfl⟩)) (up _),
      fun x A B => ?_⟩
    simp only [Perm.mul_apply, up_point, down_point, scaling_point]
    congr 1 <;> grind
  refine ⟨m, mem, mem_normalizer_of_slide R.isRootGroup_plus.mem (scale γ) fun t => R.ext_point fun x A => ?_,
    mem_normalizer_of_slide (x := R.scaling) (fun _ => Iff.rfl) (.refl _) fun c => R.ext_point fun x A => ?_, value⟩
  · simp only [Perm.mul_apply, up_point, value, scale_apply, hγ]
    congr 1; ring
  · simp only [Perm.mul_apply, scaling_point, value, Equiv.refl_apply]

variable {ξ : F} (hξ : ξ ≠ 0) (trace : R.ψ R.v = 1 - ξ) {k : Fˣ →* Perm (ι → F)}
  (hk : ∀ c x, k c x = x + ((c - 1) * (ξ * x R.o + R.ψ x)) • (Pi.single R.o 1 + R.v))
include hξ trace hk

/-- All but two of the scalings `k c` after the matrix factor through `X₋` and `X₊`. -/
theorem exists_factors {c : Fˣ} (one : (c : F) - 1 ≠ 0) (corner : 1 + (c - 1) * ξ ≠ 0) :
    ∃ m ∈ R.group, m ∈ normalizer R.plus ∧ m ∈ normalizer R.scaling.range ∧
      ∃ d ∈ R.scaling.range, ∃ d' ∈ R.scaling.range,
      d * k c = R.down 1 * R.up (ξ * (c - 1) ^ 2 / c) * m * d' := by
  have k_point (x : ι → F) (A : F) : k c (R.point x A 0) =
      R.point x (A + (c - 1) * (ξ * A + R.ψ x)) ((c - 1) * (ξ * A + R.ψ x)) := by
    rw [hk, ψ_point, point_apply]; ext; simp [point]; ring
  obtain ⟨r, hr⟩ : ∃ r, r * (1 + (c - 1) * ξ) = c - 1 := ⟨_, div_mul_cancel₀ _ corner⟩
  have c0 := c.ne_zero
  have r0 : r ≠ 0 := left_ne_zero_of_mul (hr ▸ one)
  have γ : (1 + r * (1 - ξ)) * (1 + (c - 1) * ξ) = c := by linear_combination (1 - ξ) * hr
  obtain ⟨m, mem, plus, scalings, value⟩ := R.exists_middle (r := r) (γ := .mk0 _ (left_ne_zero_of_mul (γ ▸ c0)))
    (by rw [trace]; rfl)
  refine ⟨m, mem, plus, scalings, _, ⟨.mk0 _ (mul_ne_zero r0 hξ), rfl⟩, _, ⟨.mk0 _ (mul_ne_zero one hξ), rfl⟩,
    R.ext_point fun x A => ?_⟩
  have t : ξ * (c - 1) ^ 2 / c * (1 + r * (1 - ξ)) = r * ξ * (c - 1) := by
    rw [div_mul_eq_mul_div, div_eq_iff c0]
    linear_combination -(ξ * (c - 1)) * hr
  simp only [Perm.mul_apply, k_point, up_point, down_point, scaling_point, value, Units.val_mk0, trace]
  congr 1
  · linear_combination ξ * A * hr - R.ψ x * t
  · linear_combination -R.ψ x * hr - R.ψ x * t

variable [CharP F 2]

theorem range_le_group : k.range ≤ R.group := by
  have generic {c : Fˣ} (corner : 1 + (c - 1) * ξ ≠ 0) : k c ∈ R.group := by
    obtain rfl | one := eq_or_ne c 1
    · exact k.map_one ▸ one_mem _
    obtain ⟨m, mem, -, -, d, hd, d', hd', e⟩ := R.exists_factors hξ trace hk (sub_ne_zero.2 (by simpa using one)) corner
    rw [eq_inv_mul_of_mul_eq e]
    refine mul_mem (inv_mem (Subgroup.mem_sup_right hd)) (mul_mem (mul_mem ?_ mem) (Subgroup.mem_sup_right hd'))
    exact Subgroup.mem_sup_left (mul_mem (Subgroup.mem_sup_right ((R.isRootGroup_minus.mem _).2 ⟨_, rfl⟩))
      (Subgroup.mem_sup_left ((R.isRootGroup_plus.mem _).2 ⟨_, rfl⟩)))
  rintro _ ⟨c, rfl⟩
  obtain corner | corner := ne_or_eq (1 + (c - 1) * ξ) 0
  · exact generic corner
  -- The one exception is the inverse of a scaling that is not an exception.
  rw [← inv_mem_iff, ← map_inv]
  refine generic fun corner' => ?_
  have same : (c : F) = ↑c⁻¹ := mul_right_cancel₀ hξ (by linear_combination corner - corner')
  have one : (c : F) = 1 := CharTwo.sq_inj.1 (by linear_combination c * same + c.mul_inv)
  simp [one] at corner

variable [Fintype ι] [Fintype F] [DecidableEq F]

/-- **Lemma 11.1(b).** -/
theorem cos_two_tori {p : ℝ} (hp : √(3 * Fintype.card F) + 3 ≤ p * (Fintype.card F - 1)) :
    CosLE R.group R.scaling.range k.range √p := by
  have units := Word.cast_card_units (F := F)
  have q1 : (0 : ℝ) < Fintype.card F - 1 := units ▸ Nat.cast_pos.2 Fintype.card_pos
  refine .of_sq_norm_avg_le le_sup_right (R.range_le_group hξ trace hk) (Real.sqrt_nonneg p) fun ρ f hf h0 => ?_
  have normal := (le_inf R.isRootGroup_plus.normal R.isRootGroup_minus.normal).trans
    (Subgroup.inf_normalizer_le_normalizer_sup _ _)
  rw [ρ.avg_sup normal, hf.avg_eq] at h0
  have two {s : Finset Fˣ} (a b : F) (h : ∀ c ∈ s, c = a ∨ c = b) : #s ≤ 2 :=
    (card_le_card_of_injOn (t := {a, b}) Units.val (fun c hc => by simpa using h c hc)
      Units.val_injective.injOn).trans card_le_two
  let exceptions : Finset Fˣ := {c | (c : F) - 1 = 0 ∨ 1 + (c - 1) * ξ = 0}
  have few : ∑ c ∈ exceptions, ⟪f, ρ (k c) f⟫ ≤ 2 * ‖f‖ ^ 2 := by
    refine (sum_le_sum fun c _ => real_inner_le_norm f _).trans ?_
    simp only [ρ.norm_map, ← sq, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (two 1 (1 - ξ⁻¹) fun c hc => ?_)) (sq_nonneg _)
    exact (mem_filter.1 hc).2.imp sub_eq_zero.1 fun h => by field_simp; linear_combination h
  have rest := R.isRootGroup_plus.sum_inner_le ρ (s := exceptionsᶜ) (t := fun c => ξ * (c - 1) ^ 2 / c) (k := k)
    (units ▸ Nat.cast_le.2 (card_le_univ _))
    (fun c _ => two c (c : F)⁻¹ fun c' hc' => by
      have same := (div_eq_div_iff c'.ne_zero c.ne_zero).1 (mem_filter.1 hc').2
      have zero : ((c' : F) - c) * (c' * c - 1) = 0 := mul_left_cancel₀ hξ (by linear_combination same)
      exact (mul_eq_zero.1 zero).imp sub_eq_zero.1 fun h => eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h))
    R.isRootGroup_minus R.cos_plus_minus
    (fun c hc => by
      obtain ⟨one, corner⟩ := not_or.1 fun h => mem_compl.1 hc (mem_filter.2 ⟨mem_univ c, h⟩)
      exact (R.exists_factors hξ trace hk one corner).imp fun _ h => h.2)
    hf h0
  have p0 : 0 ≤ p := le_of_mul_le_mul_right (by linarith [Real.sqrt_nonneg (3 * Fintype.card F)]) q1
  rw [Real.sq_sqrt p0, ← (ρ.isProjection _).inner_self, ρ.avg_range, real_inner_smul_right, inner_sum, units,
    inv_mul_le_iff₀ q1, ← sum_add_sum_compl exceptions]
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖f‖)]

end Roots
end AESIndependence.AnySBox
