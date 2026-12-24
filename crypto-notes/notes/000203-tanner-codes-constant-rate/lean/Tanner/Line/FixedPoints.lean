import Mathlib
import Shared.Algebra.Groups.Actions

/-!
# Groups in which every element fixes one or two points

This is the count behind the classification of the finite groups of fractional linear maps. Every `g ≠ 1` shares two
units of weight equally among its fixed points, so the total weight is `2 |G| - 2`. An orbit of positive weight has
weight at least `|G| / 2`, and at least `|G|` if one of its points is the only fixed point of some element. So there is
room for one orbit of the second kind and at most one other, whose size is then determined and has to divide `|G|`.
-/

noncomputable section

namespace Tanner.Dickson
open Finset MulAction Classical

variable {G X : Type} [Group G] [MulAction G X] {g : G} {a b x : X}

variable (G X) in
/-- Every element other than `1` fixes one or two points. -/
structure FixesOneOrTwo : Prop where
  exists_fixed (g : G) : ∃ x : X, g • x = x
  eq_one {g : G} {x y z : X} : x ≠ y → x ≠ z → y ≠ z → g • x = x → g • y = y → g • z = z → g = 1

/-- `a` is the only fixed point of `g`. -/
def FixesOnly (g : G) (a : X) : Prop := ∀ x, g • x = x ↔ x = a

theorem FixesOnly.smul_eq (h : FixesOnly g a) : g • a = a := (h a).2 rfl

theorem FixesOnly.ne_one [Nontrivial X] (h : FixesOnly g a) : g ≠ 1 := by
  rintro rfl
  obtain ⟨x, hx⟩ := exists_ne a
  exact hx ((h x).1 (one_smul G x))

theorem FixesOnly.conj (h : FixesOnly g a) (k : G) : FixesOnly (k * g * k⁻¹) (k • a) := fun x => by
  rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul, h, inv_smul_eq_iff]

variable [Fintype G]

variable (G) in
/-- The elements whose only fixed point is `a`. -/
def parabolics (a : X) : Finset G := {g | FixesOnly g a}

@[simp] theorem mem_parabolics : g ∈ parabolics G a ↔ FixesOnly g a := by simp [parabolics]

variable (G) in
/-- A point receives one unit from each `g ≠ 1` that fixes it, and a second unit if `g` fixes nothing else. -/
def weight (a : X) : ℕ := #{g : G | g ≠ 1 ∧ g • a = a} + #(parabolics G a)

theorem weight_smul (k : G) (a : X) : weight G (k • a) = weight G a := by
  have le (k : G) (a : X) : weight G a ≤ weight G (k • a) := by
    refine add_le_add (card_le_card_of_injOn (k * · * k⁻¹) (fun g hg => ?_) (fun _ _ _ _ h => by simpa using h))
      (card_le_card_of_injOn (k * · * k⁻¹) (fun g hg => ?_) (fun _ _ _ _ h => by simpa using h))
    · obtain ⟨ne, fixes⟩ : g ≠ 1 ∧ g • a = a := by simpa using hg
      simp [mul_smul, fixes, mul_inv_eq_one, ne]
    · exact mem_parabolics.2 ((mem_parabolics.1 hg).conj k)
  exact le_antisymm (by simpa using le k⁻¹ (k • a)) (le k a)

/-- The orbit–stabilizer formula, with the identity counted separately. -/
theorem ncard_orbit_mul (a : X) : (orbit G a).ncard * (#{g : G | g ≠ 1 ∧ g • a = a} + 1) = Fintype.card G := by
  rw [← Nat.card_eq_fintype_card, ← ncard_orbit_mul_card_stabilizer G a,
    ← card_filter_smul_eq G (mem_orbit_self a), ← card_insert_of_notMem (a := 1) (by simp)]
  congr 2
  ext g
  by_cases h : g = 1 <;> simp [h]

variable [Fintype X]

variable (G) in
/-- The total weight of the orbit of `a`. -/
def orbitWeight (a : X) : ℕ := ∑ x, if orbit G x = orbit G a then weight G x else 0

theorem orbitWeight_eq_mul (a : X) : orbitWeight G a = (orbit G a).ncard * weight G a := by
  rw [orbitWeight, ← sum_filter, sum_congr rfl (g := fun _ => weight G a), sum_const, smul_eq_mul,
    ← Set.ncard_coe_finset]
  · simp [orbit_eq_iff]
  · intro x hx
    obtain ⟨k, rfl⟩ := orbit_eq_iff.1 (mem_filter.1 hx).2
    exact weight_smul k a

theorem orbitWeight_add_ncard (a : X) :
    orbitWeight G a + (orbit G a).ncard = Fintype.card G + (orbit G a).ncard * #(parabolics G a) := by
  rw [orbitWeight_eq_mul, weight, ← ncard_orbit_mul a]
  ring

/-- The orbit of the fixed point of a parabolic element has weight at least `|G|`. -/
theorem card_le_orbitWeight (h : FixesOnly g a) : Fintype.card G ≤ orbitWeight G a := by
  have := Nat.le_mul_of_pos_right (orbit G a).ncard (card_pos.2 ⟨g, mem_parabolics.2 h⟩)
  have := orbitWeight_add_ncard (G := G) a
  omega

variable [Nontrivial X]

/-- An orbit of positive weight has weight at least `|G| / 2`. -/
theorem card_le_two_mul_orbitWeight (h : weight G a ≠ 0) : Fintype.card G ≤ 2 * orbitWeight G a := by
  have : #(parabolics G a) ≤ #{g : G | g ≠ 1 ∧ g • a = a} := card_le_card fun g hg =>
    mem_filter.2 ⟨mem_univ g, (mem_parabolics.1 hg).ne_one, (mem_parabolics.1 hg).smul_eq⟩
  rw [orbitWeight_eq_mul, ← ncard_orbit_mul a, mul_left_comm]
  unfold weight at h ⊢
  exact Nat.mul_le_mul_left _ (by omega)

namespace FixesOneOrTwo

/-- The total weight is `2 |G| - 2`. -/
theorem sum_weight (H : FixesOneOrTwo G X) : ∑ x : X, weight G x + 2 = 2 * Fintype.card G := by
  have two_units (g : G) (ne : g ≠ 1) : #{x : X | g • x = x} + #{x : X | FixesOnly g x} = 2 := by
    obtain ⟨x, hx⟩ := H.exists_fixed g
    by_cases second : ∃ y, y ≠ x ∧ g • y = y
    · obtain ⟨y, hyx, hy⟩ := second
      have fixed : ({z | g • z = z} : Finset X) = {y, x} := by
        ext z
        have := H.eq_one (g := g) (x := z) (y := y) (z := x)
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        grind
      have not_only (z : X) : ¬FixesOnly g z := fun h => hyx (((h y).1 hy).trans ((h x).1 hx).symm)
      simp [fixed, not_only, hyx]
    · have fixed (y : X) : g • y = y ↔ x = y := by grind
      have only (y : X) : FixesOnly g y ↔ x = y := ⟨fun h => (h x).1 hx, fun h z => h ▸ (fixed z).trans eq_comm⟩
      simp [fixed, only, filter_eq]
  have by_elements : ∑ x : X, weight G x = ∑ g : G, (#{x : X | g ≠ 1 ∧ g • x = x} + #{x : X | FixesOnly g x}) := by
    simp only [weight, parabolics, card_filter, ← sum_add_distrib]
    exact sum_comm
  have one (x : X) : ¬FixesOnly (1 : G) x := fun h => h.ne_one rfl
  rw [by_elements, ← sum_erase (a := 1) _ (by simp [one]), sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul,
    ← card_univ, ← card_erase_add_one (mem_univ (1 : G))]
  · ring
  · intro g hg
    simpa [ne_of_mem_erase hg] using two_units g (ne_of_mem_erase hg)

/-- The fixed points of all parabolic elements lie in one orbit. -/
theorem orbit_eq (H : FixesOneOrTwo G X) {g' : G} (ha : FixesOnly g a) (hb : FixesOnly g' b) :
    orbit G b = orbit G a := by
  by_contra ne
  have : orbitWeight G a + orbitWeight G b ≤ ∑ x : X, weight G x := by
    simp only [orbitWeight, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by grind
  have := card_le_orbitWeight ha
  have := card_le_orbitWeight hb
  have := H.sum_weight
  omega

/-- If `a` is the only fixed point of `r + 1` elements, and its orbit has size `n`, then `r n + 2` divides `|G|`. -/
theorem dvd_card (H : FixesOneOrTwo G X) {r : ℕ} (hr : #(parabolics G a) = r + 1) :
    (orbit G a).ncard * r + 2 ∣ Fintype.card G := by
  obtain ⟨g, hg⟩ := card_pos.1 (show 0 < #(parabolics G a) by omega)
  have total := H.sum_weight
  have first := orbitWeight_add_ncard (G := G) a
  rw [hr, Nat.mul_succ] at first
  by_cases other : ∃ b, orbit G b ≠ orbit G a ∧ weight G b ≠ 0
  · obtain ⟨b, hba, hb⟩ := other
    -- There is no room for a third orbit of positive weight.
    have no_third (c : X) (hca : orbit G c ≠ orbit G a) (hcb : orbit G c ≠ orbit G b) : weight G c = 0 := by
      by_contra hc
      have : orbitWeight G a + orbitWeight G b + orbitWeight G c ≤ ∑ x : X, weight G x := by
        simp only [orbitWeight, ← sum_add_distrib]
        exact sum_le_sum fun x _ => by grind
      have := card_le_two_mul_orbitWeight hb
      have := card_le_two_mul_orbitWeight hc
      omega
    have split : ∑ x : X, weight G x = orbitWeight G a + orbitWeight G b := by
      simp only [orbitWeight, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by grind
    -- So the second orbit has size `r n + 2`.
    have none : parabolics G b = ∅ := eq_empty_of_forall_notMem fun g' hg' =>
      hba (H.orbit_eq (mem_parabolics.1 hg) (mem_parabolics.1 hg'))
    have second := orbitWeight_add_ncard (G := G) b
    rw [none, card_empty, mul_zero] at second
    rw [show (orbit G a).ncard * r + 2 = (orbit G b).ncard by omega]
    exact ⟨_, (ncard_orbit_mul b).symm⟩
  · have : ∑ x : X, weight G x = orbitWeight G a := sum_congr rfl fun x _ => by grind
    exact ⟨1, by omega⟩

end FixesOneOrTwo

end Tanner.Dickson
