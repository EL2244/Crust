import Superquadratic.Definitions.Cylinder
/-!
# Distances and zones on the cylinder

A column is given by its zone and its offset within the zone. In these coordinates, every question about sites that are
less than a zone apart becomes linear arithmetic.
-/
namespace Superquadratic

/-- Two zones are equal or adjacent. -/
def Adjacent (z z' : Zone) : Prop := z = z' ∨ z' = z + 1 ∨ z = z' + 1

/-- A node of level t looks at regions of radius about ρ t. -/
def ρ (t : ℕ) : ℕ := 10 * 7 ^ t

theorem ρ_succ (t : ℕ) : ρ (t + 1) = 7 * ρ t := by unfold ρ; omega
theorem ρ_mono {t t' : ℕ} (h : t ≤ t') : ρ t ≤ ρ t' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
theorem ten_le_ρ (t : ℕ) : 10 ≤ ρ t := ρ_mono t.zero_le

variable [Parameters]

/-- No line looks farther than this. -/
def R : ℕ := ρ (s + 1)

theorem ten_mul_R_le_w : 10 * R ≤ w := by simp only [R, ρ, w, pow_add]; omega
theorem w_le_H : w ≤ H := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem seven_mul_ρ_le_R {t : ℕ} (h : t ≤ s) : 7 * ρ t ≤ R := ρ_succ t ▸ ρ_mono (Nat.succ_le_succ h)
theorem ten_le_R : 10 ≤ R := ten_le_ρ _

/-- The cylinder is much larger than the regions that lines look at. -/
theorem cylinder_large : 10 ≤ R ∧ 10 * R ≤ w ∧ w ≤ H := ⟨ten_le_R, ten_mul_R_le_w, w_le_H⟩

instance : Inhabited Site := ⟨⟨0, 0⟩⟩

/-- The number of sites. It does not depend on b. -/
def area : ℕ := width * (H + 1)

theorem card_site : Fintype.card Site = area := by simp [← Fintype.card_congr (proxy_equiv% Site), area]

namespace Site

/-! ## Distance -/

/-- The distance around the cylinder or the difference in height, whichever is larger. -/
def dist (x y : Site) : ℕ := max (y.column - x.column).valMinAbs.natAbs (Nat.dist x.height y.height)

@[simp] theorem dist_self (x : Site) : x.dist x = 0 := by simp [dist]
theorem height_le (x y : Site) : y.height.val ≤ x.height + x.dist y := by unfold dist Nat.dist; omega
theorem height_le' (x y : Site) : x.height.val ≤ y.height + x.dist y := by unfold dist Nat.dist; omega

theorem dist_comm (x y : Site) : x.dist y = y.dist x := by
  rw [dist, dist, ← neg_sub, ZMod.natAbs_valMinAbs_neg, Nat.dist_comm]

theorem exists_shift (x y : Site) : ∃ k : ℤ, k.natAbs ≤ x.dist y ∧ y.column = x.column + k :=
  ⟨(y.column - x.column).valMinAbs, le_max_left _ _, by simp⟩

theorem dist_le_of_shift {x y : Site} {d : ℕ} (k : ℤ) (shift : y.column = x.column + k) (short : k.natAbs ≤ d)
    (heights : x.height.val ≤ y.height + d ∧ y.height.val ≤ x.height + d) : x.dist y ≤ d := by
  have shortest : (y.column - x.column).valMinAbs.natAbs ≤ k.natAbs :=
    ZMod.natAbs_min_of_le_div_two width _ k (by simp [shift]) (ZMod.natAbs_valMinAbs_le _)
  unfold dist Nat.dist
  omega

theorem dist_triangle (x y z : Site) : x.dist z ≤ x.dist y + y.dist z := by
  obtain ⟨k, hk, xy⟩ := x.exists_shift y
  obtain ⟨l, hl, yz⟩ := y.exists_shift z
  have := x.height_le y; have := x.height_le' y; have := y.height_le z; have := y.height_le' z
  exact dist_le_of_shift (k + l) (by rw [yz, xy, Int.cast_add, add_assoc]) (by omega) (by omega)

theorem dist_right_le (x : Site) : x.dist x.right ≤ 1 := dist_le_of_shift 1 (by simp [right]) le_rfl (by simp [right])
theorem dist_up_le (x : Site) : x.dist x.up ≤ 1 := dist_le_of_shift 0 (by simp [up]) (by simp) (by simp [up]; omega)

/-! ## Zones -/

/-- The number of the site's column within its zone. The middle column has offset w. -/
def offset (x : Site) : ℕ := x.column.val % (2 * w + 1)

theorem offset_lt (x : Site) : x.offset < 2 * w + 1 := Nat.mod_lt _ (Nat.succ_pos _)

theorem column_eq (x : Site) : x.column = (x.zone.val * (2 * w + 1) + x.offset : ℕ) := by
  rw [zone, offset, Nat.div_add_mod', ZMod.natCast_zmod_val]

theorem coordinates_of_column {x : Site} {n i : ℕ} (hi : i < 2 * w + 1) (h : x.column = (n * (2 * w + 1) + i : ℕ)) :
    x.zone.val = n % 14 ∧ x.offset = i := by
  have val : x.column.val = (i + n * (2 * w + 1)) % (14 * (2 * w + 1)) := by rw [h, ZMod.val_natCast, add_comm]; rfl
  simp only [zone, offset, val, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, Nat.add_mul_mod_self_right,
    Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.zero_add, and_self]

/-- Moving at most a zone's width to the right stays in the zone or enters the next. -/
theorem coordinates_of_shift {x y : Site} {k : ℕ} (shift : y.column = x.column + k) (short : k ≤ 2 * w + 1) :
    (y.zone = x.zone ∧ y.offset = x.offset + k) ∨ (y.zone = x.zone + 1 ∧ y.offset + (2 * w + 1) = x.offset + k) := by
  rw [x.column_eq, ← Nat.cast_add, add_assoc] at shift
  have := x.offset_lt
  obtain stays | leaves := Nat.lt_or_ge (x.offset + k) (2 * w + 1)
  · have := coordinates_of_column stays shift
    exact .inl ⟨Fin.ext (by omega), this.2⟩
  · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le leaves
    rw [hi, ← add_assoc, ← Nat.succ_mul] at shift
    have := coordinates_of_column (by omega) shift
    exact .inr ⟨Fin.ext (by omega), by omega⟩

theorem coordinates_right (x : Site) : (x.right.zone = x.zone ∧ x.right.offset = x.offset + 1) ∨
    (x.right.zone = x.zone + 1 ∧ x.right.offset + (2 * w + 1) = x.offset + 1) :=
  coordinates_of_shift (by simp [right]) (by omega)

theorem coordinates_of_dist {x y : Site} (h : x.dist y ≤ 2 * w) :
    (y.zone = x.zone ∧ y.offset ≤ x.offset + x.dist y ∧ x.offset ≤ y.offset + x.dist y) ∨
    (y.zone = x.zone + 1 ∧ y.offset + (2 * w + 1) ≤ x.offset + x.dist y) ∨
    (x.zone = y.zone + 1 ∧ x.offset + (2 * w + 1) ≤ y.offset + x.dist y) := by
  obtain ⟨k, hk, shift⟩ := x.exists_shift y
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · obtain ⟨zone, _⟩ | ⟨zone, _⟩ := coordinates_of_shift (x := x) (y := y) (k := n) (by simp [shift]) (by omega)
    exacts [.inl ⟨zone, by omega⟩, .inr (.inl ⟨zone, by omega⟩)]
  · obtain ⟨zone, _⟩ | ⟨zone, _⟩ := coordinates_of_shift (x := y) (y := x) (k := n) (by simp [shift]) (by omega)
    exacts [.inl ⟨zone.symm, by omega⟩, .inr (.inr ⟨zone, by omega⟩)]

@[simp] theorem zone_up (x : Site) : x.up.zone = x.zone := rfl

theorem adjacent_zone {x y : Site} (h : x.dist y ≤ 2 * w) : Adjacent x.zone y.zone :=
  (coordinates_of_dist h).imp (·.1.symm) (.imp And.left And.left)

theorem eq_topMiddle_iff {x : Site} {z : Zone} : x = topMiddle z ↔ x.zone = z ∧ x.offset = w ∧ x.height.val = H := by
  constructor
  · rintro rfl
    have := coordinates_of_column (x := topMiddle z) (n := z) (i := w) (by omega) rfl
    exact ⟨Fin.ext (by omega), this.2, rfl⟩
  · rintro ⟨rfl, middle, top⟩
    exact Site.ext (by rw [x.column_eq, middle]; rfl) (Fin.ext top)

end Site

@[simp] theorem zone_topMiddle (z : Zone) : (topMiddle z).zone = z := (Site.eq_topMiddle_iff.1 rfl).1

end Superquadratic
