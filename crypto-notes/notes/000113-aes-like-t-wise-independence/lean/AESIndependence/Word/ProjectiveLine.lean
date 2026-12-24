import AESIndependence.Word.Moebius
import AESIndependence.Word.Scalings

/-!
# The projective line

The line is `Option F`, and `none` is the point at infinity. The flip of the line differs from the inversion in the
S-box only in exchanging zero with infinity. Möbius transformations take any three points to any three points, but from
32 field elements on they do not take any set of four points to any other.
-/

noncomputable section
namespace AESIndependence.Word
open Equiv Finset

variable {F : Type}

/-- A permutation of the field, as a permutation of the line that fixes infinity. -/
def toLine : Perm F →* Perm (Option F) :=
  MonoidHom.mk' optionCongr fun g h => Equiv.ext fun x => by cases x <;> rfl

@[simp] theorem toLine_none (g : Perm F) : toLine g none = none := rfl

@[simp] theorem toLine_some (g : Perm F) (x : F) : toLine g (some x) = some (g x) := rfl

theorem toLine_injective : Function.Injective (toLine (F := F)) := optionCongr_injective

theorem exists_toLine_eq {π : Perm (Option F)} (h : π none = none) : ∃ g, toLine g = π := by
  classical exact ⟨removeNone π, (map_equiv_removeNone π).trans (by rw [h, swap_self]; rfl)⟩

variable [Field F] [DecidableEq F]

variable (F) in
/-- The map `z ↦ 1 / z` of the line. -/
def lineFlip : Perm (Option F) := toLine (inversion F) * swap none (some 0)

@[simp] theorem lineFlip_none : lineFlip F none = some 0 := by simp [lineFlip]

theorem lineFlip_some (x : F) : lineFlip F (some x) = if x = 0 then none else some x⁻¹ := by
  by_cases h : x = 0 <;> simp [lineFlip, swap_apply_def, h]

variable [CharP F 2]

variable (F) in
/-- `PGL₂`, acting on the line. -/
def line : Moebius F (Perm (Option F)) where
  shift u := toLine (addKey u)
  torus := MonoidHom.mk' (fun c => toLine (scale (c * c))) fun c d => by
    rw [← map_mul, ← map_mul, mul_mul_mul_comm]
  flip := lineFlip F
  shift_add u v := by rw [addKey_add, map_mul]
  flip_mul_flip := Equiv.ext fun
    | none => by simp [lineFlip_some]
    | some x => by by_cases h : x = 0 <;> simp [lineFlip_some, h]
  torus_mul_shift c u := Equiv.ext fun x => by cases x <;> simp [mul_add, mul_assoc]
  bruhat c := Equiv.ext fun x => by
    have hc := c.ne_zero
    obtain _ | x := x
    · simp [lineFlip_some]
    by_cases h0 : x = 0
    · simp [lineFlip_some, h0, CharTwo.add_self_eq_zero]
    by_cases h1 : x = (c : F)⁻¹
    · simp [lineFlip_some, h1, CharTwo.add_self_eq_zero]
    have h2 : x + (c : F)⁻¹ ≠ 0 := mt CharTwo.add_eq_zero.1 h1
    have h3 : x⁻¹ + c ≠ 0 := fun h => h1 (inv_eq_iff_eq_inv.1 (CharTwo.add_eq_zero.1 h))
    simp [lineFlip_some, h0, h2, h3]
    grind

@[simp] theorem line_shift (u : F) : (line F).shift u = toLine (addKey u) := rfl

@[simp] theorem line_flip : (line F).flip = lineFlip F := rfl

theorem line_torus (c : Fˣ) : (line F).torus c = toLine (scale (c * c)) := rfl

theorem exists_apply_eq_none : ∀ x : Option F, ∃ g ∈ (line F).group, g x = none
  | none => ⟨1, one_mem _, rfl⟩
  | some x => ⟨_, mul_mem (line F).flip_mem ((line F).shift_mem (-x)), by simp [lineFlip_some]⟩

variable [Fintype F]

theorem toLine_scale_mem (c : Fˣ) : toLine (scale c) ∈ (line F).group := by
  obtain ⟨d, rfl⟩ := mul_self_bijective.2 c
  exact (line F).torus_mem d

/-- Any three points can be taken to infinity, zero and one. -/
theorem exists_standard {x y z : Option F} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ g ∈ (line F).group, g x = none ∧ g y = some 0 ∧ g z = some 1 := by
  obtain ⟨g, hg, hx⟩ := exists_apply_eq_none x
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hx ▸ g.injective.ne xy.symm : g y ≠ none)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hx ▸ g.injective.ne xz.symm : g z ≠ none)
  have ne : b + -a ≠ 0 := fun h => yz (g.injective (by rw [ha, hb, add_neg_eq_zero.1 h]))
  exact ⟨_, mul_mem (mul_mem (toLine_scale_mem (Units.mk0 _ (inv_ne_zero ne))) ((line F).shift_mem (-a))) hg,
    by simp [hx, ha, hb, ne]⟩

/-- On any three points, a permutation of the line agrees with a Möbius transformation. -/
theorem exists_agree (π : Perm (Option F)) {s : Finset (Option F)} (hs : #s ≤ 3) :
    ∃ g ∈ (line F).group, ∀ x ∈ s, g x = π x := by
  obtain ⟨s', sub, three⟩ := exists_superset_card_eq hs
    (by have := Fintype.one_lt_card (α := F); rw [Fintype.card_option]; omega)
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.1 three
  obtain ⟨g, hg, gx, gy, gz⟩ := exists_standard xy xz yz
  obtain ⟨h, hh, hx, hy, hz⟩ := exists_standard (π.injective.ne xy) (π.injective.ne xz) (π.injective.ne yz)
  refine ⟨h⁻¹ * g, mul_mem (inv_mem hh) hg, fun w hw => Perm.inv_eq_iff_eq.2 ?_⟩
  obtain rfl | rfl | rfl : w = x ∨ w = y ∨ w = z := by simpa using sub hw
  exacts [gx.trans hx.symm, gy.trans hy.symm, gz.trans hz.symm]

/-- There are more sets of four points than Möbius transformations. -/
theorem exists_image_ne (hq : 32 ≤ Fintype.card F) (C : Finset (Option F)) :
    ∃ X : Finset (Option F), #X = 4 ∧ ∀ g ∈ (line F).group, C.image g ≠ X := by
  have fewer : #(univ.image fun p => C.image ((line F).normalForm p)) <
      #(powersetCard 4 (univ : Finset (Option F))) := by
    refine card_image_le.trans_lt ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hq
    have sets := Nat.descFactorial_eq_factorial_mul_choose (k + 33) 4
    rw [show (k + 33).descFactorial 4 = (k + 30) * ((k + 31) * ((k + 32) * ((k + 33) * 1))) from rfl,
      show Nat.factorial 4 = 24 from rfl] at sets
    simp only [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_units, hk]
    show (k + 33) * ((k + 32) * (k + 31)) < (k + 33).choose 4
    nlinarith [Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
  obtain ⟨X, hX, new⟩ := exists_mem_notMem_of_card_lt_card fewer
  refine ⟨X, (mem_powersetCard.1 hX).2, fun g hg e => ?_⟩
  obtain ⟨p, rfl⟩ := (line F).exists_normalForm hg
  exact new (mem_image.2 ⟨p, mem_univ _, e⟩)

end AESIndependence.Word
