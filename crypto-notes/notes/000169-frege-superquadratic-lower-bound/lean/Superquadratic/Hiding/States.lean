import Superquadratic.Hiding.Potentials
/-!
# The versions agree where they should (Lemma 9.3)

The versions of the planted labeling fit together at the bottom and along the borders between zones. Because the sum P
enters one digit at a time, only r of its values can be told apart near any one site.
-/
namespace Superquadratic
variable [Parameters] {T : Tables} {seed : Seed} {ζ ζ' : State} {x y : Site}

/-- **Lemma 9.3(a).** Near the bottom, every version has the tiles of λ₀. -/
theorem tile_version_of_low (low : x.height.val ≤ 3 * R) : tile (version T seed ζ) x = tile (planted seed) x := by
  refine tile_Λ_congr fun v close => ?_
  have := cylinder_large
  have := x.height_le v
  have not_top : v ≠ topMiddle ζ.zone := fun h => by have := Site.eq_topMiddle_iff.1 h; omega
  simp only [ite_eq_right not_top, firstDigits_low (show v.height.val < w by omega), add_zero, and_self]

/-- A site near two adjacent zones lies strictly between their middle columns. -/
theorem between_middles {x x' v : Site} (next : x'.zone = x.zone + 1) (near : x.dist v < w) (near' : x'.dist v < w) :
    PastMiddle x.zone v ∧ ¬PastMiddle x'.zone v ∧ v.offset ≠ w := by
  have := x.offset_lt; have := x'.offset_lt; have := v.offset_lt
  have place := Site.coordinates_of_dist (x := x) (y := v) (by omega)
  have place' := Site.coordinates_of_dist (x := x') (y := v) (by omega)
  simp only [pastMiddle_iff, Fin.ext_iff] at next place place' ⊢
  obtain h | h | h := place <;> obtain h' | h' | h' := place' <;> omega

/-- **Lemma 9.3(b).** Compatible states have the same tiles near the border between their zones. -/
theorem Compatible.tile_eq (h : Compatible (renumbered T seed) ζ ζ') {x x' : Site} (hx : x.zone = ζ.zone)
    (hx' : x'.zone = ζ'.zone) (near : x.dist y ≤ 2 * R) (near' : x'.dist y ≤ 2 * R) :
    tile (version T seed ζ) y = tile (version T seed ζ') y := by
  refine tile_Λ_congr fun v close => ?_
  have := cylinder_large
  have := x.dist_triangle y v
  have := x'.dist_triangle y v
  obtain ⟨past, before, off_middle⟩ :=
    between_middles (x := x) (x' := x') (v := v) (by rw [hx, hx', h.zone_eq]) (by omega) (by omega)
  rw [hx] at past
  rw [hx'] at before
  simp [Site.eq_topMiddle_iff, past, before, off_middle, h.sum_eq]

/-- Near x, every digit but the one that `digitNear` keeps has been introduced either everywhere or nowhere. -/
theorem firstDigits_other_digits {v : Site} (near : x.dist v ≤ R + 2) (P : Word) :
    firstDigits (v.height / w) (digitNear x P - P) = firstDigits (x.height / w) (digitNear x P - P) := by
  have := cylinder_large
  have band {h : ℕ} (below : h ≤ x.height + R + 2) (above : x.height + R + 2 ≤ h + w) :
      h / w ≤ (x.height + R + 2) / w ∧ (x.height + R + 2) / w ≤ h / w + 1 :=
    ⟨Nat.div_le_div_right below, (Nat.div_le_div_right above).trans_eq (Nat.add_div_right h (show 0 < w by omega))⟩
  have := x.height_le v
  have := x.height_le' v
  have := band (h := v.height) (by omega) (by omega)
  have := band (h := x.height) (by omega) (by omega)
  funext k
  by_cases seen : k / b + 1 = (x.height + R + 2) / w
  · simp [firstDigits, digitNear, seen]
  · exact if_congr (by omega) rfl rfl

/-- **Lemma 9.3(c).** Near a site, the tiles depend on P only through one digit, -/
theorem tile_version_digitNear (z : Zone) (j : Index) (P : Word) (near : x.dist y ≤ R) :
    tile (version T seed ⟨z, j, digitNear x P⟩) y = tile (version T seed ⟨z, j, P⟩) y := by
  refine tile_gauge (fun _ => firstDigits (x.height / w) (digitNear x P - P)) (fun _ => rfl) fun v close =>
    ⟨rfl, ?_, by rw [add_assoc, ZModModule.add_self, add_zero]⟩
  have := x.dist_triangle y v
  rw [← firstDigits_other_digits (v := v) (by omega), add_assoc, ← firstDigits_add]
  congr 2
  ring

/-- and a digit has r values. -/
theorem card_digitNear_le (x : Site) : (Finset.univ.image (digitNear x)).card ≤ r := by
  let repeated (digit : Fin b → Bit) : Word := fun k => if h : k % b < b then digit ⟨k % b, h⟩ else 0
  suffices sub : Finset.univ.image (digitNear x) ⊆ Finset.univ.image fun digit => digitNear x (repeated digit) from
    (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp [r]))
  refine Finset.image_subset_iff.2 fun P _ => Finset.mem_image.2 ?_
  let start := b * ((x.height + R + 2) / w - 1)
  refine ⟨fun i => if h : start + i < 21 * μ then P ⟨start + i, h⟩ else 0, Finset.mem_univ _, funext fun k => ?_⟩
  refine ite_congr rfl (fun seen => ?_) fun _ => rfl
  have b_pos : 0 < b := Nat.pos_of_ne_zero fun zero => by simpa [μ, zero] using k.pos
  have place : start + k % b = k := by simp only [start, ← seen, Nat.add_sub_cancel, Nat.div_add_mod]
  simp [repeated, Nat.mod_lt _ b_pos, place]

end Superquadratic
