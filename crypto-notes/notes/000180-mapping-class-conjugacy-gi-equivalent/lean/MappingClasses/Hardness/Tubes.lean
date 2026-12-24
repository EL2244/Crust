import Mathlib

/-!
# Spheres joined by twisted tubes

As in Section 2, a graph becomes a surface with a piece for each vertex and a tube for each edge. Our pieces are
spheres, where the paper's are tori. Each is also joined by a *neck* to one further sphere, the *hub*. The hub holds the
only puncture, so that the same surface serves when the puncture is filled in.

The fundamental group is free on a loop around each tube and a loop through it. A tube leaves a *hole* in a sphere at
each of its two ends. All the twists and exchanges that we need *slide* the holes along closed paths. Here they are only
endomorphisms of the free group. `Words` builds the surface, and `Twists` shows that the twists are Dehn twists on it.
-/

noncomputable section

namespace MappingClasses.Hardness

open Function Sum
open FreeGroup (of lift lift_apply_of ext_hom)

variable {V E : Type}

/-- The fundamental group of a surface with the tubes `E`. The generator `inl e` goes around the tube `e`, and `inr e`
goes through it. We also use `inl e` and `inr e` to name the holes at the first and the second end of the tube. -/
abbrev Loops (E : Type) : Type := FreeGroup (E ⊕ E)

/-- The loop around a hole. -/
def hole : E ⊕ E → Loops E
  | inl e => of (inl e)
  | inr e => of (inr e) * (of (inl e))⁻¹ * (of (inr e))⁻¹

/-- Slide each hole `h` along the path `w h`. -/
def slide (w : E ⊕ E → Loops E) : Loops E →* Loops E := lift fun h => w h * of h * (w (h.elim inl inl))⁻¹

section
variable (w w' : E ⊕ E → Loops E)

theorem slide_of (h : E ⊕ E) : slide w (of h) = w h * of h * (w (h.elim inl inl))⁻¹ := lift_apply_of

theorem slide_hole (h : E ⊕ E) : slide w (hole h) = w h * hole h * (w h)⁻¹ := by
  cases h <;> simp [hole, slide_of, mul_assoc]

theorem slide_comp : (slide w).comp (slide w') = slide fun h => slide w (w' h) * w h :=
  ext_hom _ _ fun h => by simp [slide_of, mul_assoc]

end

/-! ## The spheres and the hub

The hole `h` lies in `sphere h`. The list `holes` gives the order of the holes in each sphere, and `spheres` the order
of the spheres around the hub. -/

variable [DecidableEq V] (sphere : E ⊕ E → V) (holes : List (E ⊕ E)) (spheres : List V)

/-- The loop around the hole `h`, if it lies in the sphere `v`. -/
def holeIn (v : V) (h : E ⊕ E) : Loops E := if sphere h = v then hole h else 1

/-- The loop around the neck that joins the sphere `v` to the hub. -/
def neck (v : V) : Loops E := (holes.map (holeIn sphere v)).prod

/-- The loop around the puncture. -/
def rim : Loops E := (spheres.map (neck sphere holes)).prod

/-- If all the holes of a sphere move together, then its neck moves with them. -/
theorem apply_neck (φ : Loops E →* Loops E) {v : V} {u : Loops E}
    (together : ∀ h, sphere h = v → φ (hole h) = u * hole h * u⁻¹) :
    φ (neck sphere holes v) = u * neck sphere holes v * u⁻¹ := by
  unfold neck
  induction holes with
  | nil => simp
  | cons h holes ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, holeIn]
    split_ifs with mem
    · simp [together h mem, mul_assoc]
    · simp

/-! ## Twisting -/

variable (d : V ⊕ E ⊕ E → ℕ)

/-- We twist about the necks and about the holes. -/
def curve : V ⊕ E ⊕ E → Loops E := Sum.elim (neck sphere holes) hole

/-- The multitwist that twists `d k` times about the curve `k`. -/
def multitwist : Loops E →* Loops E :=
  slide fun h => neck sphere holes (sphere h) ^ d (inl (sphere h)) * hole h ^ d (inr h)

theorem multitwist_hole (h : E ⊕ E) : multitwist sphere holes d (hole h) =
    neck sphere holes (sphere h) ^ d (inl (sphere h)) * hole h *
      (neck sphere holes (sphere h) ^ d (inl (sphere h)))⁻¹ := by
  rw [multitwist, slide_hole, mul_assoc _ _ (hole h), (Commute.pow_self (hole h) (d (inr h))).eq]
  simp [mul_assoc]

theorem multitwist_neck (v : V) : multitwist sphere holes d (neck sphere holes v) = neck sphere holes v := by
  rw [apply_neck (u := neck sphere holes v ^ d (inl v)) _ _ _ fun h mem => mem ▸ multitwist_hole ..,
    (Commute.pow_self _ _).eq, mul_inv_cancel_right]

theorem multitwist_add (d' : V ⊕ E ⊕ E → ℕ) :
    multitwist sphere holes (d + d') = (multitwist sphere holes d).comp (multitwist sphere holes d') := by
  refine .trans (congrArg slide (funext fun h => ?_)) (slide_comp ..).symm
  rw [← multitwist, add_comm]
  simp only [map_mul, map_pow, multitwist_neck, multitwist_hole, conj_pow]
  simp [pow_add, mul_assoc]

theorem multitwist_zero : multitwist sphere holes 0 = .id _ := ext_hom _ _ fun h => by simp [multitwist, slide_of]

/-- The multitwist fixes the loop around the puncture. -/
theorem multitwist_rim : multitwist sphere holes d (rim sphere holes spheres) = rim sphere holes spheres := by
  simp only [rim, map_list_prod, List.map_map, comp_def, multitwist_neck]

end MappingClasses.Hardness
