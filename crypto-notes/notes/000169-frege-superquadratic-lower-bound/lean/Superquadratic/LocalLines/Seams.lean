import Superquadratic.Hiding.States
import Superquadratic.Noticing.Locality
import Superquadratic.LocalLines.Definitions
/-!
# A covered expression cannot see the seams between the zones

A pair extends to a state for every zone, so that each site can be shown the version of its own zone. The fourteen states
cannot all be compatible. But an atom flips above the bottom only in the two zones that cover it, and around these the
states are compatible. So the atom behaves as if it were shown one consistent labeling.
-/
namespace Superquadratic.World
variable [Parameters] {W : World} {I : Finset Index} {E : Expression Variable} {α : Atom Variable}
  {ζ ζ' : State} {x y : Site}

/-- Near the bottom, an atom flips in every version as it does on λ₀. -/
theorem flips_version_of_low (level : α.level ≤ s) (low : x.height.val ≤ R) :
    W.scene.Flips α (W.version ζ) x ↔ W.scene.Flips α W.scene.planted x :=
  Scene.flips_congr level fun y hy => tile_version_of_low (by have := x.height_le y; omega)

/-- Two states are equal, or compatible in one order or the other. -/
def Linked (W : World) (ζ ζ' : State) : Prop := ζ = ζ' ∨ Compatible W.renumbered ζ ζ' ∨ Compatible W.renumbered ζ' ζ

/-- Linked states cause the same flips near both their zones. -/
theorem Linked.flips_iff (h : W.Linked ζ ζ') (level : α.level ≤ s) (hx : x.zone = ζ.zone) (hy : y.zone = ζ'.zone)
    (near : x.dist y ≤ R) : W.scene.Flips α (W.version ζ) y ↔ W.scene.Flips α (W.version ζ') y := by
  refine Scene.flips_congr level fun z hz => ?_
  have := x.dist_triangle y z
  obtain rfl | forward | backward := h
  · rfl
  · exact forward.tile_eq hx hy (by omega) (by omega)
  · exact (backward.tile_eq hy hx (by omega) (by omega)).symm

/-- A state continues into each adjacent zone. -/
theorem exists_linked (W : World) {z : Zone} (adjacent : Adjacent ζ.zone z) : ∃ P, W.Linked ζ ⟨z, ζ.index, P⟩ := by
  obtain rfl | next | previous := adjacent
  · exact ⟨ζ.sum, .inl rfl⟩
  · exact ⟨_, .inr (.inl ⟨next, rfl⟩)⟩
  · exact ⟨ζ.sum - entry W.renumbered z ζ.index, .inr (.inr ⟨previous, (sub_add_cancel _ _).symm⟩)⟩

/-- An I-state for every zone, which extends the pair (ζ, ζ') and continues it compatibly on both sides. -/
structure Extension (W : World) (I : Finset Index) (ζ ζ' : State) where
  state : Zone → State
  zone_eq : ∀ z, (state z).zone = z
  index_mem : ∀ z, (state z).index ∈ I
  left_eq : state ζ.zone = ζ
  right_eq : state (ζ.zone + 1) = ζ'
  linked : ∀ z z', z = ζ.zone ∨ z = ζ.zone + 1 → Adjacent z z' → W.Linked (state z) (state z')

theorem IsPair.nonempty_extension (pair : W.IsPair I ζ ζ') : Nonempty (W.Extension I ζ ζ') := by
  have next := pair.compatible.zone_eq
  have distinct : ζ.zone ≠ ζ'.zone := fun same => by rw [Fin.ext_iff] at same next; omega
  have (z : Zone) : ∃ ξ : State, ξ.zone = z ∧ ξ.index ∈ I ∧ (z = ζ.zone → ξ = ζ) ∧ (z = ζ'.zone → ξ = ζ') ∧
      (Adjacent ζ.zone z → W.Linked ζ ξ) ∧ (Adjacent ζ'.zone z → W.Linked ζ' ξ) := by
    by_cases left : z = ζ.zone
    · exact ⟨ζ, left.symm, pair.left_mem, fun _ => rfl, fun right => (distinct (left ▸ right)).elim,
        fun _ => .inl rfl, fun _ => .inr (.inr pair.compatible)⟩
    by_cases right : z = ζ'.zone
    · exact ⟨ζ', right.symm, pair.right_mem, (absurd · left), fun _ => rfl, fun _ => .inr (.inl pair.compatible),
        fun _ => .inl rfl⟩
    suffices ∃ j ∈ I, ∃ P, (Adjacent ζ.zone z → W.Linked ζ ⟨z, j, P⟩) ∧ (Adjacent ζ'.zone z → W.Linked ζ' ⟨z, j, P⟩) from
      let ⟨j, hj, P, h⟩ := this
      ⟨⟨z, j, P⟩, rfl, hj, (absurd · left), (absurd · right), h⟩
    by_cases before : Adjacent ζ.zone z
    · obtain ⟨P, h⟩ := W.exists_linked before
      refine ⟨_, pair.left_mem, P, fun _ => h, fun after => ?_⟩
      simp only [Adjacent, Fin.ext_iff] at next left right before after
      omega
    by_cases after : Adjacent ζ'.zone z
    · obtain ⟨P, h⟩ := W.exists_linked after
      exact ⟨_, pair.right_mem, P, (absurd · before), fun _ => h⟩
    · exact ⟨_, pair.left_mem, 0, (absurd · before), (absurd · after)⟩
  choose state zone_eq index_mem left_eq right_eq left_linked right_linked using this
  refine ⟨state, zone_eq, index_mem, left_eq _ rfl, right_eq _ next.symm, ?_⟩
  rintro _ z (rfl | rfl) adjacent
  · rw [left_eq _ rfl]
    exact left_linked z adjacent
  · rw [right_eq _ next.symm]
    exact right_linked z (next ▸ adjacent)

/-- Above the bottom, a covered expression notices I-states only in the two covering zones. -/
theorem Covers.zone_of_notices {z : Zone} (covers : W.Covers I z E) (hx : x.zone = ζ.zone) (index : ζ.index ∈ I)
    (high : R < x.height.val) (notices : W.scene.Notices E (W.version ζ) x) : x.zone = z ∨ x.zone = z + 1 :=
  let ⟨α, hα, flips⟩ := notices
  hx ▸ covers ζ.zone ⟨α, hα, ζ.index, index, ζ.sum, x, hx, high, flips⟩

namespace Extension
variable (e : W.Extension I ζ ζ')

/-- Each site is shown the version of its own zone. -/
def shown (x : Site) : Labeling := W.version (e.state x.zone)

/-- The seams are invisible: an atom of a covered expression flips at y in the same way whether it is shown the version of
y or that of a site nearby. -/
theorem seamless (covers : W.Covers I ζ.zone E) (hα : α ∈ E.atoms) (level : α.level ≤ s) (near : x.dist y ≤ R) :
    W.scene.Flips α (e.shown x) y ↔ W.scene.Flips α (e.shown y) y := by
  have adjacent : Adjacent x.zone y.zone := Site.adjacent_zone (by have := ten_mul_R_le_w; omega)
  obtain low | high := le_or_gt y.height.val R
  · exact (flips_version_of_low level low).trans (flips_version_of_low level low).symm
  by_cases inside : y.zone = ζ.zone ∨ y.zone = ζ.zone + 1
  · have linked := e.linked y.zone x.zone inside (adjacent.imp Eq.symm Or.symm)
    exact Linked.flips_iff (linked.imp Eq.symm Or.symm) level (e.zone_eq _).symm (e.zone_eq _).symm near
  · -- Outside the covering zones the atom flips in no I-state at all.
    obtain ⟨P, linked⟩ := W.exists_linked (ζ := e.state x.zone) (z := y.zone) (by rwa [e.zone_eq])
    refine (linked.flips_iff level (e.zone_eq _).symm rfl near).trans (iff_of_false (fun flips => ?_) fun flips => ?_)
    · exact inside (covers.zone_of_notices (ζ := ⟨y.zone, _, P⟩) rfl (e.index_mem x.zone) high ⟨α, hα, flips⟩)
    · exact inside (covers.zone_of_notices (e.zone_eq _).symm (e.index_mem _) high ⟨α, hα, flips⟩)

/-- The pair negates an atom exactly if it flips at some site in the version of that site. This holds for every atom that
flips only where a covered expression notices, such as the atoms of that expression and its bracket. -/
theorem pairValue_eq (covers : W.Covers I ζ.zone E) (level : α.level ≤ s)
    (within : ∀ l x, W.scene.Flips α l x → W.scene.Notices E l x) :
    W.pairValue ζ ζ' α = negateOn (W.scene.flipping e.shown) W.scene.base α := by
  have next : ζ'.zone = ζ.zone + 1 := (congrArg State.zone e.right_eq).symm.trans (e.zone_eq _)
  have left {x : Site} (hx : x.zone = ζ.zone) : e.shown x = W.version ζ := by rw [shown, hx, e.left_eq]
  have right {x : Site} (hx : x.zone = ζ'.zone) : e.shown x = W.version ζ' := by rw [shown, hx, next, e.right_eq]
  refine negateOn_congr ⟨?_, fun ⟨x, flips⟩ => ?_⟩ rfl
  · rintro (⟨x, low, flips⟩ | ⟨x, hx, -, flips⟩ | ⟨x, hx, -, flips⟩)
    exacts [⟨x, (flips_version_of_low level low).2 flips⟩, ⟨x, by rwa [left hx]⟩, ⟨x, by rwa [right hx]⟩]
  obtain low | high := le_or_gt x.height.val R
  · exact .inl ⟨x, low, (flips_version_of_low level low).1 flips⟩
  obtain hx | hx := covers.zone_of_notices (e.zone_eq _).symm (e.index_mem _) high (within _ _ flips)
  · exact .inr (.inl ⟨x, hx, high, left hx ▸ flips⟩)
  · exact .inr (.inr ⟨x, next ▸ hx, high, right (next ▸ hx) ▸ flips⟩)

end Extension
end Superquadratic.World
