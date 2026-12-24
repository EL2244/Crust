import FourSphere.KnotGroup.Relations

/-!
# The group `Π` (Definition 4.2)

The generators are those of the dials, together with `r` and `μ_V`. Each coupled meridian is replaced by the word that
it equals.
-/
namespace FourSphere

variable {G H : Type} [Group G] [Group H] {m : ℕ}

namespace Blocks

variable (c : Blocks m G) (φ : G →* H)

/-- The image of the blocks under a homomorphism. -/
def map : Blocks m H := ⟨fun J i => φ (c.dial J i), φ c.r, φ c.μV⟩

theorem mapsEncoding_map : MapsEncoding φ c (c.map φ) := ⟨rfl, fun _ _ _ _ => rfl⟩

theorem map_meridian (J : Block m) : φ (c.meridian J) = (c.map φ).meridian J := by
  cases J <;> first | rfl | exact (c.mapsEncoding_map φ).meridian nofun

theorem map_x (J : Block m) : φ (c.x J) = (c.map φ).x J := map_letter ..

theorem map_g (p : Parameters m) : φ (c.g p) = (c.map φ).g p := by
  simp only [g, map_mul, map_inv, map_zpow, (c.mapsEncoding_map φ).P]
  rfl

end Blocks

namespace KnotGroup

/-- The generators of `Π`. -/
inductive Generator (p : Parameters m) | dial (J : Block m) (i : ZMod (p.period J)) | r | μV

/-- The generators, as elements of the free group. -/
def free (p : Parameters m) : Blocks m (FreeGroup (Generator p)) := ⟨fun J i => .of (.dial J i), .of .r, .of .μV⟩

/-- The relators of `Π`. -/
inductive IsRelator (p : Parameters m) (c : Blocks m G) : G → Prop
  | dial (J i) : IsRelator p c (c.dial J i / (c.dial J (i + 1) * (c.dial J (i + 2))⁻¹))
  | shift (J i) : IsRelator p c (c.dial J i ^ᶜ c.meridian J / c.dial J (i + 1))
  | long : IsRelator p c (c.r / (c.x .V * c.x .V ^ᶜ c.g p))

end KnotGroup

/-- **The group `Π`.** -/
abbrev KnotGroup (p : Parameters m) : Type := PresentedGroup {w | KnotGroup.IsRelator p (KnotGroup.free p) w}

namespace KnotGroup

variable (p : Parameters m)

/-- The blocks of `Π`. -/
def blocks : Blocks m (KnotGroup p) := (free p).map (PresentedGroup.mk _)

theorem relations_iff (φ : FreeGroup (Generator p) →* G) :
    ((free p).map φ).Relations p ↔ ∀ w, IsRelator p (free p) w → φ w = 1 := by
  have long : φ ((free p).x .V * (free p).x .V ^ᶜ (free p).g p) =
      ((free p).map φ).x .V * ((free p).map φ).x .V ^ᶜ ((free p).map φ).g p := by
    rw [map_mul, map_conjBy, Blocks.map_x, Blocks.map_g]
  have eq (x y) : φ (x / y) = 1 ↔ φ x = φ y := by rw [map_div, div_eq_one]
  constructor
  · rintro R _ (⟨J, i⟩ | ⟨J, i⟩ | _) <;> rw [eq]
    · rw [map_mul, map_inv]; exact (R.block J).rel i
    · rw [map_conjBy, Blocks.map_meridian]; exact (R.block J).shifts i
    · exact R.long.trans long.symm
  · refine fun h => ⟨fun J => ⟨⟨fun i => ?_, fun {i j} dvd => ?_⟩, fun i => ?_⟩, ((eq ..).1 (h _ .long)).trans long⟩
    · exact ((eq ..).1 (h _ (.dial J i))).trans (map_mul_inv ..)
    · exact congrArg (fun i => φ (.of (.dial J i))) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 dvd).symm
    · rw [← Blocks.map_meridian]
      exact (map_conjBy ..).symm.trans ((eq ..).1 (h _ (.shift J i)))

theorem relations : (blocks p).Relations p := (relations_iff p _).2 fun _ => PresentedGroup.one_of_mem

theorem generated (S : Subgroup (KnotGroup p)) (dial : ∀ J i, (blocks p).dial J i ∈ S) (r : (blocks p).r ∈ S)
    (μV : (blocks p).μV ∈ S) (g) : g ∈ S := by
  refine PresentedGroup.generated_by _ S (fun | .dial J i => ?_ | .r => r | .μV => μV) g
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
  exact dial J i

/-- The group `Π` maps to every group in which its relations hold. -/
theorem exists_hom {c : Blocks m G} (R : c.Relations p) : ∃ φ : KnotGroup p →* G, (blocks p).map φ = c := by
  choose lift eq using fun J => ZMod.intCast_surjective (n := p.period J)
  let f : Generator p → G := fun | .dial J i => c.dial J (lift J i) | .r => c.r | .μV => c.μV
  have : (free p).map (FreeGroup.lift f) = c := by
    have (J : Block m) (i : ℤ) : c.dial J (lift J i) = c.dial J i :=
      (R.block J).periodic ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (eq J i).symm)
    simp [Blocks.map, free, f, this]
  exact ⟨PresentedGroup.toGroup ((relations_iff p _).1 (this ▸ R)), this⟩

end KnotGroup

end FourSphere
