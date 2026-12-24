import Shared.Algebra.Groups.FreeGroup

/-!
# The letters that a relator needs

A relator matters only up to conjugacy, so the letters that count are those that occur in all of its conjugates. They form
its support. Some conjugate uses no other letters, and this fact spares us any mention of cyclically reduced words.
-/

namespace TwoRelators.Magnus

open FreeGroup

variable {X Z G : Type} [Group G] {Y Y' : Set X} {r u : FreeGroup X} {x : X}

/-- The subgroup of the words in the letters `Y`. -/
def span (Y : Set X) : Subgroup (FreeGroup X) := .closure (of '' Y)

theorem of_mem_span (h : x ∈ Y) : of x ∈ span Y := Subgroup.subset_closure ⟨x, h, rfl⟩

theorem span_mono (h : Y ⊆ Y') : span Y ≤ span Y' := Subgroup.closure_mono (Set.image_mono h)

theorem mem_span_univ (u : FreeGroup X) : u ∈ span .univ := by simp [span]

@[elab_as_elim]
theorem span_induction {P : FreeGroup X → Prop} (hu : u ∈ span Y) (one : P 1) (letter : ∀ x ∈ Y, P (of x))
    (mul : ∀ u v, P u → P v → P (u * v)) (inv : ∀ u, P u → P u⁻¹) : P u :=
  Subgroup.closure_induction (p := fun u _ => P u) (by rintro _ ⟨x, hx, rfl⟩; exact letter x hx) one
    (fun u v _ _ => mul u v) (fun u _ => inv u) hu

theorem map_mem_of_span (φ : FreeGroup X →* G) {K : Subgroup G} (hu : u ∈ span Y) (h : ∀ x ∈ Y, φ (of x) ∈ K) :
    φ u ∈ K :=
  (Subgroup.closure_le (K.comap φ)).2 (Set.forall_mem_image.2 h) hu

theorem map_eq_of_span (φ ψ : FreeGroup X →* G) (hu : u ∈ span Y) (h : ∀ x ∈ Y, φ (of x) = ψ (of x)) : φ u = ψ u :=
  MonoidHom.eqOn_closure (Set.forall_mem_image.2 h) hu

open Classical in
/-- Deletes the letters that are not in `Y`. -/
noncomputable def restrict (Y : Set X) : FreeGroup X →* FreeGroup X := lift fun x => if x ∈ Y then of x else 1

theorem restrict_mem (hu : u ∈ span Y') : restrict Y u ∈ span (Y ∩ Y') :=
  map_mem_of_span _ hu fun x hx => by
    by_cases h : x ∈ Y <;> simp [restrict, h]
    exact of_mem_span ⟨h, hx⟩

theorem mem_span_iff : u ∈ span Y ↔ restrict Y u = u :=
  ⟨fun hu => map_eq_of_span _ (.id _) hu fun x hx => by simp [restrict, hx],
    fun h => h ▸ span_mono Set.inter_subset_left (restrict_mem (mem_span_univ u))⟩

/-! ## Up to conjugacy -/

theorem map_eq_one_of_isConj (φ : FreeGroup X →* G) (h : IsConj u r) (hu : φ u = 1) : φ r = 1 :=
  isConj_one_right.1 (hu ▸ φ.map_isConj h)

/-- `r` is conjugate to a word in the letters `Y`. -/
def ConjInto (r : FreeGroup X) (Y : Set X) : Prop := ∃ u ∈ span Y, IsConj u r

theorem ConjInto.mono (h : Y ⊆ Y') : ConjInto r Y → ConjInto r Y'
  | ⟨u, hu, hr⟩ => ⟨u, span_mono h hu, hr⟩

theorem ConjInto.inter : ConjInto r Y → ConjInto r Y' → ConjInto r (Y ∩ Y')
  | ⟨u, hu, hur⟩, ⟨v, hv, hvr⟩ =>
    have : IsConj (restrict Y v) u := mem_span_iff.1 hu ▸ (restrict Y).map_isConj (hvr.trans hur.symm)
    ⟨_, restrict_mem hv, this.trans hur⟩

/-- The letters that occur in every conjugate of `r`. -/
def support (r : FreeGroup X) : Set X := {z | ¬ConjInto r {z}ᶜ}

theorem exists_mem_span_list (r : FreeGroup X) : ∃ l : List X, r ∈ span {x | x ∈ l} :=
  r.induction_on ⟨[], one_mem _⟩ (fun x => ⟨[x], of_mem_span (by simp)⟩) (fun _ ⟨l, h⟩ => ⟨l, inv_mem h⟩)
    fun _ _ ⟨l, h⟩ ⟨l', h'⟩ =>
      ⟨l ++ l', mul_mem (span_mono (fun _ => List.mem_append_left l') h) (span_mono (fun _ => List.mem_append_right l) h')⟩

theorem support_subset_iff : support r ⊆ Y ↔ ConjInto r Y := by
  refine ⟨fun h => ?_, fun h z hz => by_contra fun hY => hz (h.mono fun x hx (e : x = z) => hY (e ▸ hx))⟩
  -- The letters that are not needed can be removed one at a time.
  have remove (l : List X) : ConjInto r {x | x ∈ l → x ∈ support r} := by
    induction l with
    | nil => exact .mono (Y := .univ) (by simp) ⟨r, mem_span_univ r, .refl r⟩
    | cons z l ih =>
      by_cases hz : z ∈ support r
      · exact ih.mono fun x hx hl => (List.mem_cons.1 hl).elim (· ▸ hz) hx
      · exact (ih.inter (not_not.1 hz)).mono fun x hx hl => hx.1 ((List.mem_cons.1 hl).resolve_left hx.2)
  obtain ⟨l, hl⟩ := exists_mem_span_list r
  exact ((remove l).inter ⟨r, hl, .refl r⟩).mono fun x hx => h (hx.1 hx.2)

theorem support_subset (h : r ∈ span Y) : support r ⊆ Y := support_subset_iff.2 ⟨r, h, .refl r⟩

theorem support_finite (r : FreeGroup X) : (support r).Finite :=
  have ⟨l, h⟩ := exists_mem_span_list r
  l.finite_toSet.subset (support_subset h)

/-- A letter that the image of `r` needs occurs in the image of a letter that `r` needs. -/
theorem exists_mem_support (φ : FreeGroup X →* FreeGroup Z) {z : Z} (hz : z ∈ support (φ r)) :
    ∃ x ∈ support r, φ (of x) ∉ span {z}ᶜ := by
  by_contra h
  obtain ⟨u, hu, hr⟩ := support_subset_iff.1 (subset_refl (support r))
  exact hz ⟨φ u, map_mem_of_span φ hu fun x hx => not_not.1 fun hφ => h ⟨x, hx, hφ⟩, φ.map_isConj hr⟩

theorem support_map_subset (f : X → Z) (r : FreeGroup X) : support (map f r) ⊆ f '' support r := fun _ hz =>
  have ⟨x, hx, h⟩ := exists_mem_support (map f) hz
  ⟨x, hx, by_contra fun ne => h (map.of (f := f) ▸ of_mem_span ne)⟩

end TwoRelators.Magnus
