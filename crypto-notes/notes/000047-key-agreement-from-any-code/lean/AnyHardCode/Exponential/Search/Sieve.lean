import AnyHardCode.Exponential.Search.Minors

/-! # Matching two codes piece by piece (Section 15.2)

We look for a mask `h` in a group `H` with `h • x = x'`. The search goes through the minors of `x` in order. It keeps a short
list of masks, one of which agrees with `h` on the current minors.

The paper recurses by halving, and computes with cosets. Here a plain loop is enough: it keeps one mask for each possible
image of the three sets of columns that define the current minors. And since the solver may depend on `x`, all coset
representatives can be written down in advance, so there is no need for algorithms on permutation groups. -/

noncomputable section
namespace AnyHardCode.Sieve
open Finset MulAction
open scoped Pointwise

/-! ## Orbits -/

section
variable (G : Type) {X Y : Type} [Group G] [Finite G] [MulAction G X] [MulAction G Y]

/-- One element of the group for each image of `y`. -/
theorem exists_representatives (y : X) : ∃ l : List G, l.length = (orbit G y).ncard ∧ ∀ h : G, ∃ g ∈ l, g • y = h • y := by
  have : Fintype (orbit G y) := (Set.finite_range _).fintype
  choose g takes using fun z : orbit G y => z.2
  exact ⟨univ.toList.map g, by simp, fun h => ⟨g ⟨_, h, rfl⟩, List.mem_map_of_mem (by simp), takes _⟩⟩

/-- To count the images of `z`, count those of `y`, and then those of `z` while `y` is fixed. -/
theorem ncard_orbit_le_mul (y : X) (z : Y) : (orbit G z).ncard ≤ (orbit G y).ncard * (orbit (stabilizer G y) z).ncard := by
  simp only [← index_stabilizer]
  grw [Subgroup.index_antitone (inf_le_left (b := stabilizer G y)), ← Subgroup.relIndex_mul_index inf_le_right,
    Subgroup.inf_relIndex_right, mul_comm]
  rfl

end

/-! ## The search -/

variable {F : Type} [Field F] {n : ℕ}

/-- A mask moves a set of columns as its permutation does. -/
scoped instance : MulAction (Mask F n) (Finset (Fin n)) := .compHom _ (.mk' Mask.perm Mask.mul_perm)

theorem smul_columns (g : Mask F n) (U : Finset (Fin n)) : g • U = g.perm • U := rfl

/-- A place in the search. The frame `(U', U, V)` stands for the minors at `(U', ∅)` and at `(U, V)`. -/
abbrev Frame (n : ℕ) : Type := Finset (Fin n) × Finset (Fin n) × Finset (Fin n)

/-- The two minors of a frame. -/
def view (x : Code F n) (f : Frame n) : Code F n × Code F n := (minor x f.1 ∅, minor x f.2.1 f.2.2)

theorem smul_view (g : Mask F n) (x : Code F n) (f : Frame n) : g • view x f = view (g • x) (g • f) := by
  simp [view, smul_minor, smul_columns]

/-- One stage of the search: a frame, the corrections to try, and the possible images of the frame. -/
abbrev Stage (F : Type) [Field F] (n : ℕ) : Type := Frame n × List (Mask F n) × List (Frame n)

open Classical in
/-- Correct each candidate in all ways. For each image of the frame, keep one candidate that matches the minors. -/
def sift (x x' : Code F n) (s : Stage F n) (candidates : List (Mask F n)) : List (Mask F n) :=
  let (frame, corrections, images) := s
  images.filterMap fun image =>
    (candidates.flatMap fun r => corrections.map (r * ·)).find? fun r => r • view x frame = view x' image

section
variable {x x' : Code F n} {f f' : Frame n} {corrections candidates : List (Mask F n)} {images : List (Frame n)}
  {g r m : Mask F n}

theorem corrected_of_mem_sift (kept : g ∈ sift x x' (f, corrections, images) candidates) :
    ∃ r ∈ candidates, ∃ m ∈ corrections, r * m = g := by
  obtain ⟨_, -, found⟩ := List.mem_filterMap.1 kept
  simpa using List.mem_of_find?_eq_some found

theorem exists_mem_sift (hr : r ∈ candidates) (hm : m ∈ corrections) (image : f' ∈ images)
    (passes : (r * m) • view x f = view x' f') :
    ∃ g ∈ sift x x' (f, corrections, images) candidates, g • view x f = view x' f' := by
  classical
  obtain ⟨g, found⟩ := Option.isSome_iff_exists.1 <| (List.find?_isSome (p := fun g : Mask F n => g • view x f = view x' f')).2
    ⟨r * m, List.mem_flatMap_of_mem (f := fun r => corrections.map (r * ·)) hr (List.mem_map_of_mem hm), by simpa⟩
  exact ⟨g, List.mem_filterMap.2 ⟨f', image, found⟩, by simpa using List.find?_some found⟩

end

/-- The candidates after some stages, which are listed from last to first. -/
def run (x x' : Code F n) : List (Stage F n) → List (Mask F n)
  | [] => [1]
  | s :: earlier => sift x x' s (run x x' earlier)

/-- After at most `T` stages of size at most `M`, some candidate moves the minors of the frame `f` as the unknown mask does. -/
def Reaches (x : Code F n) (H : Subgroup (Mask F n)) (M T : ℕ) (f : Frame n) : Prop :=
  ∃ stages : List (Stage F n), stages.length ≤ T ∧ (∀ s ∈ stages, s.2.1.length ≤ M ∧ s.2.2.length ≤ M) ∧
    ∀ h ∈ H, (∀ r ∈ run x (h • x) stages, r ∈ H) ∧ ∃ r ∈ run x (h • x) stages, r • view x f = h • view x f

variable {x : Code F n} {f f' : Frame n} {H : Subgroup (Mask F n)} {A B M T : ℕ}

theorem Reaches.mono {T' : ℕ} (h : Reaches x H M T f) (le : T ≤ T') : Reaches x H M T' f :=
  h.imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem Reaches.start : Reaches x H M 0 (∅, ∅, ∅) :=
  ⟨[], by simp [run, view, minor_self, Mask.smul_wordsOn, -wordsOn_empty]⟩

/-- One more stage reaches `f'` if that frame has few images, and the masks that fix it and the old minors take the new minors
into a small set `Γ`. The corrections fix the old minors, and there is one for each image of the new ones. -/
theorem Reaches.step [Finite F] {Γ : Set (Code F n × Code F n)} (reaches : Reaches x H (A * B) T f)
    (frames : (orbit H f').ncard ≤ A) (few : Γ.ncard ≤ B)
    (views : ∀ g : Mask F n, g • f' = f' → g • view x f = view x f → g • view x f' ∈ Γ) : Reaches x H (A * B) (T + 1) f' := by
  obtain ⟨stages, length, small, correct⟩ := reaches
  obtain ⟨images, number, every⟩ := exists_representatives H f'
  obtain ⟨corrections, number', every'⟩ := exists_representatives (stabilizer H (view x f)) (view x f')
  refine ⟨(f', corrections.map (·.1.1), images.map (· • f')) :: stages, by simpa,
    List.forall_mem_cons.2 ⟨⟨?corrections, ?images⟩, small⟩, fun h hh => ⟨fun _ kept => ?sound, ?complete⟩⟩
  case corrections =>
    grw [List.length_map, number', ncard_orbit_le_mul _ f', ← frames, ← few]
    exact Nat.mul_le_mul (Set.ncard_le_ncard (orbit_subgroup_subset ..))
      (Set.ncard_le_ncard (Set.range_subset_iff.2 fun g => views g.1.1.1 g.2 g.1.2))
  case images =>
    grw [List.length_map, number, frames, ← few]
    exact Nat.le_mul_of_pos_right _ ((Set.ncard_pos).2 ⟨_, views 1 (one_smul ..) (one_smul ..)⟩)
  case sound =>
    obtain ⟨r, hr, _, hm, rfl⟩ := corrected_of_mem_sift kept
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hm
    exact H.mul_mem ((correct h hh).1 r hr) m.1.2
  case complete =>
    obtain ⟨inH, r, hr, agrees⟩ := correct h hh
    obtain ⟨m, hm, (corrected : m.1.1 • view x f' = (r⁻¹ * h) • view x f')⟩ :=
      every' ⟨⟨r⁻¹ * h, H.mul_mem (H.inv_mem (inH r hr)) hh⟩, by simp [mul_smul, ← agrees]⟩
    rw [smul_view h]
    refine exists_mem_sift hr (List.mem_map_of_mem hm) (List.mem_map.2 (every ⟨h, hh⟩)) ?_
    simp [mul_smul, corrected, ← smul_view]

end AnyHardCode.Sieve
