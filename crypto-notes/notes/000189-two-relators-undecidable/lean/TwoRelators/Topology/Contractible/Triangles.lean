import TwoRelators.Topology.Contractible.Homology
import TwoRelators.Topology.Contractible.Homotopy

/-!
# Shrinking one more triangle

If the inside of a triangle is removed from an acyclic complex of dimension two, the rest retracts onto the rim of the
triangle: each edge is wrapped around the rim as often as its winding number says. So the triangle can be attached to any
inessential subcomplex that contains its rim.
-/

noncomputable section

namespace TwoRelators.Realization

open AffineMap (lineMap)
open scoped unitInterval

variable {K : FiniteComplex} {F : Set (Finset ℕ)} {a b c : ℕ} {x : Point}

/-! ## Polygonal lines -/

/-- The polygonal line that is at `P n` at the time `n`. -/
def polygon (P : ℤ → Point) (y : ℝ) : Point := lineMap (P ⌊y⌋) (P (⌊y⌋ + 1)) (y - ⌊y⌋)

theorem polygon_eq (P : ℤ → Point) (n : ℤ) {y : ℝ} (h : y - n ∈ I) : polygon P y = lineMap (P n) (P (n + 1)) (y - n) := by
  obtain h1 | h1 := h.2.lt_or_eq
  · rw [polygon, Int.floor_eq_iff.2 ⟨sub_nonneg.1 h.1, by linarith⟩]
  · obtain rfl : y = ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [h1, polygon, Int.floor_intCast, sub_self, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]

@[fun_prop] theorem continuous_polygon (P : ℤ → Point) : Continuous (polygon P) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨n, low, high⟩ : ∃ n : ℤ, n - 1 < y₀ ∧ y₀ < n + 1 := ⟨⌊y₀⌋, by linarith [Int.floor_le y₀], Int.lt_floor_add_one y₀⟩
  have near : Continuous fun y : ℝ =>
    lineMap (P (n - 1)) (P n) (min (y - (n - 1)) 1) + max (y - n) 0 • (P (n + 1) - P n) := by fun_prop
  refine near.continuousAt.congr ?_
  filter_upwards [Ioo_mem_nhds low high] with y ⟨low, high⟩
  obtain h | h := le_total y n
  · rw [polygon_eq P (n - 1) (by constructor <;> push_cast <;> linarith), min_eq_left (by linarith),
      max_eq_right (by linarith)]
    simp
  · rw [polygon_eq P n (by constructor <;> linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
    simp only [AffineMap.lineMap_apply_module]
    module

/-! ## The rim of a triangle -/

/-- The union of the three sides. -/
def rim (a b c : ℕ) : Set Point := simplex {a, b} ∪ simplex {b, c} ∪ simplex {c, a}

theorem rim_subset : rim a b c ⊆ simplex {a, b, c} := by
  rintro x ((hx | hx) | hx) <;> exact simplex_mono (by simp [Finset.insert_subset_iff]) hx

theorem mem_rim (hx : x ∈ simplex {a, b, c}) : x a = 0 ∨ x b = 0 ∨ x c = 0 → x ∈ rim a b c
  | .inl h => .inl (.inr (mem_simplex_of_support hx (by simp [h])))
  | .inr (.inl h) => .inr (mem_simplex_of_support hx (by simp [h]))
  | .inr (.inr h) => .inl (.inl (mem_simplex_of_support hx (by simp [h])))

/-- The rim has a collar, on which the least coordinate is less than `1/6`. It is pushed out from the centre. -/
theorem nonempty_collar {L : Set Point} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (sides : rim a b c ⊆ L)
    (off : ∀ x ∈ L, x a = 0 ∨ x b = 0 ∨ x c = 0) : Nonempty (Collar L (simplex {a, b, c})) := by
  obtain ⟨m, cm, hm⟩ : ∃ m : Point → ℝ, Continuous m ∧ ∀ x, m x = max 0 (min (1 / 6) (min (x a) (min (x b) (x c)))) :=
    ⟨fun x => max 0 (min (1 / 6) (min (x a) (min (x b) (x c)))), by fun_prop, fun _ => rfl⟩
  have range (x) : 0 ≤ m x ∧ m x ≤ 1 / 6 := hm x ▸ ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  have pos (x) : 0 < 1 - 3 * m x := by linarith [(range x).2]
  let push (x : Point) : Point := fun v => (x v - m x * if v ∈ ({a, b, c} : Finset ℕ) then 1 else 0) / (1 - 3 * m x)
  refine ⟨⟨fun x => ⟨1 - 6 * m x, by linarith [(range x).2], by linarith [(range x).1]⟩, by fun_prop⟩,
    ⟨push, continuous_pi fun v => .div₀ (by fun_prop) (by fun_prop) fun x => (pos x).ne'⟩, fun x hx => ?_, fun x hx => ?_⟩
  · have : m x = 0 := (hm x).trans (max_eq_left (by obtain h | h | h := off x hx <;> simp [h]))
    simp [push, this]
  · have least : m x = min (1 / 6) (min (x a) (min (x b) (x c))) := (hm x).trans (max_eq_right (by simp [hx.1]))
    have inside : push x ∈ simplex {a, b, c} := by
      refine ⟨fun v => div_nonneg ?_ (pos x).le, fun v hv => by simp only [push, hv, hx.2.1 v hv]; simp, ?_⟩
      · split
        next hv => obtain rfl | rfl | rfl : v = a ∨ v = b ∨ v = c := by simpa using hv
                   all_goals simp [least]
        next => simp [hx.1]
      · rw [← Finset.sum_div, div_eq_one_iff_eq (pos x).ne', Finset.sum_sub_distrib, hx.2.2]
        simp [hab, hbc, hac]
        ring
    refine ⟨inside, fun h => sides (mem_rim inside ?_)⟩
    have : x a = m x ∨ x b = m x ∨ x c = m x := by
      simp only [min_def] at least
      split_ifs at least <;> simp [least] at h ⊢
    obtain h | h | h := this <;> simp [push, h]

/-- **The retraction onto the rim,** given winding numbers on a family of faces that includes the three sides. -/
theorem exists_retraction (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (finite : F.Finite)
    (sides : {a, b} ∈ F ∧ {b, c} ∈ F ∧ {c, a} ∈ F) {θ : ℕ → ℕ → ℤ} (around : θ a b + θ b c + θ c a = 1)
    (cocycle : ∀ s ∈ F, ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, θ u v + θ v w = θ u w) :
    ∃ r : C(Point, Point), (∀ x ∈ body F, r x ∈ rim a b c) ∧ ∀ x ∈ rim a b c, r x = x := by
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, ∀ s ∈ F, s ⊆ V := finite.bddAbove
  -- The line covers the rim, with period three.
  let corner (n : ℤ) : Point := vertex (if n % 3 = 0 then a else if n % 3 = 1 then b else c)
  have periodic (n : ℤ) (y : ℝ) : polygon corner ((3 * n : ℤ) + y) = polygon corner y := by
    rw [polygon, Int.floor_intCast_add]
    simp [polygon, corner, add_assoc]
  have covers (y : ℝ) : polygon corner y ∈ rim a b c := by
    have side (u v : ℕ) : lineMap (vertex u) (vertex v) (y - ⌊y⌋) ∈ simplex {u, v} :=
      (convex_simplex _).lineMap_mem (vertex_mem (by simp)) (vertex_mem (by simp)) (unitInterval.fract_mem y)
    obtain h | h | h : ⌊y⌋ % 3 = 0 ∧ (⌊y⌋ + 1) % 3 = 1 ∨ ⌊y⌋ % 3 = 1 ∧ (⌊y⌋ + 1) % 3 = 2 ∨
      ⌊y⌋ % 3 = 2 ∧ (⌊y⌋ + 1) % 3 = 0 := by omega
    all_goals simp only [polygon, corner, h]
    exacts [.inl (.inl (side a b)), .inl (.inr (side b c)), .inr (side c a)]
  -- Seen from a vertex `u`, each neighbour `v` lies at `place v + 3 θ u v` on the line. We interpolate linearly.
  let place (v : ℕ) : ℤ := if v = b then 1 - 3 * θ a b else if v = c then 2 - 3 * θ a b - 3 * θ b c else 0
  let angle (u : ℕ) (x : Point) : ℝ := ∑ v ∈ V, x v • ((place v + 3 * θ u v : ℤ) : ℝ)
  -- All the vertices of a face see the same point of the rim, so that point is their average.
  let r (x : Point) : Point := ∑ u ∈ V, x u • polygon corner (angle u x)
  have value {s u x} (hs : s ∈ F) (hu : u ∈ s) (hx : x ∈ simplex s) : r x = polygon corner (angle u x) := by
    have shift (w) (hw : w ∈ s) : angle w x = (∑ v ∈ s, x v) * (3 * θ w u : ℤ) + angle u x := by
      simp only [angle, average_eq hx (hV s hs), Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [← cocycle s hs w hw u hu v hv, smul_eq_mul]
      push_cast
      ring
    refine (average_eq hx (hV s hs) _).trans ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [shift w hw, hx.2.2, one_mul, periodic], ← Finset.sum_smul, hx.2.2, one_smul]
  -- The places were chosen so that each side of the triangle is a step of length one.
  have fixes {u v x} (huv : u ≠ v) (hs : {u, v} ∈ F) (hx : x ∈ simplex {u, v})
      (step : place v + 3 * θ u v = place u + 1 ∧ corner (place u) = vertex u ∧ corner (place u + 1) = vertex v) :
      r x = x := by
    obtain ⟨sum, mem, e⟩ := edge_coordinates huv hx
    have loop : θ u u = 0 := by simpa using cocycle _ hs u (by simp) u (by simp) u (by simp)
    have : angle u x - place u = x v := by
      simp only [angle]
      rw [average_eq hx (hV _ hs), Finset.sum_pair huv, step.1, loop, eq_sub_of_add_eq sum, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    rw [value (u := u) hs (by simp) hx, polygon_eq corner (place u) (this ▸ mem), this, step.2.1, step.2.2, e]
  refine ⟨⟨r, by unfold r angle; fun_prop⟩, ?_, ?_⟩
  · rintro x ⟨s, hs, hx⟩
    obtain ⟨u, hu⟩ := nonempty_of_mem hx
    exact Set.mem_of_eq_of_mem (value hs hu hx) (covers _)
  · have places : place a = 0 ∧ place b = 1 - 3 * θ a b ∧ place c = 2 - 3 * θ a b - 3 * θ b c := by
      simp [place, hab, hac, hbc.symm]
    have corners (n : ℤ) : (n % 3 = 0 → corner n = vertex a) ∧ (n % 3 = 1 → corner n = vertex b) ∧
        (n % 3 = 2 → corner n = vertex c) := by refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp only [corner, h] <;> rfl
    rintro x ((hx | hx) | hx)
    · exact fixes hab sides.1 hx ⟨by omega, (corners _).1 (by omega), (corners _).2.1 (by omega)⟩
    · exact fixes hbc sides.2.1 hx ⟨by omega, (corners _).2.1 (by omega), (corners _).2.2 (by omega)⟩
    · exact fixes hac.symm sides.2.2 hx ⟨by omega, (corners _).2.2 (by omega), (corners _).1 (by omega)⟩

/-- **In an acyclic 2-complex, a triangle can be added to an inessential subcomplex that has all the edges.** -/
theorem Inessential.insert_triangle (h2 : ∀ s ∈ K.faces, s.card ≤ 3) (hK : K.IsAcyclic) (hF : F ⊆ K.faces)
    (edges : ∀ s ∈ K.faces, s.card ≤ 2 → s ∈ F) (h : Inessential K.realization (body F)) {t : Finset ℕ}
    (ht : t ∈ K.faces) : Inessential K.realization (body (insert t F)) := by
  by_cases new : t ∈ F
  · rwa [Set.insert_eq_of_mem new]
  have large : ¬t.card ≤ 2 := mt (edges t ht) new
  obtain ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩ | ⟨a, b, c, hab, hbc, rfl⟩ := face_cases ht (h2 t ht)
  · simp at large
  · simp [huv.ne] at large
  have hac := hab.trans hbc
  have sides : {a, b} ∈ F ∧ {b, c} ∈ F ∧ {c, a} ∈ F := by
    refine ⟨?_, ?_, ?_⟩ <;> exact edges _ (edge_mem_faces ht (by simp) (by simp)) Finset.card_le_two
  have hrim : rim a b c ⊆ body F := by
    rintro x ((hx | hx) | hx)
    exacts [⟨_, sides.1, hx⟩, ⟨_, sides.2.1, hx⟩, ⟨_, sides.2.2, hx⟩]
  have off : ∀ x ∈ body F, x a = 0 ∨ x b = 0 ∨ x c = 0 := by
    rintro x ⟨s, hs, hx⟩
    by_contra! h
    obtain rfl : {a, b, c} = s := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, mem_of_ne_zero hx h.1, mem_of_ne_zero hx h.2.1, mem_of_ne_zero hx h.2.2])
      (by simpa [hab.ne, hbc.ne, hac.ne] using h2 s (hF hs))
    exact new hs
  obtain ⟨θ, around, cocycle⟩ := exists_winding h2 hK hab hbc ht
  obtain ⟨r, onto, fixes⟩ := exists_retraction hab.ne hbc.ne hac.ne (K.finite.subset hF) sides around
    fun s hs => cocycle s (hF hs) fun e => new (e ▸ hs)
  obtain ⟨collar⟩ := nonempty_collar hab.ne hbc.ne hac.ne hrim off
  rw [body_insert]
  exact h.union_convex (convex_simplex _) ⟨_, vertex_mem (Finset.mem_insert_self ..)⟩ (simplex_subset_realization ht)
    ⟨fun x hx => ⟨hrim (onto x hx), rim_subset (onto x hx)⟩, fun x hx => fixes x (mem_rim hx.2 (off x hx.1))⟩ collar

end TwoRelators.Realization
