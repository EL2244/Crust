import MappingClasses.Cover.Farey

/-!
# Walking in the tree of triangles

The triangles of the tessellation form a tree. Euclid's algorithm leads from any edge to any cusp on its left by a
unique sequence of left and right turns, which we call a *walk*. Everything else in this file follows from that, by
induction along the way. The two main results say that the tessellation is connected (`Farey.induction`) and simply
connected (`Farey.exists_rec`).
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {a b c p u v x y z : Cusp} {E F : Cusp × Cusp} {w w' : List Bool}

/-! ## Induction -/

/-- Induction over the edges that have the cusp `b` on their left. It starts from those whose apex is `b`, and moves
away from `b` by one triangle at a time. -/
theorem Farey.induction_towards {P : Cusp → Cusp → Prop} (facing : ∀ x y, FareyTriangle x y b → P x y)
    (left : ∀ x y z, FareyTriangle x y z → Ccw x z b → P x z → P x y)
    (right : ∀ x y z, FareyTriangle x y z → Ccw z y b → P z y → P x y) (h : Farey x y) (hb : Ccw x y b) : P x y := by
  -- By Ptolemy's relation, each turn towards `b` lowers the determinants with `b`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, |b.det x| + |b.det y| < n := ⟨(|b.det x| + |b.det y|).toNat + 1, by omega⟩
  induction n generalizing x y with
  | zero => exact absurd hn (add_nonneg (abs_nonneg _) (abs_nonneg _)).not_gt
  | succ n ih =>
    have t := h.triangle
    generalize apex x y = z at t
    have := Cusp.abs_det_pos hb.ne₁₃.symm
    have := Cusp.abs_det_pos hb.ne₂₃.symm
    obtain rfl | ⟨k, l⟩ | ⟨k, l⟩ : z = b ∨ Ccw x z b ∧ Linked b y z x ∨ Ccw z y b ∧ Linked b x y z := by
      by_picture [hb, t.ccw]
    · exact facing x y t
    · have relation := l.ptolemy
      rw [t.2.2.1.abs_det, t.2.1.abs_det, h.symm.abs_det] at relation
      exact left x y z t k (ih t.2.2.1.symm k (by omega))
    · have relation := l.ptolemy
      rw [t.2.2.1.symm.abs_det, t.2.1.abs_det, h.abs_det] at relation
      exact right x y z t k (ih t.2.1.symm k (by omega))

/-- We cross the edge `E` from its right to its left, and leave the next triangle by turning left (`true`), which keeps
the initial cusp, or right (`false`), which keeps the final one. -/
def turnEdge (E : Cusp × Cusp) : Bool → Cusp × Cusp
  | true => (E.1, apex E.1 E.2)
  | false => (apex E.1 E.2, E.2)

/-- The edge that is reached by a sequence of turns. -/
def walkEdge (E : Cusp × Cusp) (w : List Bool) : Cusp × Cusp := w.foldl turnEdge E

/-- The cusp that faces us after a sequence of turns. -/
def walkApex (E : Cusp × Cusp) (w : List Bool) : Cusp := apex (walkEdge E w).1 (walkEdge E w).2

@[simp] theorem walkEdge_nil : walkEdge E [] = E := rfl
@[simp] theorem walkEdge_cons (t : Bool) : walkEdge E (t :: w) = walkEdge (turnEdge E t) w := rfl
theorem walkEdge_append : walkEdge E (w ++ w') = walkEdge (walkEdge E w) w' := List.foldl_append ..
theorem walkApex_nil : walkApex E [] = apex E.1 E.2 := rfl
theorem walkApex_cons (t : Bool) : walkApex E (t :: w) = walkApex (turnEdge E t) w := rfl

theorem farey_turnEdge (h : Farey E.1 E.2) (t : Bool) : Farey (turnEdge E t).1 (turnEdge E t).2 := by
  cases t
  exacts [h.triangle.2.1.symm, h.triangle.2.2.1.symm]

theorem farey_walkEdge (h : Farey E.1 E.2) (w : List Bool) : Farey (walkEdge E w).1 (walkEdge E w).2 := by
  induction w generalizing E with
  | nil => exact h
  | cons t w ih => exact ih (farey_turnEdge h t)

theorem beyond_walkEdge (h : Farey E.1 E.2) (w : List Bool) : Beyond E.1 E.2 (walkEdge E w).1 (walkEdge E w).2 := by
  induction w generalizing E with
  | nil => exact .refl ..
  | cons t w ih =>
    refine .trans ?_ (ih (farey_turnEdge h t))
    cases t <;> dsimp only [turnEdge] <;> by_picture [h.triangle.ccw]

theorem ccw_walkApex (h : Farey E.1 E.2) (w : List Bool) : Ccw E.1 E.2 (walkApex E w) := by
  unfold walkApex
  by_picture [beyond_walkEdge h w, (farey_walkEdge h w).triangle.ccw]

/-- Different walks lead to different cusps. -/
theorem walkApex_injective (h : Farey E.1 E.2) : Function.Injective (walkApex E) := by
  intro w w' eq
  induction w generalizing E w' with
  | nil =>
    rcases w' with _ | ⟨t, w'⟩
    · rfl
    · have k := ccw_walkApex (farey_turnEdge h t) w'
      rw [← walkApex_cons, ← eq] at k
      cases t <;> simp [turnEdge, walkApex_nil] at k
  | cons t w ih =>
    have k := ccw_walkApex (farey_turnEdge h t) w
    rw [← walkApex_cons, eq] at k
    rcases w' with _ | ⟨t', w'⟩
    · cases t <;> simp [turnEdge, walkApex_nil] at k
    · obtain rfl : t = t' := by
        have k' := ccw_walkApex (farey_turnEdge h t') w'
        rw [← walkApex_cons] at k'
        cases t <;> cases t' <;>
          first | rfl | (dsimp only [turnEdge] at k k'; exfalso; by_picture [h.triangle.ccw, k, k'])
      rw [ih (farey_turnEdge h t) eq]

theorem walkEdge_injective (h : Farey E.1 E.2) : Function.Injective (walkEdge E) :=
  fun _ _ eq => walkApex_injective h (by simp only [walkApex, eq])

/-- Every cusp on the left of an edge is reached. This is Euclid's algorithm. -/
theorem exists_walkApex (h : Farey E.1 E.2) (left : Ccw E.1 E.2 z) : ∃ w, walkApex E w = z :=
  Farey.induction_towards (P := fun x y => ∃ w, walkApex (x, y) w = z) (fun _ _ t => ⟨[], t.apex_eq⟩)
    (fun _ _ _ t _ ⟨w, e⟩ => ⟨true :: w, by rwa [← t.apex_eq] at e⟩)
    (fun _ _ _ t _ ⟨w, e⟩ => ⟨false :: w, by rwa [← t.apex_eq] at e⟩) h left

/-- Every edge that lies beyond a given edge is reached from it. -/
theorem exists_walkEdge (h : Farey E.1 E.2) (h' : Farey F.1 F.2) (beyond : Beyond E.1 E.2 F.1 F.2) :
    ∃ w, walkEdge E w = F := by
  have t := h'.triangle
  obtain ⟨w, eq⟩ := exists_walkApex (z := apex F.1 F.2) h (by by_picture [beyond, t.ccw])
  have t' : FareyTriangle (walkEdge E w).1 (walkEdge E w).2 (apex F.1 F.2) := eq ▸ (farey_walkEdge h w).triangle
  refine ⟨w, Prod.ext_iff.2 ?_⟩
  by_picture [beyond, t.ccw, beyond_walkEdge h w, t'.ccw, t.1.not_linked t'.2.1, t.1.not_linked t'.2.2.1,
    t'.1.not_linked t.2.1, t'.1.not_linked t.2.2.1]

/-- Two edges can be oriented so that one lies beyond the other. -/
theorem Farey.beyond_cases (h : Farey x y) (h' : Farey u v) :
    Beyond x y u v ∨ Beyond x y v u ∨ Beyond y x u v ∨ Beyond y x v u := by
  by_picture [h.ne, h'.ne, h.not_linked h']

/-- **The tessellation is connected.** All oriented edges are reached from any one by reversing and by going round
triangles. -/
theorem Farey.induction {P : Cusp → Cusp → Prop} (h : Farey a b) (base : P a b)
    (rev : ∀ x y, Farey x y → P x y → P y x) (next : ∀ x y z, FareyTriangle x y z → P x y → P y z)
    (e : Farey x y) : P x y := by
  have walk (w : List Bool) {E : Cusp × Cusp} (h : Farey E.1 E.2) (k : P E.1 E.2) :
      P (walkEdge E w).1 (walkEdge E w).2 := by
    induction w generalizing E with
    | nil => exact k
    | cons t w ih =>
      refine ih (farey_turnEdge h t) (rev _ _ (farey_turnEdge h t).symm ?_)
      cases t
      exacts [next _ _ _ h.triangle k, next _ _ _ h.triangle.rotate (next _ _ _ h.triangle k)]
  have beyond {a b x y : Cusp} (h : Farey a b) (e : Farey x y) (k : P a b) (le : Beyond a b x y) : P x y := by
    obtain ⟨w, eq⟩ := exists_walkEdge (E := (a, b)) (F := (x, y)) h e le
    simpa only [eq] using walk w (E := (a, b)) h k
  rcases h.beyond_cases e with k | k | k | k
  · exact beyond h e base k
  · exact rev _ _ e.symm (beyond h e.symm base k)
  · exact beyond h.symm e (rev _ _ h base) k
  · exact rev _ _ e.symm (beyond h.symm e.symm (rev _ _ h base) k)

/-- All edges at a cusp are reached from any one by turning about the cusp. -/
theorem Farey.induction_around {P : Cusp → Prop} (h : Farey p a) (base : P a)
    (step : ∀ y z, FareyTriangle p y z → (P y ↔ P z)) (e : Farey p b) : P b := by
  have key {a b : Cusp} (h : Farey p a) (e : Farey p b) (k : Ccw p a b) : P a ↔ P b := by
    refine Farey.induction_towards (P := fun x y => x = p → (P y ↔ P b)) ?_ ?_ ?_ h k rfl
    · rintro x y t rfl
      exact step y b t
    · rintro x y z t - ih rfl
      exact (step y z t).trans (ih rfl)
    · rintro x y z t hb - rfl
      exact absurd (by by_picture [t.ccw, hb]) (e.not_linked t.2.1)
  obtain k | rfl | k := ccw_trichotomy h.ne.symm e.ne.symm
  exacts [(key h e k).1 base, base, (key e h k).2 base]

/-- Every cusp is an end of some edge. -/
theorem exists_farey (x : Cusp) : ∃ y, Farey x y := by
  have left {a b : Cusp} (h : Farey a b) (k : Ccw a b x) : ∃ y, Farey x y :=
    let ⟨w, e⟩ := exists_walkApex (E := (a, b)) h k
    e ▸ ⟨_, (farey_walkEdge (E := (a, b)) h w).triangle.2.2.1⟩
  have sides {a b : Cusp} (h : Farey a b) : x = a ∨ x = b ∨ Ccw a b x ∨ Ccw b a x := by by_picture [h.ne]
  obtain rfl | rfl | k | k := sides farey_base
  exacts [⟨_, farey_base⟩, ⟨_, farey_base.symm⟩, left farey_base k, left farey_base.symm k]

/-- Any two cusps are joined by a path of edges. -/
theorem farey_connected (a b : Cusp) : Relation.ReflTransGen Farey a b :=
  have ⟨_, ha⟩ := exists_farey a
  have ⟨_, hb⟩ := exists_farey b
  (Farey.induction (P := fun x y => Relation.ReflTransGen Farey a x ∧ Relation.ReflTransGen Farey a y) ha
    ⟨.refl, .single ha⟩ (fun _ _ _ => And.symm) (fun _ _ _ t k => ⟨k.2, k.2.tail t.2.1⟩) hb).1

/-! ## Finding edges and triangles -/

/-- A chord that is not an edge begins by crossing a triangle from a corner to the opposite side. -/
theorem exists_first_edge (ne : a ≠ b) (h : ¬ Farey a b) :
    ∃ E : Cusp × Cusp, FareyTriangle E.2 E.1 a ∧ Ccw E.1 E.2 b := by
  have key {x y : Cusp} (e : Farey x y) (k : Ccw x y b) :
      x = a ∨ y = a → ∃ E : Cusp × Cusp, FareyTriangle E.2 E.1 a ∧ Ccw E.1 E.2 b := by
    refine Farey.induction_towards (P := fun x y => x = a ∨ y = a → _) ?_ ?_ ?_ e k
    · rintro x y t (rfl | rfl)
      exacts [absurd t.2.2.1.symm h, absurd t.2.1 h]
    · rintro x y z t k ih (rfl | rfl)
      exacts [ih (.inl rfl), ⟨(x, z), t.rotate.rotate, k⟩]
    · rintro x y z t k ih (rfl | rfl)
      exacts [⟨(z, y), t.rotate, k⟩, ih (.inr rfl)]
  obtain ⟨y, e⟩ := exists_farey a
  obtain k | k := ccw_or_ccw e.ne (show y ≠ b from fun eq => h (eq ▸ e)) ne
  exacts [key e k (.inl rfl), key e.symm k (.inr rfl)]

/-- A chord that crosses no edge is an edge. -/
theorem farey_of_forall_not_linked (ne : a ≠ b) (h : ∀ x y, Farey x y → ¬ Linked a b x y) : Farey a b := by
  by_contra k
  obtain ⟨E, t, left⟩ := exists_first_edge ne k
  exact h _ _ t.farey (by by_picture [t.ccw, left])

/-- The edges at a cusp come arbitrarily close to it, on both sides. -/
theorem exists_farey_ccw (ne : a ≠ b) : ∃ x y, Farey a x ∧ Farey a y ∧ Ccw a x b ∧ Ccw a b y := by
  by_cases h : Farey a b
  · exact ⟨_, _, h.symm.triangle.2.1, h.triangle.2.2.1.symm, h.symm.triangle.ccw.rotate, h.triangle.ccw⟩
  · obtain ⟨E, t, left⟩ := exists_first_edge ne h
    exact ⟨_, _, t.2.2.1, t.2.1.symm, by by_picture [t.ccw, left]⟩

/-- Between any two cusps lies a third. -/
theorem exists_ccw (h : a ≠ b) : ∃ x, Ccw a x b :=
  let ⟨x, _, _, _, k, _⟩ := exists_farey_ccw h
  ⟨x, k⟩

/-- Any three cusps `a`, `b`, `c` have a *median triangle* `xyz`, which means that they lie in the half-open intervals
`[x, y)`, `[y, z)` and `[z, x)`. -/
theorem exists_median (h : Ccw a b c) :
    ∃ x y z, FareyTriangle x y z ∧ (a = x ∨ Ccw x a y) ∧ (b = y ∨ Ccw y b z) ∧ (c = z ∨ Ccw z c x) := by
  -- Walk from `c` towards `b` for as long as `a` lies ahead too.
  obtain ⟨y, -, e, -, k, -⟩ := exists_farey_ccw h.ne₁₃.symm
  refine Farey.induction_towards (b := b) (P := fun x y => (a = y ∨ Ccw y a b) → (c = x ∨ Ccw x c y) → _) ?_ ?_ ?_ e
    (by by_picture [h, k]) (by by_picture [h, k]) (.inl rfl)
  · exact fun x y t ha hc => ⟨y, b, x, t.rotate, ha, .inl rfl, hc⟩
  · intro x y z t k ih ha hc
    by_cases ahead : a = z ∨ Ccw z a b
    · exact ih ahead (by by_picture [t.ccw, hc])
    · exact ⟨y, z, x, t.rotate, by by_picture [t.ccw, k, ha, ahead], .inr k.rotate, hc⟩
  · exact fun x y z t _ ih ha hc => ih ha (by by_picture [t.ccw, hc])

/-! ## Recursion -/

/-- A function on the edges beyond `E` can be defined turn by turn. -/
private theorem exists_rec_beyond {X : Type*} (h : Farey E.1 E.2) (start : X) (step : Cusp × Cusp → Bool → X → X) :
    ∃ g : Cusp × Cusp → X, g E = start ∧
      ∀ F, Farey F.1 F.2 → Beyond E.1 E.2 F.1 F.2 → ∀ t, g (turnEdge F t) = step F t (g F) := by
  let carry (w : List Bool) := w.foldl (fun (s : (Cusp × Cusp) × X) t => (turnEdge s.1 t, step s.1 t s.2)) (E, start)
  have edge (w : List Bool) : (carry w).1 = walkEdge E w := (List.foldl_hom Prod.fst fun _ _ => rfl).symm
  have value := (walkEdge_injective h).extend_apply (fun w => (carry w).2) fun _ => start
  refine ⟨_, value [], fun F hF beyond t => ?_⟩
  obtain ⟨w, rfl⟩ := exists_walkEdge h hF beyond
  rw [show turnEdge (walkEdge E w) t = walkEdge E (w ++ [t]) from (walkEdge_append (w' := [t])).symm, value, value,
    ← edge]
  simp only [carry, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The tessellation is simply connected.** A rule for passing a value from an edge to its reverse, and to the next
side of its triangle, defines a function on all edges if it is consistent on each edge and in each triangle. -/
theorem Farey.exists_rec {X : Type*} (h : Farey a b) (start : X) (rev next : Cusp → Cusp → X → X)
    (rev_rev : ∀ x y s, Farey x y → rev y x (rev x y s) = s)
    (next_next_next : ∀ x y z s, FareyTriangle x y z → next z x (next y z (next x y s)) = s) :
    ∃ f : Cusp → Cusp → X, f a b = start ∧ (∀ x y, Farey x y → f y x = rev x y (f x y)) ∧
      ∀ x y z, FareyTriangle x y z → f y z = next x y (f x y) := by
  classical
  -- First define the function on the edges that point away from `ab`, on either side of it.
  let Away (x y : Cusp) := Beyond a b x y ∨ Beyond b a x y
  let step (F : Cusp × Cusp) (t : Bool) (s : X) : X :=
    bif t then rev (apex F.1 F.2) F.1 (next F.2 (apex F.1 F.2) (next F.1 F.2 s))
    else rev F.2 (apex F.1 F.2) (next F.1 F.2 s)
  obtain ⟨g, g₀, hg⟩ := exists_rec_beyond (E := (a, b)) h start step
  obtain ⟨g', g₀', hg'⟩ := exists_rec_beyond (E := (b, a)) h.symm (rev a b start) step
  obtain ⟨k, k₁, k₂⟩ : ∃ k : Cusp → Cusp → X, (∀ x y, Beyond a b x y → k x y = g (x, y)) ∧
      ∀ x y, Beyond b a x y → k x y = g' (x, y) :=
    ⟨fun x y => if Beyond a b x y then g (x, y) else g' (x, y), fun _ _ le => ite_eq_left le,
      fun x y le => ite_eq_right (by by_picture [h.ne, le])⟩
  have turns {x y z : Cusp} (t : FareyTriangle x y z) (away : Away x y) :
      k x z = rev z x (next y z (next x y (k x y))) ∧ k z y = rev y z (next x y (k x y)) := by
    obtain rfl := t.apex_eq
    have l : Beyond x y x (apex x y) := by by_picture [t.ccw]
    have r : Beyond x y (apex x y) y := by by_picture [t.ccw]
    rcases away with le | le
    · rw [k₁ _ _ le, k₁ _ _ (le.trans l), k₁ _ _ (le.trans r)]
      exact ⟨hg (x, y) t.1 le true, hg (x, y) t.1 le false⟩
    · rw [k₂ _ _ le, k₂ _ _ (le.trans l), k₂ _ _ (le.trans r)]
      exact ⟨hg' (x, y) t.1 le true, hg' (x, y) t.1 le false⟩
  let f (x y : Cusp) : X := if Away x y then k x y else rev y x (k y x)
  have f_away {x y : Cusp} (away : Away x y) : f x y = k x y := ite_eq_left away
  have f₀ : f a b = start := by rw [f_away (.inl (.refl ..)), k₁ _ _ (.refl ..), g₀]
  have f₀' : f b a = rev a b start := by rw [f_away (.inr (.refl ..)), k₂ _ _ (.refl ..), g₀']
  have f_rev (x y : Cusp) (e : Farey x y) : f y x = rev x y (f x y) := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ :
        a = x ∧ b = y ∨ b = x ∧ a = y ∨ Away x y ∧ ¬ Away y x ∨ Away y x ∧ ¬ Away x y := by
      by_picture [h.ne, e.ne, h.not_linked e]
    · rw [f₀, f₀']
    · rw [f₀, f₀', rev_rev _ _ _ h]
    · simp only [f, ite_eq_left h₁, ite_eq_right h₂]
    · simp only [f, ite_eq_left h₁, ite_eq_right h₂, rev_rev _ _ _ e.symm]
  -- One side of each triangle points away from `ab`, and the other two were defined from it.
  have f_next {x y z : Cusp} (t : FareyTriangle x y z) (away : Away x y) :
      f y z = next x y (f x y) ∧ f z x = next y z (f y z) ∧ f x y = next z x (f z x) := by
    have ⟨l, r⟩ : Away x z ∧ Away z y := by by_picture [t.ccw, away]
    rw [f_rev z y t.2.1.symm, f_rev x z t.2.2.1.symm, f_away l, f_away r, f_away away, (turns t away).1,
      (turns t away).2, rev_rev _ _ _ t.2.1, rev_rev _ _ _ t.2.2.1, next_next_next _ _ _ _ t]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨f, f₀, f_rev, fun x y z t => ?_⟩
  obtain away | away | away : Away x y ∨ Away y z ∨ Away z x := by
    by_picture [t.ccw, h.ne, h.not_linked t.1, h.not_linked t.2.1, h.not_linked t.2.2.1]
  exacts [(f_next t away).1, (f_next t.rotate away).2.2, (f_next t.rotate.rotate away).2.1]

end MappingClasses
