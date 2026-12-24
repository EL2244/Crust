import MappingClasses.Cover.Modular

/-!
# Weights of chords and distances between edges

The weight of a chord is the number of edges that it crosses (Section 6.1). These are the edges of the walk from one of
its ends to the other, so the weight is one more than the number of turns. Inequalities between weights come from
inclusions between these sets of edges. The distance between two edges in the tree of triangles is treated in the same
way.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {γ : Perm Cusp} {a b c d x y z : Cusp} {E F G : Cusp × Cusp}

/-! ## The edges of a walk -/

private theorem between_walkEdge_iff (h : Farey E.1 E.2) (w : List Bool) :
    Farey G.1 G.2 ∧ Beyond E.1 E.2 G.1 G.2 ∧ Beyond G.1 G.2 (walkEdge E w).1 (walkEdge E w).2 ↔
      ∃ k, k ≤ w.length ∧ walkEdge E (w.take k) = G := by
  constructor
  · rintro ⟨hG, after, before⟩
    obtain ⟨u, rfl⟩ := exists_walkEdge h hG after
    obtain ⟨v, eq⟩ := exists_walkEdge hG (farey_walkEdge h w) before
    obtain rfl := walkEdge_injective h (walkEdge_append.trans eq)
    exact ⟨u.length, by simp, by simp⟩
  · rintro ⟨k, -, rfl⟩
    refine ⟨farey_walkEdge h _, beyond_walkEdge h _, ?_⟩
    simpa only [← walkEdge_append, List.take_append_drop] using beyond_walkEdge (farey_walkEdge h (w.take k)) (w.drop k)

private theorem ncard_walk (h : Farey E.1 E.2) (w : List Bool) :
    ((fun k => walkEdge E (w.take k)) '' {k | k ≤ w.length}).ncard = w.length + 1 := by
  refine (Set.InjOn.ncard_image fun i (hi : i ≤ _) j (hj : j ≤ _) eq => ?_).trans (Set.ncard_Iic_nat _)
  simpa [hi, hj] using congrArg List.length (walkEdge_injective h eq)

/-- The way back takes the opposite turns in the opposite order. -/
theorem walkEdge_reverse (h : Farey E.1 E.2) (w : List Bool) :
    walkEdge (walkEdge E w).swap (w.reverse.map not) = E.swap := by
  induction w generalizing E with
  | nil => rfl
  | cons t w ih =>
    rw [List.reverse_cons, List.map_append, walkEdge_append, walkEdge_cons, ih (farey_turnEdge h t)]
    cases t <;> simp [turnEdge, h.triangle.rotate.apex_eq, h.triangle.rotate.rotate.apex_eq, Prod.swap]

/-! ## Weights -/

/-- The edges that the chord from `a` to `b` crosses, oriented so that `a` is on their right and `b` on their left. -/
def edgesCrossed (a b : Cusp) : Set (Cusp × Cusp) := {E | Farey E.1 E.2 ∧ Ccw E.2 E.1 a ∧ Ccw E.1 E.2 b}

/-- A chord is a point, is an edge, or is given by its first triangle and a sequence of turns. -/
theorem chord_cases (a b : Cusp) : (a = b ∨ Farey a b) ∨ ∃ E w, FareyTriangle E.2 E.1 a ∧ walkApex E w = b :=
  or_iff_not_imp_left.2 fun h =>
    let ⟨E, t, left⟩ := exists_first_edge (h ∘ .inl) (h ∘ .inr)
    ⟨E, (exists_walkApex t.1.symm left).imp fun _ eq => ⟨t, eq⟩⟩

theorem edgesCrossed_eq_empty (h : a = b ∨ Farey a b) : edgesCrossed a b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨e, k⟩ => by by_picture [k, h.imp_right (·.not_linked e)]

theorem edgesCrossed_walkApex (h : FareyTriangle E.2 E.1 a) (w : List Bool) :
    edgesCrossed a (walkApex E w) = (fun k => walkEdge E (w.take k)) '' {k | k ≤ w.length} := by
  refine Set.ext fun G => Iff.trans (and_congr_right fun hG => ?_) (between_walkEdge_iff h.1.symm w)
  have t : FareyTriangle _ _ (walkApex E w) := (farey_walkEdge h.1.symm w).triangle
  by_picture [h.ccw, beyond_walkEdge h.1.symm w, t.ccw, hG.not_linked h.2.1, hG.not_linked h.2.2.1, hG.not_linked t.2.1,
    hG.not_linked t.2.2.1]

/-- A chord crosses only finitely many edges. -/
theorem finite_edgesCrossed (a b : Cusp) : (edgesCrossed a b).Finite := by
  obtain h | ⟨E, w, t, rfl⟩ := chord_cases a b
  · exact edgesCrossed_eq_empty h ▸ Set.finite_empty
  · exact edgesCrossed_walkApex t w ▸ (Set.finite_le_nat _).image _

private theorem farey_linked_eq (a b : Cusp) :
    {E : Cusp × Cusp | Farey E.1 E.2 ∧ Linked a b E.1 E.2} = edgesCrossed a b ∪ edgesCrossed b a :=
  Set.ext fun E => Iff.trans (and_congr_right fun _ => by by_picture []) (and_or_left (a := Farey E.1 E.2)
    (b := Ccw E.2 E.1 a ∧ Ccw E.1 E.2 b) (c := Ccw E.2 E.1 b ∧ Ccw E.1 E.2 a))

theorem finite_farey_linked (a b : Cusp) : {E : Cusp × Cusp | Farey E.1 E.2 ∧ Linked a b E.1 E.2}.Finite :=
  farey_linked_eq a b ▸ (finite_edgesCrossed a b).union (finite_edgesCrossed b a)

theorem weight_comm (a b : Cusp) : weight a b = weight b a :=
  Set.ncard_congr (fun E _ => E.swap) (fun _ h => ⟨h.1.symm, h.2.symm⟩) (fun _ _ _ _ eq => Prod.swap_injective eq)
    fun E h => ⟨E.swap, ⟨h.1.symm, h.2.symm⟩, rfl⟩

theorem weight_eq_ncard (a b : Cusp) : weight a b = (edgesCrossed a b).ncard :=
  (weight_comm a b).trans (congrArg Set.ncard (Set.ext fun _ => and_congr_right fun _ => by by_picture []))

theorem ncard_farey_linked (a b : Cusp) :
    {E : Cusp × Cusp | Farey E.1 E.2 ∧ Linked a b E.1 E.2}.ncard = 2 * weight a b := by
  rw [farey_linked_eq, Set.ncard_union_eq _ (finite_edgesCrossed a b) (finite_edgesCrossed b a), ← weight_eq_ncard,
    ← weight_eq_ncard, weight_comm b a, two_mul]
  exact Set.disjoint_left.2 fun _ h h' => by by_picture [h.2.1, h'.2.2]

/-- The weight is one more than the number of turns. -/
theorem weight_walkApex (h : FareyTriangle E.2 E.1 a) (w : List Bool) : weight a (walkApex E w) = w.length + 1 := by
  rw [weight_eq_ncard, edgesCrossed_walkApex h, ncard_walk h.1.symm]

theorem weight_eq_zero_iff : weight a b = 0 ↔ a = b ∨ Farey a b := by
  refine ⟨fun h => (chord_cases a b).resolve_right ?_, fun h => by simp [weight_eq_ncard, edgesCrossed_eq_empty h]⟩
  rintro ⟨E, w, t, rfl⟩
  simp [weight_walkApex t] at h

theorem modular.weight_apply (h : γ ∈ modular) (a b : Cusp) : weight (γ a) (γ b) = weight a b := by
  obtain k | ⟨E, w, t, rfl⟩ := chord_cases a b
  · rw [weight_eq_zero_iff.2 k, weight_eq_zero_iff.2 (k.imp (congrArg γ) (·.map h))]
  · rw [← walkApex_map h t.1.symm, weight_walkApex t, weight_walkApex (E := (γ E.1, γ E.2)) (t.map h)]

/-- **Ptolemy's inequality.** Two opposite sides of a quadrilateral weigh no more than its diagonals. -/
theorem Linked.weight_add_le (h : Linked a b c d) : weight a c + weight b d ≤ weight a b + weight c d := by
  have fin := finite_farey_linked
  suffices 2 * weight a c + 2 * weight b d ≤ 2 * weight a b + 2 * weight c d by omega
  simp only [← ncard_farey_linked]
  rw [← Set.ncard_union_add_ncard_inter _ _ (fin a c) (fin b d),
    ← Set.ncard_union_add_ncard_inter _ _ (fin a b) (fin c d)]
  refine Nat.add_le_add (Set.ncard_le_ncard ?_ ((fin a b).union (fin c d)))
    (Set.ncard_le_ncard ?_ ((fin a b).subset Set.inter_subset_left))
  · rintro E (⟨e, l⟩ | ⟨e, l⟩) <;>
      exact (by by_picture [h, l] : Linked a b E.1 E.2 ∨ Linked c d E.1 E.2).imp (⟨e, ·⟩) (⟨e, ·⟩)
  · exact fun E ⟨⟨e, l⟩, _, l'⟩ => ⟨⟨e, by by_picture [h, l, l']⟩, e, by by_picture [h, l, l']⟩

private theorem length_lt_weight {w : List Bool} (hE : E ∈ edgesCrossed a b)
    (left : Ccw (walkEdge E w).1 (walkEdge E w).2 b) : w.length < weight a b := by
  rw [Nat.lt_iff_add_one_le, ← ncard_walk hE.1, weight_eq_ncard]
  refine Set.ncard_le_ncard (fun G mem => ?_) (finite_edgesCrossed a b)
  obtain ⟨hG, after, before⟩ := (between_walkEdge_iff hE.1 w).2 mem
  exact ⟨hG, by by_picture [hE.2.1, after], by by_picture [left, before]⟩

/-- Only finitely many chords of bounded weight cross a given edge. -/
theorem Farey.finite_linked_weight_le (h : Farey x y) (N : ℕ) :
    {c : Cusp × Cusp | Linked c.1 c.2 x y ∧ weight c.1 c.2 ≤ N}.Finite := by
  let near (E : Cusp × Cusp) := walkApex E '' {w | w.length ≤ N}
  have fin (E : Cusp × Cusp) : (near E).Finite := (List.finite_length_le Bool N).image _
  have mem {x y a b : Cusp} (e : Farey x y) (k : Ccw y x a ∧ Ccw x y b) (le : weight a b ≤ N) : b ∈ near (x, y) := by
    obtain ⟨w, rfl⟩ := exists_walkApex (E := (x, y)) e k.2
    exact ⟨w, (length_lt_weight (E := (x, y)) ⟨e, k⟩ (farey_walkEdge (E := (x, y)) e w).triangle.ccw).le.trans le, rfl⟩
  refine (((fin (y, x)).prod (fin (x, y))).union ((fin (x, y)).prod (fin (y, x)))).subset fun c ⟨l, le⟩ => ?_
  have le' := (weight_comm c.2 c.1).trans_le le
  obtain k | k : Ccw y x c.1 ∧ Ccw x y c.2 ∨ Ccw x y c.1 ∧ Ccw y x c.2 := by by_picture [l]
  exacts [.inl ⟨mem h.symm k.symm le', mem h k le⟩, .inr ⟨mem h k.symm le', mem h.symm k le⟩]

/-! ## Determinants -/

/-- Seen from a cusp on the right of an edge, the determinant of the apex is the sum of those of the two ends. -/
theorem FareyTriangle.abs_det_eq (t : FareyTriangle x y z) (right : Ccw y x a) : |a.det z| = |a.det x| + |a.det y| := by
  simpa [t.1.abs_det, t.2.1.symm.abs_det, t.2.2.1.abs_det] using (by by_picture [t.ccw, right] : Linked a z x y).ptolemy

/-- The symmetries of the tessellation keep the λ-lengths of all chords. -/
theorem modular.abs_det_apply (h : γ ∈ modular) (a b : Cusp) : |Cusp.det (γ a) (γ b)| = |Cusp.det a b| := by
  let Same (x : Cusp) := |Cusp.det (γ a) (γ x)| = |Cusp.det a x|
  have edge {x : Cusp} (e : Farey a x) : Same x := (e.map h).abs_det.trans e.abs_det.symm
  have step {x y z : Cusp} (t : FareyTriangle x y z) (k : Ccw y x a) (hx : Same x) (hy : Same y) : Same z :=
    ((t.map h).abs_det_eq (modular.preservesOrder h k)).trans (by rw [t.abs_det_eq k, hx, hy])
  obtain (rfl | e) | ⟨E, w, t, rfl⟩ := chord_cases a b
  · rw [Cusp.det_eq_zero_iff.2 rfl, Cusp.det_eq_zero_iff.2 rfl]
  · exact edge e
  · exact Farey.induction_towards (P := fun x y => Ccw y x a → Same x → Same y → Same (walkApex E w)) (fun _ _ => step)
      (fun _ _ _ t _ ih k hx hy => ih (by by_picture [t.ccw, k]) hx (step t k hx hy))
      (fun _ _ _ t _ ih k hx hy => ih (by by_picture [t.ccw, k]) (step t k hx hy) hy)
      t.1.symm (ccw_walkApex t.1.symm w) t.ccw (edge t.2.1.symm) (edge t.2.2.1)

/-! ## Distances -/

/-- The oriented edges that have the edge `F` on their left. -/
def edgesFacing (F : Cusp × Cusp) : Set (Cusp × Cusp) := {G | Farey G.1 G.2 ∧ (Ccw G.1 G.2 F.1 ∨ Ccw G.1 G.2 F.2)}

/-- The number of triangles between two edges. Their orientations do not matter. -/
def edgeDist (E F : Cusp × Cusp) : ℕ := (edgesFacing F \ edgesFacing E).ncard

private theorem edgesFacing_swap (E : Cusp × Cusp) : edgesFacing E.swap = edgesFacing E :=
  Set.ext fun _ => and_congr_right fun _ => or_comm

@[simp] theorem edgeDist_self (E : Cusp × Cusp) : edgeDist E E = 0 := by simp [edgeDist]

@[simp] theorem edgeDist_swap_left (E F : Cusp × Cusp) : edgeDist E.swap F = edgeDist E F := by
  simp only [edgeDist, edgesFacing_swap]

@[simp] theorem edgeDist_swap_right (E F : Cusp × Cusp) : edgeDist E F.swap = edgeDist E F := by
  simp only [edgeDist, edgesFacing_swap]

private theorem insert_edgesFacing (h : Farey E.1 E.2) (w : List Bool) :
    insert (walkEdge E w) (edgesFacing (walkEdge E w) \ edgesFacing E) =
      (fun k => walkEdge E (w.take k)) '' {k | k ≤ w.length} := by
  refine Set.ext fun G => Iff.trans ?_ (between_walkEdge_iff h w)
  have hF := farey_walkEdge h w
  have le := beyond_walkEdge h w
  generalize walkEdge E w = F at hF le
  by_cases hG : Farey G.1 G.2
  · show G = F ∨ (_ ∧ _) ∧ ¬ (_ ∧ _) ↔ _
    simp only [hG, true_and, Prod.ext_iff]
    by_picture [h.ne, le, hG.not_linked hF]
  · exact iff_of_false (fun k => hG (k.elim (· ▸ hF) (·.1.1))) fun k => hG k.1

private theorem finite_edgesFacing_walk (h : Farey E.1 E.2) (w : List Bool) :
    (edgesFacing (walkEdge E w) \ edgesFacing E).Finite :=
  (insert_edgesFacing h w ▸ (Set.finite_le_nat _).image _ : Set.Finite (insert _ _)).subset (Set.subset_insert _ _)

theorem edgeDist_walkEdge (h : Farey E.1 E.2) (w : List Bool) : edgeDist E (walkEdge E w) = w.length := by
  have count := ncard_walk h w
  rw [← insert_edgesFacing h, Set.ncard_insert_of_notMem (fun k => by simpa using k.1.2) (finite_edgesFacing_walk h w)]
    at count
  exact Nat.succ_injective count

/-- With the right orientations, any edge is reached from any other by as many turns as their distance. -/
theorem exists_walkEdge_length (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) : ∃ E' w, (E' = E ∨ E' = E.swap) ∧
    (walkEdge E' w = F ∨ walkEdge E' w = F.swap) ∧ w.length = edgeDist E F := by
  have key (E F : Cusp × Cusp) (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) (le : Beyond E.1 E.2 F.1 F.2) :
      ∃ w, walkEdge E w = F ∧ w.length = edgeDist E F :=
    (exists_walkEdge hE hF le).imp fun w eq => ⟨eq, eq ▸ (edgeDist_walkEdge hE w).symm⟩
  rcases hE.beyond_cases hF with k | k | k | k
  · exact ⟨_, (key E F hE hF k).imp fun _ h => ⟨.inl rfl, .inl h.1, h.2⟩⟩
  · exact ⟨_, (key E F.swap hE hF.symm k).imp fun _ h => ⟨.inl rfl, .inr h.1, by simpa using h.2⟩⟩
  · exact ⟨_, (key E.swap F hE.symm hF k).imp fun _ h => ⟨.inr rfl, .inl h.1, by simpa using h.2⟩⟩
  · exact ⟨_, (key E.swap F.swap hE.symm hF.symm k).imp fun _ h => ⟨.inr rfl, .inr h.1, by simpa using h.2⟩⟩

theorem edgeDist_comm (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) : edgeDist E F = edgeDist F E := by
  obtain ⟨E', w, start, stop, length⟩ := exists_walkEdge_length hE hF
  have hE' : Farey E'.1 E'.2 := start.elim (· ▸ hE) (· ▸ hE.symm)
  have back := edgeDist_walkEdge (E := (walkEdge E' w).swap) (farey_walkEdge hE' w).symm (w.reverse.map not)
  rw [walkEdge_reverse hE'] at back
  rcases stop with eq | eq <;> rcases start with rfl | rfl <;> simpa [eq, length] using back.symm

theorem finite_edgesFacing_diff (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) : (edgesFacing F \ edgesFacing E).Finite := by
  obtain ⟨E', w, start, stop, -⟩ := exists_walkEdge_length hE hF
  have fin := finite_edgesFacing_walk (E := E') (start.elim (· ▸ hE) (· ▸ hE.symm)) w
  rcases stop with eq | eq <;> rcases start with rfl | rfl <;> simpa only [eq, edgesFacing_swap] using fin

/-- The triangle inequality. -/
theorem edgeDist_triangle (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) (hG : Farey G.1 G.2) :
    edgeDist E G ≤ edgeDist E F + edgeDist F G :=
  have finite := (finite_edgesFacing_diff hF hG).union (finite_edgesFacing_diff hE hF)
  (Set.ncard_le_ncard (sdiff_triangle _ _ _) finite).trans ((Set.ncard_union_le _ _).trans_eq (add_comm _ _))

theorem modular.edgeDist_apply (h : γ ∈ modular) (E F : Cusp × Cusp) :
    edgeDist (γ E.1, γ E.2) (γ F.1, γ F.2) = edgeDist E F := by
  have mem (E G : Cusp × Cusp) : γ.prodCongr γ G ∈ edgesFacing (γ E.1, γ E.2) ↔ G ∈ edgesFacing E :=
    and_congr (modular.farey_iff h) (or_congr (modular.preservesOrder h).ccw_iff (modular.preservesOrder h).ccw_iff)
  symm
  refine Set.ncard_congr (fun G _ => γ.prodCongr γ G) (fun G k => ⟨(mem F G).2 k.1, mt (mem E G).1 k.2⟩)
    (fun _ _ _ _ eq => (γ.prodCongr γ).injective eq) fun G k => ?_
  obtain ⟨G, rfl⟩ := (γ.prodCongr γ).surjective G
  exact ⟨G, ⟨(mem F G).1 k.1, mt (mem E G).2 k.2⟩, rfl⟩

theorem weight_le_edgeDist (hE : Farey E.1 E.2) (hF : Farey F.1 F.2) : weight E.1 F.1 ≤ edgeDist E F := by
  rw [weight_eq_ncard]
  refine Set.ncard_le_ncard (fun G k => ⟨⟨k.1, .inl k.2.2⟩, fun k' => ?_⟩) (finite_edgesFacing_diff hE hF)
  by_picture [k.2.1, k'.2, k.1.not_linked hE]

/-- The distance between two edges that cross a chord is less than its weight. -/
theorem edgeDist_lt_weight (hE : E ∈ edgesCrossed a b) (hF : F ∈ edgesCrossed a b) : edgeDist E F < weight a b := by
  have key {E F : Cusp × Cusp} (hE : E ∈ edgesCrossed a b) (hF : F ∈ edgesCrossed a b) (le : Beyond E.1 E.2 F.1 F.2) :
      edgeDist E F < weight a b := by
    obtain ⟨w, rfl⟩ := exists_walkEdge hE.1 hF.1 le
    exact edgeDist_walkEdge hE.1 w ▸ length_lt_weight hE hF.2.2
  obtain le | le : Beyond E.1 E.2 F.1 F.2 ∨ Beyond F.1 F.2 E.1 E.2 := by by_picture [hE.2, hF.2, hE.1.not_linked hF.1]
  exacts [key hE hF le, edgeDist_comm hE.1 hF.1 ▸ key hF hE le]

end MappingClasses
