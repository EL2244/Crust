import MappingClasses.Closed.Periodic.Bicorns

/-!
# The crossings of a bicorn curve

This is the estimate in Step 1 of Lemma 8.14. A bicorn curve crosses a third curve at most as often as its two segments
do. The paper sees this from a drawing by geodesics. We need only a consistent rule for the side of a wall on which the
crossing of two others lies, and say that it lies on the left if both of them have an end there. The number of walls
that separate two crossings is then a distance, which adds up along each wall.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {g : Perm T.Circle} {d u v w x y z : T.Circle} {A B C : Set T.Circle}

/-- The translates of `w` along `x`. They stand for one crossing on the surface. -/
private def orbit (x w : T.Circle) : Quotient (Perm.SameCycle.setoid x.push) := ⟦w⟧

omit [T.IsClosed] in
private theorem inter_eq (x d : T.Circle) : x.inter d = (orbit x '' x.across d).ncard := rfl

omit [T.IsClosed] in
private theorem orbit_slide (k : ℤ) : orbit x (slide x k w) = orbit x w :=
  Quotient.sound (Perm.sameCycle_zpow_left.2 .rfl)

private theorem finite_orbits (x d : T.Circle) : (orbit x '' x.across d).Finite := by
  obtain ⟨s, listed⟩ := x.finite_transverse d
  refine (s.finite_toSet.image (orbit x)).subset (Set.image_subset_iff.2 fun w h => ?_)
  obtain ⟨k, mem⟩ := listed w h.1 (.inl h.2)
  exact ⟨_, mem, orbit_slide k⟩

theorem inter_pos (mem : w ∈ d.walls) (follows : w.Follows x) : 0 < x.inter d :=
  (Set.ncard_pos (finite_orbits x d)).2 ⟨_, w, ⟨mem, follows⟩, rfl⟩

/-- A map of the circle that matches the crossings and the translations gives equal intersection numbers. -/
private theorem inter_congr {x' d' : T.Circle} (φ : Perm T.Circle) (across : ∀ w, φ w ∈ x'.across d' ↔ w ∈ x.across d)
    (orbits : ∀ v w, x.push.SameCycle v w ↔ x'.push.SameCycle (φ v) (φ w)) : x'.inter d' = x.inter d := by
  have : x'.across d' = φ '' x.across d := Set.ext (φ.surjective.forall.2 fun w => by simp [across])
  let e := Quotient.congr (ra := Perm.SameCycle.setoid x.push) (rb := Perm.SameCycle.setoid x'.push) φ orbits
  rw [inter_eq, inter_eq, this, ← Set.ncard_image_of_injective _ e.injective, Set.image_image, Set.image_image]
  rfl

theorem inter_map (hg : g ∈ T.mod) : (g x).inter (g d) = x.inter d :=
  inter_congr g (fun _ => and_congr (Circle.apply_mem_walls_apply hg) (follows_map hg))
    fun v w => by simp [Circle.push_apply hg, Perm.sameCycle_conj]

theorem inter_rev : x.rev.inter d = x.inter d :=
  inter_congr ⟨Circle.rev, Circle.rev, Circle.rev_rev, Circle.rev_rev⟩
    (fun w => and_congr ⟨fun h => by simpa using Circle.rev_mem_walls h, Circle.rev_mem_walls⟩
      (rev_follows.trans rev_follows))
    fun v w => by
      rw [Circle.push_rev, Perm.sameCycle_inv]
      exact exists_congr fun _ => Circle.rev_inj.symm.trans rev_slide.congr_left

theorem inter_eq_of_mem_walls (h : y ∈ x.walls) : y.inter d = x.inter d := by
  obtain ⟨p, hp, eq⟩ := h
  have same : y.inter (p d) = y.inter d := by
    simp only [Circle.inter, Circle.across, Circle.walls_eq (Circle.apply_mem_walls hp d.self_mem_walls)]
  rcases eq with rfl | rfl <;> simp only [← same, inter_map (pi_le_mod hp), inter_rev]

theorem inter_comm (x y : T.Circle) : x.inter y = y.inter x := by
  have half (x y : T.Circle) : x.inter y ≤ y.inter x := by
    obtain none | ⟨w, mem, follows⟩ := (x.across y).eq_empty_or_nonempty
    · simp [Circle.inter, none]
    have t : x.Transverse w := .inl follows
    rw [← inter_eq_of_mem_walls mem, Circle.Transverse.inter_eq (Linked.symm t), arcInter_comm, ← t.inter_eq]
    simp only [Circle.inter, Circle.across, Circle.walls_eq mem, le_refl]
  exact (half x y).antisymm (half y x)

/-! ## The side on which a crossing lies -/

/-- `x` has an end on the left of `w`. -/
private def Meets (w x : T.Circle) : Prop := Ccw w x w.rev ∨ Ccw w x.rev w.rev

/-- The walls of `d` that have the crossing of `x` and `y` on their left. -/
private def corner (d x y : T.Circle) : Set T.Circle := {w ∈ d.walls | Meets w x ∧ Meets w y}

omit [T.IsClosed] in
private theorem corner_comm : corner d x y = corner d y x := by simp only [corner, and_comm (a := Meets _ x)]

private theorem corner_rev : corner d x y.rev = corner d x y := by
  simp only [corner, Meets, y.rev_rev, or_comm (b := Ccw _ y _)]

private theorem rev_corner : corner d x.rev y = corner d x y := by rw [corner_comm, corner_rev, corner_comm]

private theorem apply_mem_corner (hg : g ∈ T.pi) : g w ∈ corner d (g x) (g y) ↔ w ∈ corner d x y :=
  and_congr ⟨fun h => by simpa using Circle.apply_mem_walls (inv_mem hg) h, Circle.apply_mem_walls hg⟩
    (by simp only [Meets, Circle.rev_apply (pi_le_mod hg), ccw_map (pi_le_mod hg)])

/-- The number of walls that separate two crossings. Walls are oriented, so this is twice the number of lines. -/
private def gap (A B : Set T.Circle) : ℕ∞ := (A \ B).encard + (B \ A).encard

omit [T.IsClosed] in
private theorem gap_triangle (A B C : Set T.Circle) : gap A C ≤ gap A B + gap B C := by
  have half (A B C : Set T.Circle) : (A \ C).encard ≤ (A \ B).encard + (B \ C).encard :=
    (Set.encard_le_encard (sdiff_triangle A B C)).trans (Set.encard_union_le ..)
  exact (add_le_add (half A B C) (half C B A)).trans_eq (by unfold gap; ac_rfl)

/-- Every wall across `u` separates some translate of a crossing from the next. -/
private theorem inter_le_gap (h : y.Follows x) (u : T.Circle) :
    ((u.inter d + u.inter d : ℕ) : ℕ∞) ≤ gap (corner d x y) (corner d (u.push x) (u.push y)) := by
  have half {x y : T.Circle} (h : y.Follows x) (u : T.Circle) :
      (u.inter d : ℕ∞) ≤ (corner d x y \ corner d (u.push x) (u.push y)).encard := by
    rw [inter_eq, (finite_orbits u d).cast_ncard_eq]
    refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le (orbit u) _)
    rintro _ ⟨w, ⟨mem, (follows : w.Follows u)⟩, rfl⟩
    have inside (x : T.Circle) : ∀ᶠ k in Filter.atTop, Meets (slide u k w) x := by
      obtain ne | ne : x ≠ u ∨ x.rev ≠ u := by by_picture [x.rev_ne]
      exacts [(eventually_mem_side follows ne).mono fun _ => .inl, (eventually_mem_side follows ne).mono fun _ => .inr]
    have outside {x : T.Circle} (ne : x ≠ u.rev ∧ x.rev ≠ u.rev) : ∃ k, ¬ Meets (slide u k w) x :=
      ((eventually_notMem_side follows ne.1).and (eventually_notMem_side follows ne.2)).exists.imp fun _ => not_or.2
    obtain ⟨m, start⟩ : ∃ k, slide u k w ∉ corner d x y := by
      obtain ne | ne : x ≠ u.rev ∧ x.rev ≠ u.rev ∨ y ≠ u.rev ∧ y.rev ≠ u.rev := by by_picture [h]
      exacts [(outside ne).imp fun _ => mt (·.2.1), (outside ne).imp fun _ => mt (·.2.2)]
    by_contra none
    have never (k : ℤ) (le : m ≤ k) : slide u k w ∉ corner d x y := by
      induction k, le using Int.leInduction with
      | base => exact start
      | succ k _ ih =>
        refine fun h => none ⟨_, ⟨h, fun h => ih ((apply_mem_corner u.push_mem_pi).1 ?_)⟩, orbit_slide _⟩
        simpa [slide, add_comm k, zpow_add] using h
    obtain ⟨k, le, meets⟩ := ((Filter.eventually_ge_atTop m).and ((inside x).and (inside y))).exists
    exact never k le ⟨slide_mem_walls _ _ mem, meets⟩
  have back := half ((follows_map (pi_le_mod u.push_mem_pi)).2 h) u.rev
  rw [Nat.cast_add]
  exact add_le_add (half h u) (by simpa [inter_rev, Circle.push_rev] using back)

/-- The walls that lie between two crossings on `x`. -/
private theorem corner_diff (hy : y.Follows x) (hz : z.Follows x) (nested : z.Nested y) :
    corner d x y \ corner d x z = {w ∈ x.across d | Meets w y ∧ ¬ Meets w z} := by
  refine Set.ext fun w => ⟨fun ⟨⟨mem, h₁, h₂⟩, h⟩ => ?_, fun ⟨⟨mem, follows⟩, h₁, h₂⟩ => ?_⟩
  · have h₃ : ¬ Meets w z := fun k => h ⟨mem, h₁, k⟩
    exact ⟨⟨mem, by by_picture [hy, hz, nested, h₃, h₁, h₂]⟩, h₂, h₃⟩
  · exact ⟨⟨mem, by by_picture [follows], h₁⟩, fun h => h₂ h.2.2⟩

omit [T.IsClosed] in
private theorem Meets.nested (h : Meets w z) (hw : w.Follows x) (hy : y.Follows x) (hz : z.Follows x)
    (nested : z.Nested y) : Meets w y := by
  by_picture [hy, hz, nested, hw, h]

/-- Along a wall, the numbers add up. -/
private theorem gap_add (hu : u.Follows x) (hv : v.Follows x) (hz : z.Follows x) (lower : v.Nested u)
    (upper : z.Nested v) :
    gap (corner d x u) (corner d x v) + gap (corner d x v) (corner d x z) ≤ gap (corner d x u) (corner d x z) := by
  have half {x u v z : T.Circle} (hu : u.Follows x) (hv : v.Follows x) (hz : z.Follows x) (lower : v.Nested u)
      (upper : z.Nested v) : (corner d x u \ corner d x v).encard + (corner d x v \ corner d x z).encard ≤
        (corner d x u \ corner d x z).encard := by
    rw [corner_diff hu hv lower, corner_diff hv hz upper, corner_diff hu hz (nested_trans upper lower),
      ← Set.encard_union_eq (Set.disjoint_left.2 fun _ h k => h.2.2 k.2.1)]
    exact Set.encard_le_encard (Set.union_subset (fun _ ⟨h, h₁, h₂⟩ => ⟨h, h₁, fun k => h₂ (k.nested h.2 hv hz upper)⟩)
      fun _ ⟨h, h₁, h₂⟩ => ⟨h, h₁.nested h.2 hu hv lower, h₂⟩)
  have rev {u : T.Circle} (h : u.Follows x) : u.rev.Follows x.rev := rev_follows.2 (rev_follows.2 h)
  have back := half (rev hz) (rev hv) (rev hu) (nested_rev.2 upper) (nested_rev.2 lower)
  simp only [corner_rev, rev_corner] at back
  exact le_of_eq_of_le (by unfold gap; ac_rfl) (add_le_add (half hu hv hz lower upper) back)

/-- A period of a wall sees each crossing once. -/
private theorem gap_le_inter (h : y.Follows x) :
    gap (corner d x y) (corner d x (slide x 1 y)) ≤ ((x.inter d + x.inter d : ℕ) : ℕ∞) := by
  have half {x y : T.Circle} (h : y.Follows x) : (corner d x y \ corner d x (slide x 1 y)).encard ≤ x.inter d := by
    rw [corner_diff h (slide_follows 1 h) (by simpa using slide_nested h one_pos), inter_eq,
      (finite_orbits x d).cast_ncard_eq]
    have once {w : T.Circle} {k : ℤ} (follows : w.Follows x) (meets : Meets w y) (pos : 0 < k) :
        Meets (slide x k w) (slide x 1 y) := by
      have : Meets (slide x k w) (slide x k y) := by
        simpa only [Meets, rev_slide] using meets.imp (ccw_slide x k) (ccw_slide x k)
      obtain rfl | lt := (show 1 ≤ k from pos).eq_or_lt
      exacts [this, this.nested (slide_follows k follows) (slide_follows 1 h) (slide_follows k h) (slide_nested h lt)]
    refine le_of_eq_of_le (Set.InjOn.encard_image (f := orbit x) ?_).symm
      (Set.encard_le_encard (Set.image_mono fun _ h => h.1))
    intro w hw v hv same
    obtain ⟨k, rfl⟩ : ∃ k, slide x k w = v := Quotient.exact same
    have := mt (once (k := k) hw.1.2 hw.2.1) hv.2.2
    have := mt (once (k := -k) hv.1.2 hv.2.1) (by simpa using hw.2.2)
    simp [show k = 0 by omega]
  have back := half (rev_follows.2 (rev_follows.2 (slide_follows 1 h)))
  rw [← rev_slide, slide_along_rev] at back
  rw [Nat.cast_add]
  exact add_le_add (half h) (by simpa [corner_rev, rev_corner, inter_rev] using back)

/-- The two bicorns use their segment of `x` twice, and the other curve once. -/
private theorem inter_bicorns_le (B : AreBicorns x y z u v) (hy : y.Follows x) (hz : z.Follows x) :
    ((u.inter d + u.inter d + (v.inter d + v.inter d) : ℕ) : ℕ∞) ≤
      gap (corner d x y) (corner d x z) + gap (corner d x y) (corner d x z) + (z.inter d + z.inter d : ℕ) := by
  obtain ⟨w, eq, follows, lower, upper⟩ := B.arrive
  have mod := pi_le_mod z.push_mem_pi
  have h₁ : corner d (u.push x) (u.push y) = corner d z w := by
    rw [corner_comm]
    rcases eq with h | h <;> rcases B.push_eq with k | k <;> simp only [h, k, corner_rev, rev_corner]
  have h₂ : corner d (v.push x) (v.push y) = corner d z (slide z 1 w) := by
    rw [corner_comm, B.other, slide, zpow_one]
    rcases eq with h | h <;> rcases B.push_eq with k | k <;>
      simp only [Perm.mul_apply, h, k, ← Circle.rev_apply mod, z.push_apply_self, corner_rev, rev_corner]
  have period := (gap_add (d := d) follows (rev_follows.2 hz) (slide_follows 1 follows) lower upper).trans
    (gap_le_inter follows)
  rw [corner_rev, corner_comm (y := x), gap, add_comm (Set.encard _), ← gap] at period
  rw [Nat.cast_add]
  refine (add_le_add ((inter_le_gap hy u).trans (gap_triangle _ (corner d x z) _))
    ((inter_le_gap hy v).trans (gap_triangle _ (corner d x z) _))).trans ?_
  rw [h₁, h₂, add_add_add_comm]
  exact add_le_add le_rfl period

/-- Taken together, the six bicorns between four consecutive crossings run along `x` at most twice, and along the other
curve three times. -/
theorem sum_inter_bicorns_le {Y U V : ℕ → T.Circle} (start : (Y 0).Follows x)
    (next : ∀ k, IsNextCrossing x (Y k) (Y (k + 1))) (period : (slide x 1 (Y 0)).Nested (Y 3))
    (bicorns : ∀ k < 3, AreBicorns x (Y k) (Y (k + 1)) (U k) (V k)) (d : T.Circle) :
    ∑ k ∈ Finset.range 3, ((U k).inter d + (V k).inter d) ≤ 2 * x.inter d + 3 * (Y 0).inter d := by
  have F := crossing_follows start next
  have each (k : ℕ) (lt : k < 3) := inter_bicorns_le (d := d) (bicorns k lt) (F k) (F (k + 1))
  have total := ((add_le_add (gap_add (d := d) (F 0) (F 1) (F 2) (next 0).nested (next 1).nested) le_rfl).trans
    (gap_add (F 0) (F 2) (F 3) (crossing_nested next two_pos) (next 2).nested)).trans
    (le_self_add.trans ((gap_add (F 0) (F 3) (slide_follows 1 start) (crossing_nested next (by omega)) period).trans
      (gap_le_inter start)))
  have h₀ := each 0 (by omega)
  have h₁ := each 1 (by omega)
  have h₂ := each 2 (by omega)
  rw [inter_eq_of_mem_walls (crossing_mem_walls next _)] at h₀ h₁ h₂
  have all := (add_le_add (add_le_add h₀ h₁) h₂).trans (le_of_eq_of_le (by ac_rfl)
    (add_le_add (add_le_add total total) (le_refl ((((Y 0).inter d + (Y 0).inter d : ℕ) : ℕ∞) +
      ((Y 0).inter d + (Y 0).inter d : ℕ) + ((Y 0).inter d + (Y 0).inter d : ℕ)))))
  simp only [← Nat.cast_add, Nat.cast_le] at all
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

end Lines

end MappingClasses
