import MappingClasses.Closed.Periodic.Defs
import MappingClasses.Closed.Pushing.Tree

/-!
# Sliding one wall along another

We think of a wall as its side, the interval on its left, so that `x.Nested y` says that `x` contains `y`. To *slide*
along the wall `y` by `k` *periods* is to apply the `k`-th power of the deck transformation with the axis `y`.

If `u` follows `y`, that is, crosses it from right to left, then its translates along `y` form an increasing sequence of
intervals. A second wall that follows `y` can cross many of them only if the two curves cross many times. So if the
curves cross at most three times, then only a bounded number of translates of one wall are close to the other
(`Close.lt_of_slide`). This takes the place of Ivanov's inequality (Fact 8.13) in Step 1 of Proposition 8.15.

The tactic `by_picture` settles a claim about the cyclic order of finitely many points from the facts that it is given.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {g : Perm T.Circle} {u v w x y z : T.Circle} {i j k : ℤ}

theorem ccw_map (hg : g ∈ T.mod) : Ccw (g x) (g y) (g z) ↔ Ccw x y z := (preservesOrder_of_mem_mod hg).ccw_iff

theorem follows_map (hg : g ∈ T.mod) : (g x).Follows (g y) ↔ x.Follows y := by
  simp only [Circle.Follows, Circle.rev_apply hg, ccw_map hg]

/-- Walls with one end in common have both ends in common. -/
theorem ends (x y : T.Circle) : (x.rev = y.rev ↔ x = y) ∧ (x.rev = y ↔ x = y.rev) :=
  ⟨⟨fun h => by simpa using congrArg Circle.rev h, congrArg _⟩, ⟨by rintro rfl; simp, by rintro rfl; simp⟩⟩

/-- The two ends of a wall are distinct, and each is the reverse of the other. This is stated for `by_picture`. -/
theorem back (x : T.Circle) : x.rev ≠ x ∧ x.rev.rev = x := ⟨x.rev_ne, x.rev_rev⟩

omit [T.IsClosed] in
theorem nested_trans (h : x.Nested y) (h' : y.Nested z) : x.Nested z := by by_picture [h, h']

omit [T.IsClosed] in
theorem nested_irrefl (x : T.Circle) : ¬ x.Nested x := by by_picture []

theorem nested_pow_apply (hg : g ∈ T.mod) (h : x.Nested (g x)) {m n : ℕ} (lt : m < n) :
    ((g ^ m) x).Nested ((g ^ n) x) := by
  have step (n : ℕ) : ((g ^ n) x).Nested ((g ^ (n + 1)) x) := by
    simpa [pow_succ] using (Circle.nested_apply_iff (pow_mem hg n)).2 h
  induction n, lt using Nat.le_induction with
  | base => exact step m
  | succ n _ ih => exact nested_trans ih (step n)

/-- A lift of finite order takes no side strictly into itself. -/
theorem not_nested_apply (hg : g ∈ T.mod) {n : ℕ} (pos : 0 < n) (pow : g ^ n = 1) (x : T.Circle) : ¬ x.Nested (g x) :=
  fun h => nested_irrefl x (by simpa [pow] using nested_pow_apply hg h pos)

theorem nested_rev : y.rev.Nested x.rev ↔ x.Nested y := by by_picture [back x, back y]

theorem nested_rev_comm : x.rev.Nested y ↔ y.rev.Nested x := by by_picture [back x, back y]

theorem rev_follows : x.rev.Follows y ↔ y.Follows x := by by_picture [back x, back y]

theorem transverse_iff : x.Transverse y ↔ y.Follows x ∨ y.rev.Follows x := by by_picture [back y]

/-! ## Translates -/

/-- The wall `u`, translated `k` times along `y`. -/
def slide (y : T.Circle) (k : ℤ) (u : T.Circle) : T.Circle := (y.push ^ k) u

theorem zpow_push_mem (y : T.Circle) (k : ℤ) : y.push ^ k ∈ T.pi := zpow_mem y.push_mem_pi k

theorem zpow_push_mem_mod (y : T.Circle) (k : ℤ) : y.push ^ k ∈ T.mod := pi_le_mod (zpow_push_mem y k)

omit [T.IsClosed] in
@[simp] theorem slide_zero : slide y 0 u = u := by simp [slide]

omit [T.IsClosed] in
@[simp] theorem slide_slide : slide y i (slide y j u) = slide y (i + j) u := by simp [slide, zpow_add]

theorem rev_slide : (slide y k u).rev = slide y k u.rev := Circle.rev_apply (zpow_push_mem_mod y k) u

theorem slide_along_rev : slide y.rev k u = slide y (-k) u := by simp [slide, Circle.push_rev]

@[simp] theorem slide_self : slide y k y = y := Perm.zpow_apply_eq_self_of_apply_eq_self y.push_apply_self k

@[simp] theorem slide_rev_self : slide y k y.rev = y.rev := by rw [← rev_slide, slide_self]

theorem slide_map (hg : g ∈ T.mod) : slide (g y) k (g u) = g (slide y k u) := by
  simp [slide, Circle.push_apply hg, conj_zpow]

theorem slide_mem_walls (y : T.Circle) (k : ℤ) (h : u ∈ x.walls) : slide y k u ∈ x.walls :=
  Circle.apply_mem_walls (zpow_push_mem y k) h

theorem ccw_slide (y : T.Circle) (k : ℤ) (h : Ccw u v w) : Ccw (slide y k u) (slide y k v) (slide y k w) :=
  (ccw_map (zpow_push_mem_mod y k)).2 h

theorem nested_slide (y : T.Circle) (k : ℤ) (h : u.Nested v) : (slide y k u).Nested (slide y k v) :=
  (Circle.nested_apply_iff (zpow_push_mem_mod y k)).2 h

theorem follows_slide (y : T.Circle) (k : ℤ) (h : u.Follows v) : (slide y k u).Follows (slide y k v) :=
  (follows_map (zpow_push_mem_mod y k)).2 h

theorem transverse_slide (y : T.Circle) (k : ℤ) (h : u.Transverse v) : (slide y k u).Transverse (slide y k v) :=
  (Circle.transverse_apply_iff (zpow_push_mem_mod y k)).2 h

theorem slide_follows (k : ℤ) (h : u.Follows y) : (slide y k u).Follows y := by simpa using follows_slide y k h

theorem slide_side (k : ℤ) (h : Ccw y u y.rev) : Ccw y (slide y k u) y.rev := by simpa using ccw_slide y k h

/-- The translates of a point on the left of `y` approach `y`. -/
theorem ccw_slide_of_lt (h : Ccw y u y.rev) (lt : i < j) : Ccw y (slide y j u) (slide y i u) := by
  have step (k : ℤ) : Ccw y (slide y (k + 1) u) (slide y k u) := by
    simpa [slide, add_comm k, zpow_add] using Circle.ccw_push (slide_side k h)
  induction j, (show i + 1 ≤ j from lt) using Int.leInduction with
  | base => exact step i
  | succ j le ih => exact (step j).trans (ih le)

/-- So do those of a point on its right. -/
theorem ccw_slide_of_lt' (h : Ccw y.rev u y) (lt : i < j) : Ccw y.rev (slide y i u) (slide y j u) := by
  simpa [slide_along_rev] using ccw_slide_of_lt (y := y.rev) (by simpa using h) (neg_lt_neg lt)

theorem slide_moves (y u : T.Circle) (pos : 0 < k) :
    (Ccw y u y.rev → Ccw y (slide y k u) u) ∧ (Ccw y.rev u y → Ccw u (slide y k u) y) := by
  refine ⟨fun h => by simpa using ccw_slide_of_lt h pos, fun h => ?_⟩
  have h₁ := ccw_slide_of_lt' h pos
  have h₂ := ccw_slide y k h
  simp only [slide_zero, slide_self, slide_rev_self] at h₁ h₂
  by_picture [h₁, h₂]

/-- A translation fixes only the ends of its wall. -/
theorem eq_zero_of_slide_eq (ne : u ≠ y) (ne' : u ≠ y.rev) (eq : slide y k u = u) : k = 0 := by
  have none {k : ℤ} (eq : slide y k u = u) : ¬ 0 < k := fun pos => by
    by_picture [y.rev_ne, ne, ne', eq, slide_moves y u pos]
  have := none eq
  have := none (k := -k) (by simpa using congrArg (slide y (-k)) eq.symm)
  omega

/-- The translates of a wall that follows `y` increase. -/
theorem slide_nested (h : u.Follows y) (lt : i < j) : (slide y j u).Nested (slide y i u) := by
  have right := ccw_slide_of_lt' h.2 lt
  simp only [← rev_slide] at right
  by_picture [slide_follows i h, slide_follows j h, ccw_slide_of_lt h.1 lt, right]

/-- The translates of a point cut the left side into fundamental intervals. -/
theorem exists_slide_between (hu : Ccw y u y.rev) (hv : Ccw y v y.rev) :
    ∃ k, Ccw y (slide y (k + 1) u) v ∧ ¬ Ccw y (slide y k u) v := by
  obtain ⟨n, hn⟩ := Circle.exists_ccw_pow_push hu hv
  obtain ⟨m, hm⟩ := Circle.exists_ccw_pow_push hv hu
  by_contra! none
  have all (k : ℤ) (le : k ≤ n) : Ccw y (slide y k u) v := by
    induction k, le using Int.leInductionDown with
    | base => simpa [slide] using hn
    | pred k _ ih => exact none _ (by simpa using ih)
  refine (all (-m) (by omega)).asymm ?_
  simpa using ccw_slide y (-m) (show Ccw y (slide y m v) u by simpa [slide] using hm)

/-- In one direction the sides of the translates shrink to the point `y.rev`. -/
theorem eventually_notMem_side (h : u.Follows y) (ne : z ≠ y.rev) :
    ∀ᶠ k in Filter.atBot, ¬ Ccw (slide y k u) z (slide y k u).rev := by
  obtain ⟨n, outside⟩ : ∃ k, ¬ Ccw (slide y k u) z (slide y k u).rev := by
    obtain left | right | rfl : Ccw y z y.rev ∨ Ccw y.rev z y ∨ z = y := by by_picture [ne, y.rev_ne]
    · obtain ⟨k, -, hk⟩ := exists_slide_between h.1 left
      exact ⟨k, by by_picture [slide_follows k h, left, hk]⟩
    · obtain ⟨k, hk, -⟩ := exists_slide_between (y := y.rev) (by simpa using h.2) (by simpa using right)
      rw [slide_along_rev, ← rev_slide] at hk
      exact ⟨-(k + 1), by by_picture [slide_follows (-(k + 1)) h, right, hk]⟩
    · exact ⟨0, by by_picture [slide_follows 0 h]⟩
  exact (Filter.eventually_lt_atBot n).mono fun k lt => by by_picture [slide_nested h lt, outside]

/-- In the other they exhaust all but the point `y`. -/
theorem eventually_mem_side (h : u.Follows y) (ne : z ≠ y) :
    ∀ᶠ k in Filter.atTop, Ccw (slide y k u) z (slide y k u).rev := by
  obtain ⟨n, outside⟩ := (eventually_notMem_side (z := z) (rev_follows.2 (rev_follows.2 h)) (by simpa using ne)).exists
  rw [slide_along_rev, ← rev_slide, Circle.rev_rev] at outside
  exact (Filter.eventually_gt_atTop (-n)).mono fun k lt => by by_picture [slide_nested h lt, outside]

/-! ## Little twisting -/

/-- Let `w` lie *beside* `y`, that is, neither cross it nor share its ends. Whether `w` crosses a wall that follows `y`
depends only on the end of that wall on the same side of `y` as `w`. -/
private theorem transverse_iff_of_beside (beside : ¬ y.Transverse w) (ne : w ≠ y ∧ w ≠ y.rev) :
    (Ccw y w y.rev ∧ Ccw y w.rev y.rev) ∧ (∀ {u : T.Circle}, u.Follows y → (w.Transverse u ↔ Linked w w.rev y u)) ∨
    (Ccw y.rev w y ∧ Ccw y.rev w.rev y) ∧
      ∀ {u : T.Circle}, u.Follows y → (w.Transverse u ↔ Linked w w.rev y u.rev) := by
  obtain h | h : Ccw y w y.rev ∧ Ccw y w.rev y.rev ∨ Ccw y.rev w y ∧ Ccw y.rev w.rev y := by
    by_picture [y.rev_ne, ne, beside, ends w y]
  exacts [.inl ⟨h, fun hu => by by_picture [hu, h]⟩, .inr ⟨h, fun hu => by by_picture [hu, h]⟩]

/-- A wall beside `y` cannot cross two consecutive translates, or it would cross its own translate. -/
theorem not_transverse_both (hu : u.Follows y) (beside : ¬ y.Transverse w) (ne : w ≠ y ∧ w ≠ y.rev)
    (h : w.Transverse u) : ¬ w.Transverse (slide y 1 u) := fun h' => by
  have simple := Circle.not_transverse_of_mem_walls (slide_mem_walls y 1 w.self_mem_walls)
  rw [Circle.Transverse, rev_slide] at simple
  have moved {z : T.Circle} (h : Linked w w.rev y z) : Linked (slide y 1 w) (slide y 1 w.rev) y (slide y 1 z) := by
    simpa using show Linked (slide y 1 w) (slide y 1 w.rev) (slide y 1 y) (slide y 1 z) from
      (preservesOrder_of_mem_mod (zpow_push_mem_mod y 1)).linked h
  obtain ⟨side, iff⟩ | ⟨side, iff⟩ := transverse_iff_of_beside beside ne
  · by_picture [(iff (slide_follows 1 hu)).1 h', (slide_moves y w one_pos).1 side.1,
      (slide_moves y w.rev one_pos).1 side.2, moved ((iff hu).1 h), simple]
  · rw [iff (slide_follows 1 hu), rev_slide] at h'
    by_picture [h', (slide_moves y w one_pos).2 side.1, (slide_moves y w.rev one_pos).2 side.2,
      moved ((iff hu).1 h), simple]

/-- If `v` crosses three nested walls, then a wall beside `y` that crosses `v` and the middle one crosses a second. -/
private theorem transverse_or {u₀ u₂ : T.Circle} (beside : ¬ y.Transverse w) (ne : w ≠ y ∧ w ≠ y.rev)
    (h₀ : u₀.Follows y) (h₁ : u.Follows y) (h₂ : u₂.Follows y) (hv : v.Follows y) (lower : u.Nested u₀)
    (upper : u₂.Nested u) (c₀ : v.Transverse u₀) (c₂ : v.Transverse u₂) (cv : w.Transverse v) (cu : w.Transverse u) :
    w.Transverse u₀ ∨ w.Transverse u₂ := by
  have o₀ : Ccw y u u₀ ∧ Ccw y u₀.rev u.rev := by by_picture [h₀, h₁, lower]
  have o₂ : Ccw y u₂ u ∧ Ccw y u.rev u₂.rev := by by_picture [h₁, h₂, upper]
  have ov : Ccw y v u₂ ∧ Ccw y v.rev u₀.rev ∨ Ccw y u₀ v ∧ Ccw y u₂.rev v.rev := by
    by_picture [h₀, h₂, nested_trans upper lower, hv, c₀, c₂]
  obtain ⟨-, iff⟩ | ⟨-, iff⟩ := transverse_iff_of_beside beside ne <;> rw [iff h₀, iff h₂]
  · by_picture [o₀.1, o₂.1, ov.imp And.left And.left, (iff hv).1 cv, (iff h₁).1 cu]
  · by_picture [o₀.2, o₂.2, ov.imp And.right And.right, (iff hv).1 cv, (iff h₁).1 cu]

/-- If `v` crosses six consecutive translates of `u`, then the middle four give different crossings on the surface. -/
private theorem not_crosses_six (hu : u.Follows y) (hv : v.Follows y) (few : v.CrossesAtMost u 3) :
    ¬ ∀ k, 0 < k → k < 7 → v.Transverse (slide y k u) := fun cross => by
  obtain ⟨L, short, listed⟩ := few
  have named (k : Fin 4) : ∃ m, ∃ w ∈ L, w = slide v m (slide y (k + 2) u) ∨ w.rev = slide v m (slide y (k + 2) u) := by
    have mem := slide_mem_walls y (k + 2) u.self_mem_walls
    rcases transverse_iff.1 (cross (k + 2) (by omega) (by omega)) with h | h
    · exact (listed _ mem h).imp fun m hm => ⟨_, hm, .inl rfl⟩
    · exact (listed _ (Circle.rev_mem_walls mem) h).imp fun m hm => ⟨slide v m _, hm, .inr (by rw [rev_slide]; simp)⟩
  choose m w mem eq using named
  obtain ⟨i, -, j, -, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .univ) (t := L.toFinset) (f := w)
    (by simpa using L.toFinset_card_le.trans_lt (by omega : L.length < 4)) fun k _ => by simpa using mem k
  -- A translation along `v` takes the `i`-th translate of `u` to the `j`-th, and takes `y` to a wall beside `y`.
  have moved : slide y (j + 2) u = slide v (-m j + m i) (slide y (i + 2) u) ∨
      (slide y (j + 2) u).rev = slide v (-m j + m i) (slide y (i + 2) u) := by
    have : slide v (m j) (slide y (j + 2) u) = slide v (m i) (slide y (i + 2) u) ∨
        (slide v (m j) (slide y (j + 2) u)).rev = slide v (m i) (slide y (i + 2) u) := by
      rcases eq i with hi | hi <;> rcases eq j with hj | hj <;> simp [← hi, ← hj, same]
    rw [rev_slide] at this
    exact this.imp (by simpa using congrArg (slide v (-m j)) ·) (by simpa using congrArg (slide v (-m j)) ·)
  generalize -m j + m i = n at moved
  have pos : n ≠ 0 := by
    rintro rfl
    rw [slide_zero] at moved
    rcases (by omega : (i + 2 : ℤ) < j + 2 ∨ (j + 2 : ℤ) < i + 2) with lt | lt <;>
      by_picture [moved, slide_nested hu lt]
  have mem := slide_mem_walls v n y.self_mem_walls
  have beside := Circle.not_transverse_of_mem_walls mem
  have ne : slide v n y ≠ y ∧ slide v n y ≠ y.rev :=
    ⟨fun h => pos (eq_zero_of_slide_eq hv.1.ne₁₂ hv.2.ne₂₃.symm h), Circle.apply_ne_rev (zpow_push_mem v n) y⟩
  have first : (slide v n y).Transverse (slide y (j + 2) u) := by
    by_picture [follows_slide v n (slide_follows (i + 2) hu), moved,
      ends (slide y (j + 2) u) (slide v n (slide y (i + 2) u))]
  have across : v.Follows (slide v n y) := by simpa using follows_slide v n hv
  rcases transverse_or beside ne (slide_follows (j + 1) hu) (slide_follows (j + 2) hu)
    (slide_follows (1 + (j + 2)) hu) hv (slide_nested hu (by omega)) (slide_nested hu (by omega))
    (cross _ (by omega) (by omega)) (cross _ (by omega) (by omega)) (.inl across) first with h | h
  · exact not_transverse_both (slide_follows _ hu) beside ne h (by rwa [slide_slide, add_comm, add_assoc])
  · exact not_transverse_both (slide_follows _ hu) beside ne first (by rwa [slide_slide])

/-- If the curves cross at most three times, then `v` contains `u` or lies within the seventh translate of `u`. -/
theorem slide_nested_of_not_nested (hu : u.Follows y) (hv : v.Follows y) (few : v.CrossesAtMost u 3)
    (h : ¬ v.Nested u) : (slide y 7 u).Nested v := by
  by_contra last
  refine not_crosses_six hu hv few fun k pos lt => ?_
  have lower : (slide y k u).Nested u := by simpa using slide_nested hu pos
  have h₁ : ¬ v.Nested (slide y k u) := fun k => h (nested_trans k lower)
  have h₂ : ¬ (slide y k u).Nested v := fun k => last (nested_trans (slide_nested hu lt) k)
  have h₃ : v ≠ slide y k u := fun k => h (k ▸ lower)
  by_picture [hv, slide_follows k hu, h₁, h₂, h₃, ends v (slide y k u)]

/-- Two walls that follow `y` are close if neither lies two periods beyond the other. -/
def Close (y u v : T.Circle) : Prop := ¬ v.Nested (slide y 2 u) ∧ ¬ u.Nested (slide y 2 v)

theorem close_map (hg : g ∈ T.mod) : Close (g y) (g u) (g v) ↔ Close y u v := by
  simp only [Close, slide_map hg, Circle.nested_apply_iff hg]

/-- Two walls are close if they begin within two periods of each other. -/
theorem close_of_between (hu : u.Follows y) (hv : v.Follows y) (h : Ccw y (slide y 2 u) v) (h' : ¬ Ccw y u v) :
    Close y u v :=
  ⟨by by_picture [hv, h, slide_follows 2 hu], by
    by_picture [hu, hv.1, h', slide_follows 2 hv, (slide_moves y v two_pos).1]⟩

/-- If the curves cross at most three times, then at most twelve translates of `v` are close to `u`. -/
theorem Close.lt_of_slide (h : Close y u v) (hu : u.Follows y) (hv : v.Follows y) (few : u.CrossesAtMost v 3)
    (h' : Close y u (slide y k v)) : k < 12 := by
  by_contra! le
  refine h'.1 (nested_trans (slide_nested hv (by omega : 11 < k)) ?_)
  have few' : u.CrossesAtMost (slide y 2 v) 3 := by
    rwa [Circle.CrossesAtMost, Circle.walls_eq (slide_mem_walls y 2 v.self_mem_walls)]
  simpa using nested_slide y 2 (slide_nested_of_not_nested (slide_follows 2 hv) hu few' h.2)

end Lines

end MappingClasses
