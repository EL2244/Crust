import MappingClasses.Closed.Periodic.Small

/-!
# Walking along the border of a region

Three walls that cross each other can be drawn in two ways, so the walls of several curves do not cut the plane into
well-defined regions. We can still *walk* along the border of a large region. From one wall we turn into a wall that
follows it and whose side misses that of the previous one, and among these we take the one that reaches furthest.

The sides of a periodic walk either go all the way around the circle, or sweep out an interval that contains both ends
or neither end of every wall (`IsPeriodicWalk.sweeps`). In the second case the walk runs along a *boundary line*, by
which we mean a lift of a boundary curve of the subsurface that the curves fill.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {g θ : Perm T.Circle} {Λ U : Set T.Circle} {w x y z : T.Circle}

/-- After `x` and `y`, the walk turns into `z`. -/
structure IsNext (Λ : Set T.Circle) (x y z : T.Circle) : Prop where
  mem : z ∈ Λ
  follows : z.Follows y
  misses : x.rev.Nested z
  furthest : ∀ w ∈ Λ, w.Follows y → x.rev.Nested w → ¬ Ccw y z.rev w.rev

theorem IsNext.unique (h : IsNext Λ x y z) (h' : IsNext Λ x y w) : z = w := by
  by_picture [h.follows, h'.follows, h.furthest w h'.mem h'.follows h'.misses, h'.furthest z h.mem h.follows h.misses,
    ends z w]

theorem IsNext.map (h : IsNext Λ x y z) (hg : g ∈ T.mod) (keeps : ∀ w, g w ∈ Λ ↔ w ∈ Λ) : IsNext Λ (g x) (g y) (g z) :=
  ⟨(keeps z).2 h.mem, (follows_map hg).2 h.follows,
    by rw [Circle.rev_apply hg, Circle.nested_apply_iff hg]; exact h.misses,
    g.surjective.forall.2 fun w => by
      simpa only [keeps, follows_map hg, Circle.rev_apply hg, Circle.nested_apply_iff hg, ccw_map hg]
        using h.furthest w⟩

/-- `X` lists the walls of a walk. -/
structure IsWalk (Λ : Set T.Circle) (X : ℕ → T.Circle) : Prop where
  mem : ∀ k, X k ∈ Λ
  chain : ∀ k, (X (k + 1)).Follows (X k)
  next : ∀ k, IsNext Λ (X k) (X (k + 1)) (X (k + 2))

/-! ## Chains of walls

In a *chain*, each wall follows the one before. -/

/-- The sides of a chain cover everything between its first and its last wall. -/
theorem exists_mem_side_of_ccw {X : ℕ → T.Circle} (chain : ∀ k, (X (k + 1)).Follows (X k)) {j k : ℕ} (le : j ≤ k)
    (h : Ccw (X j) z (X k) ∨ z = X k ∧ z ≠ X j) : ∃ i, j ≤ i ∧ i < k ∧ z ∈ (X i).side := by
  induction k, le using Nat.le_induction with
  | base => simp at h
  | succ k le ih =>
    by_cases last : Ccw (X k) z (X k).rev
    · exact ⟨k, le, by omega, last⟩
    · obtain ⟨i, le, lt, mem⟩ := ih (by by_picture [chain k, last, h])
      exact ⟨i, le, by omega, mem⟩

/-- A chain that passes its own beginning covers the circle. -/
theorem exists_mem_side_of_wraps {X : ℕ → T.Circle} (chain : ∀ k, (X (k + 1)).Follows (X k)) {j k : ℕ} (le : j ≤ k)
    (wraps : Ccw (X k) (X j) (X k).rev) (z : T.Circle) : ∃ i, j ≤ i ∧ i ≤ k ∧ z ∈ (X i).side := by
  by_cases last : Ccw (X k) z (X k).rev
  · exact ⟨k, le, le_rfl, last⟩
  · obtain ⟨i, le, lt, mem⟩ := exists_mem_side_of_ccw (z := z) chain le (by by_picture [wraps, last])
    exact ⟨i, le, lt.le, mem⟩

/-- The sides of a chain that never passes itself come one after another. -/
theorem ccw_of_mem_side {X : ℕ → T.Circle} (chain : ∀ k, (X (k + 1)).Follows (X k))
    (misses : ∀ k, (X k).rev.Nested (X (k + 2))) (never : ∀ k, ¬ Ccw (X k) (X 0) (X k).rev) {j k : ℕ} (le : j + 2 ≤ k)
    (hw : Ccw (X j) w (X j).rev) (hz : Ccw (X k) z (X k).rev) : Ccw (X 0) w z := by
  have start : Ccw (X 0) w (X k) := by
    clear hz
    induction k, le using Nat.le_induction with
    | base => by_picture [chain j, hw, never j, never (j + 1), (chain (j + 1) : (X (j + 2)).Follows _), (misses j).1]
    | succ k _ ih => by_picture [ih, never k, chain k]
  by_picture [start, never k, hz]

/-! ## The interval that a walk sweeps out -/

/-- No two points outside `U` separate two points of `U`. -/
def IsInterval (U : Set T.Circle) : Prop := ∀ a ∈ U, ∀ b ∈ U, ∀ c ∉ U, ∀ d ∉ U, ¬ Linked a b c d

/-- Each of the two sets cuts the other, and its complement, in two. -/
def Overlap (U V : Set T.Circle) : Prop :=
  (∃ x, x ∈ U ∧ x ∈ V) ∧ (∃ x, x ∈ U ∧ x ∉ V) ∧ (∃ x, x ∉ U ∧ x ∈ V) ∧ ∃ x, x ∉ U ∧ x ∉ V

/-- `U` is the side of a line that no wall of `Λ` crosses. -/
structure IsUncrossed (Λ U : Set T.Circle) : Prop where
  interval : IsInterval U
  rev_mem : ∀ w ∈ Λ, w.rev ∈ U ↔ w ∈ U

theorem IsUncrossed.preimage (h : IsUncrossed Λ U) (hg : g ∈ T.mod) (keeps : ∀ w ∈ Λ, g w ∈ Λ) :
    IsUncrossed Λ (g ⁻¹' U) :=
  ⟨fun _ ha _ hb _ hc _ hd l => h.interval _ ha _ hb _ hc _ hd ((preservesOrder_of_mem_mod hg).linked l),
    fun w hw => by simpa [Circle.rev_apply hg] using h.rev_mem _ (keeps w hw)⟩

/-- `U` is the side of a boundary line of the subsurface that `Λ` fills, and `θ` translates along this line. -/
structure Sweeps (Λ : Set T.Circle) (θ : Perm T.Circle) (U : Set T.Circle) : Prop extends IsUncrossed Λ U where
  meets : ∃ w ∈ Λ, w ∈ U
  apply_mem : ∀ z, θ z ∈ U ↔ z ∈ U
  forward : ∀ z ∈ U, Ccw z (θ z) (θ (θ z))
  not_overlap : ∀ V, IsUncrossed Λ V → ¬ Overlap U V

/-- The walk `X` is periodic, and `θ` advances it by `p` steps. -/
structure IsPeriodicWalk (Λ : Set T.Circle) (X : ℕ → T.Circle) (θ : Perm T.Circle) (p : ℕ) : Prop
    extends IsWalk Λ X where
  mem_pi : θ ∈ T.pi
  pos : 0 < p
  shift : ∀ k, θ (X k) = X (k + p)

/-- The union of the sides of a walk with the period `θ`, if it is continued backwards too. -/
def swept (X : ℕ → T.Circle) (θ : Perm T.Circle) : Set T.Circle := {z | ∃ n k : ℕ, (θ ^ n) z ∈ (X k).side}

namespace IsPeriodicWalk

variable {X : ℕ → T.Circle} {p : ℕ} (W : IsPeriodicWalk Λ X θ p)
include W

theorem pow_mem (n : ℕ) : θ ^ n ∈ T.mod := pi_le_mod (Subgroup.pow_mem _ W.mem_pi n)

theorem apply_mem_side {k : ℕ} (h : z ∈ (X k).side) : θ z ∈ (X (k + p)).side := by
  have hθ := pi_le_mod W.mem_pi
  rw [← W.shift]
  exact (Circle.rev_apply hθ _ ▸ (ccw_map hθ).2 h : Ccw _ _ _)

theorem eventually_mem_side (h : z ∈ swept X θ) : ∀ᶠ n : ℕ in Filter.atTop, ∃ k, (θ ^ n) z ∈ (X (k + 2)).side := by
  obtain ⟨N, k, h⟩ := h
  have := W.pos
  refine Filter.eventually_atTop.2 ⟨N + 2, fun n le => ?_⟩
  induction n, le using Nat.le_induction with
  | base =>
    refine ⟨k + p + p - 2, ?_⟩
    simpa [pow_succ', show k + p + p - 2 + 2 = k + p + p by omega] using W.apply_mem_side (W.apply_mem_side h)
  | succ n _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k + p, by simpa [pow_succ', add_right_comm] using W.apply_mem_side h⟩

theorem apply_mem : θ z ∈ swept X θ ↔ z ∈ swept X θ :=
  ⟨fun ⟨n, k, h⟩ => ⟨n + 1, k, by simpa [pow_succ] using h⟩,
    fun ⟨n, k, h⟩ => ⟨n, k + p, by rw [← Perm.mul_apply, ← pow_succ, pow_succ']; exact W.apply_mem_side h⟩⟩

/-- Consecutive sides overlap, so their union is an interval. -/
theorem isInterval : IsInterval (swept X θ) := by
  intro a ha b hb c hc d hd linked
  obtain ⟨n, ⟨j, ha⟩, k, hb⟩ := ((W.eventually_mem_side ha).and (W.eventually_mem_side hb)).exists
  have linked := (preservesOrder_of_mem_mod (W.pow_mem n)).linked linked
  have key {a b c d : T.Circle} {j k : ℕ} (le : j ≤ k) (ha : Ccw (X j) a (X j).rev) (hb : Ccw (X k) b (X k).rev)
      (hc : ∀ i, ¬ Ccw (X i) c (X i).rev) (hd : ∀ i, ¬ Ccw (X i) d (X i).rev) : ¬ Linked a b c d := by
    have h₁ := mt (exists_mem_side_of_ccw (z := c) W.chain le) fun ⟨i, _, _, h⟩ => hc i h
    have h₂ := mt (exists_mem_side_of_ccw (z := d) W.chain le) fun ⟨i, _, _, h⟩ => hd i h
    by_picture [h₁, h₂, hc j, hd j, ha, hc k, hd k, hb]
  have hc (i : ℕ) : ¬ Ccw (X i) ((θ ^ n) c) (X i).rev := fun h => hc ⟨_, i, h⟩
  have hd (i : ℕ) : ¬ Ccw (X i) ((θ ^ n) d) (X i).rev := fun h => hd ⟨_, i, h⟩
  rcases le_total (j + 2) (k + 2) with le | le
  exacts [key le ha hb hc hd linked, key le hb ha hc hd linked.swap_left]

/-- A wall that left the interval would reach further than the walk does. -/
theorem rev_mem (hw : w ∈ Λ) (few : FewCurves Λ) (h : w ∈ swept X θ) : w.rev ∈ swept X θ := by
  by_contra outside
  obtain ⟨n, k, h⟩ := (W.eventually_mem_side h).exists
  replace h : (θ ^ (n + 2)) w ∈ (X (k + p + p + 2)).side := by
    simpa [pow_succ', add_right_comm _ 2] using W.apply_mem_side (W.apply_mem_side h)
  have outside (i : ℕ) : ¬ Ccw (X i) ((θ ^ (n + 2)) w).rev (X i).rev := fun h =>
    outside ⟨n + 2, i, Circle.rev_apply (W.pow_mem _) w ▸ h⟩
  have hw := few.walls_subset hw (Circle.apply_mem_walls (Subgroup.pow_mem _ W.mem_pi (n + 2)) w.self_mem_walls)
  generalize (θ ^ (n + 2)) w = v at h outside hw
  have earlier (i : ℕ) (h : Ccw (X (i + 2)) v (X (i + 2)).rev) : Ccw (X (i + 1)) v (X (i + 1)).rev := by
    have h₁ : v.rev ≠ X (i + 1) := fun eq => outside i (eq ▸ (W.chain i).1)
    have h₂ : v.rev ≠ (X (i + 3)).rev := by by_picture [(W.chain (i + 3) : (X (i + 4)).Follows _), outside (i + 4)]
    have N : IsNext Λ (X (i + 1)) (X (i + 2)) (X (i + 3)) := W.next (i + 1)
    by_picture [back (X (i + 1)), (W.chain (i + 1) : (X (i + 2)).Follows _), N.follows, N.misses, outside (i + 1),
      outside (i + 2), outside (i + 3), h₁, h₂, h, ends v (X (i + 1)), N.furthest v hw]
  obtain ⟨i, eq⟩ : ∃ i, k + p + p = i + 2 := ⟨k + p + p - 2, by have := W.pos; omega⟩
  rw [eq] at h
  have h : Ccw (X (i + 2 + 2)) v (X (i + 2 + 2)).rev := h
  have h' : Ccw (X (i + 2)) v (X (i + 2)).rev := earlier (i + 1) (earlier (i + 2) h)
  by_picture [back (X (i + 2)), (W.next (i + 2)).misses, h, h']

/-- The walls of the walk hang together, so they stay on one side of every line that none of them crosses. -/
theorem not_overlap (few : FewCurves Λ) {V : Set T.Circle} (hV : IsUncrossed Λ V) : ¬ Overlap (swept X θ) V := by
  have moved (n : ℕ) : IsUncrossed Λ (⇑(θ ^ n)⁻¹ ⁻¹' V) := hV.preimage (inv_mem (W.pow_mem n)) fun w hw =>
    few.walls_subset hw (Circle.apply_mem_walls (inv_mem (Subgroup.pow_mem _ W.mem_pi n)) w.self_mem_walls)
  have across {V : Set T.Circle} (hV : IsUncrossed Λ V) {k : ℕ} {a b : T.Circle} (l : Linked (X k) (X k).rev a b)
      (same : a ∈ V ↔ b ∈ V) : a ∈ V ↔ X k ∈ V := by
    have := hV.rev_mem _ (W.mem k)
    have h₁ := fun h₁ h₂ h₃ h₄ => hV.interval (X k) h₁ (X k).rev h₂ a h₃ b h₄ l
    have h₂ := fun h₁ h₂ h₃ h₄ => hV.interval a h₁ b h₂ (X k) h₃ (X k).rev h₄ l.symm
    tauto
  have along {V : Set T.Circle} (hV : IsUncrossed Λ V) (k : ℕ) : X k ∈ V ↔ X 0 ∈ V := by
    induction k with
    | zero => rfl
    | succ k ih => exact (across hV (.inl (W.chain k)) (hV.rev_mem _ (W.mem _)).symm).trans ih
  have start (n : ℕ) : (θ ^ n)⁻¹ (X 0) ∈ V ↔ X 0 ∈ V := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine (along (moved (n + 1)) (0 + p)).symm.trans (.trans ?_ ih)
      rw [← W.shift]
      simp [pow_succ']
  have key {a b : T.Circle} (ha : a ∈ swept X θ) (hb : b ∉ swept X θ) (same : a ∈ V ↔ b ∈ V) : a ∈ V ↔ X 0 ∈ V := by
    obtain ⟨n, k, ha : Ccw _ _ _⟩ := (W.eventually_mem_side ha).exists
    have hb (i : ℕ) : ¬ Ccw (X i) ((θ ^ n) b) (X i).rev := fun h => hb ⟨n, i, h⟩
    have h₁ : (θ ^ n) b ≠ X (k + 2) := fun eq => hb (k + 1) (eq ▸ (W.chain _).1)
    have l : Linked (X (k + 2)) (X (k + 2)).rev ((θ ^ n) a) ((θ ^ n) b) := by
      by_picture [ha, hb (k + 2), h₁, W.chain (k + 2), hb (k + 2 + 1)]
    simpa using ((across (moved n) l (by simpa using same)).trans (along (moved n) _)).trans (start n)
  rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, d, hd, hd'⟩
  exact hb' ((key hb hd (iff_of_false hb' hd')).2 ((key ha hc (iff_of_true ha' hc')).1 ha'))

/-- A periodic walk that never passes its own beginning runs along a boundary line. -/
theorem sweeps (few : FewCurves Λ) (never : ∀ k, ¬ Ccw (X k) (X 0) (X k).rev) : Sweeps Λ θ (swept X θ) where
  interval := W.isInterval
  rev_mem w hw := ⟨fun h => by simpa using W.rev_mem (few.rev_mem hw) few h, W.rev_mem hw few⟩
  meets := ⟨X 1, W.mem 1, 0, 0, (W.chain 0).1⟩
  apply_mem _ := W.apply_mem
  not_overlap _ := W.not_overlap few
  forward z := fun ⟨n, k, h₀⟩ => by
    have two : p ≠ 1 := fun eq => Circle.not_transverse_of_mem_walls
      (Circle.apply_mem_walls W.mem_pi (X 0).self_mem_walls) (by rw [W.shift, eq]; exact .inl (W.chain 0))
    have := W.pos
    have step {k : ℕ} {z : T.Circle} (h : z ∈ (X k).side) : Ccw (X 0) z (θ z) :=
      ccw_of_mem_side W.chain (fun k => (W.next k).misses) never (by omega) h (W.apply_mem_side h)
    have comm (z : T.Circle) : (θ ^ n) (θ z) = θ ((θ ^ n) z) := Function.Commute.iterate_self θ n z
    rw [← ccw_map (W.pow_mem n)]
    simp only [comm]
    by_picture [step h₀, step (W.apply_mem_side h₀)]

end IsPeriodicWalk

end Lines

end MappingClasses
