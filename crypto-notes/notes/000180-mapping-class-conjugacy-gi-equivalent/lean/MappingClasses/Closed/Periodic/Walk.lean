import MappingClasses.Closed.Periodic.Boundary
import MappingClasses.Circle.Rotation

/-!
# A short walk finds every rotation

This takes the place of Step 2 of Proposition 8.15, which finds two loops in the quotient orbifold. It needs no metric.

Let some images of a curve under a finite cyclic group cross each other, and let `G` be the group of all lifts. A *flag*
is a pair of their walls of which the second follows the first. Up to the fundamental group there are finitely many, and
we fix a list `Φ` of *standard* ones. A *step* is a member of `G` that takes some standard flag to `(y, z)`, where
`(x, y)` is standard and `z` crosses `y` close to `x`. A walk in the sense of `Border` goes from flag to flag, and so
gives a product of steps. We show that every rotation is conjugate to such a product for a walk of polynomial length,
followed by four more steps, unless some walk runs along a boundary line (`IsSurvey.isFound`).

Suppose that every wall passes the centre of the rotation on one side. The nearest walls overlap, and we always go on to
the one that reaches furthest. This greedy choice is the choice of the walk, which does not depend on the rotation. So
the walk goes around the centre, and passes the image of its first flag. In the other cases a wall crosses its image, or
is reversed, or three walls enclose the centre, and four steps suffice without a walk.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} [T.IsClosed] {G : Subgroup (Perm T.Circle)} {Λ : Set T.Circle} {g g' ψ : Perm T.Circle}
  {Φ : List (T.Circle × T.Circle)} {S W : Set (Perm T.Circle)} {x y z : T.Circle} {X : ℕ → T.Circle} {n q : ℕ}

/-- `Λ` consists of the walls of finitely many curves, which the group `G` permutes, and each of them is crossed. -/
structure IsGrid (G : Subgroup (Perm T.Circle)) (Λ : Set T.Circle) : Prop where
  pi_le : T.pi ≤ G
  le_mod : G ≤ T.mod
  few : FewCurves Λ
  nonempty : Λ.Nonempty
  apply_mem : ∀ g ∈ G, ∀ x, g x ∈ Λ ↔ x ∈ Λ
  crossed : ∀ y ∈ Λ, ∃ u ∈ Λ, u.Follows y

/-! ## Walls and a lift of finite order -/

/-- If a wall crosses its image, then its second image crosses the first close to it. Otherwise a translate of the wall
would lie within its own image. -/
theorem close_of_apply_follows (hψ : ψ ∈ T.mod) (pos : 0 < n) (pow : ψ ^ n = 1) (h : (ψ x).Follows x) :
    Close (ψ x) x.rev (ψ (ψ x)) := by
  have half {x : T.Circle} (h : (ψ x).Follows x) : ¬ (slide (ψ x) (-2) x.rev).Nested (ψ (ψ x)) := fun far => by
    have h₁ := slide_follows (-1) (rev_follows.2 h)
    have h₂ := slide_follows (-2) (rev_follows.2 h)
    have between := slide_nested (rev_follows.2 h) (by omega : (-2 : ℤ) < -1)
    have inside : (ψ x).rev.Nested (ψ (slide (ψ x) (-1) x.rev)) := by
      rw [Circle.rev_apply hψ, Circle.nested_apply_iff hψ]
      simpa using slide_nested (rev_follows.2 h) (by omega : (-1 : ℤ) < 0)
    have both := not_transverse_both (w := ψ (slide (ψ x) (-1) x.rev)) h₂
    rw [slide_slide, show (1 + -2 : ℤ) = -1 by rfl] at both
    generalize slide (ψ x) (-1) x.rev = m at h₁ between inside both
    by_picture [back (ψ x), h₁, h₂, between, (follows_map hψ).2 h, far, inside, (follows_map hψ).2 h₁, ends (ψ m) m,
      not_nested_apply hψ pos pow m, both]
  refine ⟨fun k => half (x := x.rev) ?_ ?_, fun k => half h (by simpa using nested_slide (ψ x) (-2) k)⟩
  · rwa [← Circle.rev_apply hψ, rev_follows, rev_follows]
  · simpa [← Circle.rev_apply hψ, slide_along_rev, rev_slide] using nested_rev.2 k

/-- Unless three of them cover the circle, the nearest walls carry a walk. -/
theorem Surrounds.exists_isWalk (S : Surrounds Λ ψ) (grid : IsGrid G Λ)
    (large : ∀ x y z, Nearest Λ ψ x → Nearest Λ ψ y → Nearest Λ ψ z → y.Follows x → z.Follows y → ¬ x.Follows z) :
    ∃ X, IsWalk Λ X ∧ ∀ k, Nearest Λ ψ (X k) := by
  have greedy (y : T.Circle) (hy : Nearest Λ ψ y) :
      ∃ z, (Nearest Λ ψ z ∧ z.Follows y) ∧ ∀ w, Nearest Λ ψ w ∧ w.Follows y → ¬ Ccw y z.rev w.rev := by
    obtain ⟨u, hu, follows⟩ := grid.crossed y hy.mem
    obtain ⟨k, small⟩ := S.exists_small_slide hu follows
    obtain ⟨z, hz, follows, -⟩ := S.exists_nearest_follows hy (S.few.slide_mem y k hu) small (slide_follows k follows)
    exact exists_furthest (S.finite_nearest_follows y) ⟨z, hz, follows⟩ y Circle.rev
  choose! next good furthest using greedy
  have turn {x : T.Circle} (hx : Nearest Λ ψ x) : IsNext Λ x (next x) (next (next x)) := by
    obtain ⟨hy, h₁⟩ := good x hx
    obtain ⟨hz, h₂⟩ := good _ hy
    refine ⟨hz.mem, h₂, ?_, fun w hw follows misses => ?_⟩
    · by_picture [back x, h₁, h₂, S.nearest_cases hx hz, large _ _ _ hx hy hz h₁ h₂, fun h => furthest x hx _ ⟨hz, h⟩]
    · obtain ⟨v, hv, h₃, le⟩ := S.exists_nearest_follows hy hw (S.small_of_misses hx hw misses) follows
      by_picture [h₃.2, le, furthest _ hy v ⟨hv, h₃⟩]
  obtain ⟨x, hx⟩ : ∃ x, Nearest Λ ψ x := by
    obtain ⟨x, hx⟩ := grid.nonempty
    rcases S.small x hx with h | h
    exacts [(h.exists_nearest S.mem_mod S.few hx).imp fun _ => And.left,
      (h.exists_nearest S.mem_mod S.few (S.few.rev_mem hx)).imp fun _ => And.left]
  let X (k : ℕ) : T.Circle := k.rec x fun _ => next
  have all (k : ℕ) : Nearest Λ ψ (X k) := k.rec hx fun _ h => (good _ h).1
  exact ⟨X, ⟨fun k => (all k).mem, fun k => (good _ (all k)).2, fun k => turn (all k)⟩, all⟩

theorem Surrounds.follows_of_mem_side (S : Surrounds Λ ψ) (hx : Nearest Λ ψ x) (hy : Nearest Λ ψ y)
    (h : Ccw x y x.rev) : y.Follows x := by
  by_picture [back x, h, S.nearest_cases hx hy]

/-! ## Flags, steps and walks -/

/-- `g` takes a standard flag to the flag `(x, y)`. -/
def Places (G : Subgroup (Perm T.Circle)) (Φ : List (T.Circle × T.Circle)) (g : Perm T.Circle)
    (x y : T.Circle) : Prop :=
  g ∈ G ∧ ∃ F ∈ Φ, g F.1 = x ∧ g F.2 = y

omit [T.IsClosed] in
theorem Places.mul (h : Places G Φ g x y) (hψ : ψ ∈ G) : Places G Φ (ψ * g) (ψ x) (ψ y) :=
  let ⟨hg, F, hF, h₁, h₂⟩ := h
  ⟨mul_mem hψ hg, F, hF, congrArg ψ h₁, congrArg ψ h₂⟩

/-- Every flag is a translate of one in the list `Φ`, and the set `S` contains all steps. -/
structure IsSurvey (G : Subgroup (Perm T.Circle)) (Λ : Set T.Circle) (Φ : List (T.Circle × T.Circle))
    (S : Set (Perm T.Circle)) : Prop extends IsGrid G Λ where
  flags : ∀ x ∈ Λ, ∀ y ∈ Λ, y.Follows x → ∃ p ∈ T.pi, Places G Φ p x y
  steps : ∀ s ∈ G, ∀ F ∈ Φ, ∀ F' ∈ Φ, s F'.1 = F.2 → Close F.2 F.1.rev (s F'.2) → s ∈ S

/-- If a walk begins with a standard flag, then each flag that it reaches within `N` moves is the image of a standard
flag under a member of `W`. -/
def Traces (G : Subgroup (Perm T.Circle)) (Λ : Set T.Circle) (Φ : List (T.Circle × T.Circle)) (W : Set (Perm T.Circle))
    (N : ℕ) : Prop :=
  ∀ X, IsWalk Λ X → (X 0, X 1) ∈ Φ → ∀ k ≤ N, ∃ g ∈ W, Places G Φ g (X k) (X (k + 1))

/-- Up to conjugacy, `ψ` is a member of `W` followed by four steps. -/
def IsFound (W S : Set (Perm T.Circle)) (ψ : Perm T.Circle) : Prop :=
  ∃ p ∈ T.pi, ∃ w ∈ W, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, p⁻¹ * ψ * p = w * a * b * c * d

/-- The `q`-th power of the quotient of two members of `W` is a loop that translates along a boundary line. -/
def RevealsBoundary (Λ : Set T.Circle) (W : Set (Perm T.Circle)) (q : ℕ) : Prop :=
  ∃ g ∈ W, ∃ g' ∈ W, (g' * g⁻¹) ^ q ∈ T.pi ∧ ∃ U, Sweeps Λ ((g' * g⁻¹) ^ q) U

/-- A walk soon becomes periodic, because it comes to a second image of some standard flag. -/
theorem Traces.exists_isPeriodicWalk (traces : Traces G Λ Φ W n) (grid : IsGrid G Λ) (le : Φ.length ≤ n) (pos : 0 < q)
    (pow : ∀ g ∈ G, g ^ q ∈ T.pi) (walk : IsWalk Λ X) (start : (X 0, X 1) ∈ Φ) : ∃ g ∈ W, ∃ g' ∈ W, ∃ i d,
      i + d ≤ Φ.length ∧ IsPeriodicWalk Λ (fun k => X (i + 1 + k)) ((g' * g⁻¹) ^ q) (q * d) := by
  classical
  choose! g hW hG F hF h₁ h₂ using fun k (h : k ≤ Φ.length) => traces X walk start k (h.trans le)
  obtain ⟨i, d, hd, le, same⟩ : ∃ i d, 0 < d ∧ i + d ≤ Φ.length ∧ F i = F (i + d) := by
    obtain ⟨i, hi, j, hj, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .range (Φ.length + 1))
      (t := Φ.toFinset) (f := F) (by simpa [Nat.lt_succ_iff] using Φ.toFinset_card_le)
      fun k hk => by simpa using hF k (by simpa [Nat.lt_succ_iff] using hk)
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨i, j - i, by omega, by omega, by rwa [Nat.add_sub_cancel' lt.le]⟩
    · exact ⟨j, i - j, by omega, by omega, by rw [Nat.add_sub_cancel' lt.le, same]⟩
  have hi : i ≤ Φ.length := by omega
  have hθ := mul_mem (hG _ le) (inv_mem (hG i hi))
  refine ⟨_, hW i hi, _, hW _ le, i, d, le, ⟨fun _ => walk.mem _, fun _ => walk.chain _, fun _ => walk.next _⟩,
    pow _ hθ, Nat.mul_pos pos hd, fun k => ?_⟩
  have once (k : ℕ) : (g (i + d) * (g i)⁻¹) (X (i + k)) = X (i + d + k) ∧
      (g (i + d) * (g i)⁻¹) (X (i + k + 1)) = X (i + d + k + 1) := by
    induction k with
    | zero => simp [← h₁ i hi, ← h₂ i hi, ← h₁ _ le, ← h₂ _ le, same]
    | succ k ih =>
      have := (walk.next (i + k)).map (grid.le_mod hθ) (grid.apply_mem _ hθ)
      rw [ih.1, ih.2] at this
      exact ⟨ih.2, this.unique (walk.next _)⟩
  clear pos pow
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', Perm.mul_apply, ih, add_assoc, (once _).1]; congr 1; ring

/-- Let only finitely many walls of a walk begin in the side of any one of them, as is true of nearest walls. Then the
walk soon goes around the circle, or else it runs along a boundary line. -/
theorem Traces.covers_or_reveals (traces : Traces G Λ Φ W ((q + 1) * Φ.length)) (grid : IsGrid G Λ) (pos : 0 < q)
    (pow : ∀ g ∈ G, g ^ q ∈ T.pi) (walk : IsWalk Λ X) (start : (X 0, X 1) ∈ Φ)
    (finite : ∀ k, {z | z ∈ Set.range X ∧ z ∈ (X k).side}.Finite) :
    (∀ z, ∃ k ≤ (q + 1) * Φ.length, z ∈ (X (k + 1)).side) ∨ RevealsBoundary Λ W q := by
  obtain ⟨g, hg, g', hg', i, d, le, P⟩ :=
    traces.exists_isPeriodicWalk grid (Nat.le_mul_of_pos_left _ q.succ_pos) pos pow walk start
  by_cases never : ∀ k, ¬ Ccw (X (i + 1 + k)) (X (i + 1)) (X (i + 1 + k)).rev
  · exact .inr ⟨g, hg, g', hg', P.mem_pi, _, P.sweeps grid.few never⟩
  obtain ⟨k, wraps⟩ := not_forall_not.1 never
  generalize (g' * g⁻¹) ^ q = θ at P
  have fin : (Set.range X).Finite :=
    ((Finset.range (i + 1 + k + 1)).finite_toSet.biUnion fun j _ => finite j).subset fun z hz =>
      let ⟨j, _, le, mem⟩ := exists_mem_side_of_wraps P.chain k.zero_le wraps z
      Set.mem_iUnion₂.2 ⟨i + 1 + j, by simp; omega, hz, mem⟩
  have shift (m k : ℕ) : (θ ^ m) (X (i + 1 + k)) ∈ Set.range X := by
    induction m generalizing k with
    | zero => simp
    | succ m ih => rw [pow_succ, Perm.mul_apply, P.shift]; exact ih _
  -- The period permutes finitely many walls, so it has finite order and is trivial.
  obtain rfl : θ = 1 := by
    obtain ⟨a, b, lt, same⟩ :=
      (fin.prod fin).exists_lt_map_eq_of_forall_mem fun m => Set.mk_mem_prod (shift m 0) (shift m 1)
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj same
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    simp only [pow_add, Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq] at h₀ h₁
    obtain ⟨t, eq⟩ := Circle.exists_eq_zpow_push (Subgroup.pow_mem _ P.mem_pi m) h₀.symm
    obtain rfl := eq_zero_of_slide_eq (walk.chain (i + 1)).1.ne₁₂.symm (walk.chain (i + 1)).1.ne₂₃ (eq ▸ h₁.symm :)
    exact eq_one_of_pow_eq_one P.mem_pi (by omega : 0 < m) (by simpa using eq)
  -- So the walk closes up within one period.
  obtain ⟨p, eq⟩ := Nat.exists_eq_succ_of_ne_zero P.pos.ne'
  have back : X (i + 1 + (p + 1)) = X (i + 1) := by simpa [eq] using (P.shift 0).symm
  refine .inl fun z => ?_
  obtain ⟨j, -, hj, mem⟩ := exists_mem_side_of_wraps P.chain p.zero_le (by simpa only [back] using (P.chain p).1) z
  have := Nat.mul_le_mul_left q (by omega : d ≤ Φ.length)
  exact ⟨i + j, by rw [add_mul]; omega, by rwa [add_right_comm]⟩

namespace IsSurvey

variable (A : IsSurvey G Λ Φ S)
include A

/-- Two consecutive flags whose crossings are close differ by a step. -/
theorem step (h : Places G Φ g x y) (h' : Places G Φ g' y z) (close : Close y x.rev z) : g⁻¹ * g' ∈ S := by
  obtain ⟨hg, F, hF, rfl, rfl⟩ := h
  obtain ⟨hg', F', hF', eq, rfl⟩ := h'
  refine A.steps _ (mul_mem (inv_mem hg) hg') F hF F' hF' (by simp [eq]) ((close_map (A.le_mod hg)).1 ?_)
  simpa [Circle.rev_apply (A.le_mod hg)] using close

/-- A half turn about a point of a wall takes two steps. -/
theorem isFound_of_reverses (hW : 1 ∈ W) (hS : 1 ∈ S) (hψ : ψ ∈ G) (hx : x ∈ Λ) (eq : ψ x = x.rev) : IsFound W S ψ := by
  have mod := A.le_mod hψ
  obtain ⟨u, hu, follows, close⟩ : ∃ u ∈ Λ, u.Follows x ∧ Close x.rev u.rev (ψ u) := by
    obtain ⟨u, hu, follows⟩ := A.crossed x hx
    have h₁ : u.rev.Follows x.rev := rev_follows.2 (rev_follows.2 follows)
    have h₂ : (ψ u).Follows x.rev := eq ▸ (follows_map mod).2 follows
    obtain ⟨k, lower, upper⟩ := exists_slide_between h₁.1 h₂.1
    refine ⟨_, A.few.slide_mem x (-(k / 2)) hu, slide_follows _ follows, ?_⟩
    rw [← slide_map mod, eq, rev_slide, ← slide_along_rev, ← close_map (zpow_push_mem_mod x.rev (k / 2))]
    show Close (slide ..) (slide ..) (slide ..)
    simp only [slide_self, slide_slide, add_neg_cancel, slide_zero]
    obtain even | odd : k / 2 + k / 2 = k ∨ k / 2 + k / 2 = k - 1 := by omega
    · exact close_of_between (slide_follows _ h₁) h₂ (by
        rw [slide_slide]; exact (ccw_slide_of_lt h₁.1 (by omega)).trans lower) (by rwa [even])
    · refine close_of_between (slide_follows _ h₁) h₂ (by rwa [slide_slide, show 2 + (k / 2 + k / 2) = k + 1 by omega])
        fun h => upper ((ccw_slide_of_lt h₁.1 (by omega)).trans h)
  obtain ⟨p, hp, h₀⟩ := A.flags x hx u hu follows
  obtain ⟨g, -, h₁⟩ := A.flags u hu _ (A.few.rev_mem hx) (rev_follows.2 follows)
  have self : ¬ x.rev.Nested (slide u 2 x.rev) := fun h =>
    nested_irrefl _ (nested_trans h (by simpa using slide_nested (rev_follows.2 follows) two_pos))
  exact ⟨p, hp, 1, hW, _, A.step h₀ h₁ ⟨self, self⟩, _, A.step h₁ (eq ▸ h₀.mul hψ) close, 1, hS, 1, hS,
    by simp [mul_assoc]⟩

/-- From a nearest wall whose side contains the image of `x`, two steps lead to the image of the flag `(x, y)`. -/
theorem exists_two_steps (R : Surrounds Λ ψ) (hψ : ψ ∈ G) {u v : T.Circle} (hx : Nearest Λ ψ x) (hy : Nearest Λ ψ y)
    (hu : Nearest Λ ψ u) (hv : Nearest Λ ψ v) (h : y.Follows x) (h' : v.Follows u) (first : Places G Φ g x y)
    (last : Places G Φ g' u v) (passes : Ccw v (ψ x) v.rev) : ∃ c ∈ S, ∃ d ∈ S, ψ * g = g' * c * d := by
  have follows := R.follows_of_mem_side hv (R.nearest_apply hx) passes
  obtain ⟨p, -, hp⟩ := A.flags v hv.mem _ (R.nearest_apply hx).mem follows
  exact ⟨_, A.step last hp (R.close hu (R.nearest_apply hx) h' follows), _,
    A.step hp (first.mul hψ) (R.close hv (R.nearest_apply hy) follows ((follows_map R.mem_mod).2 h)),
    by simp [mul_assoc]⟩

/-- If every wall passes the centre on one side, we walk around it. -/
theorem isFound_of_surrounds (hW : 1 ∈ W) (hS : 1 ∈ S) (traces : Traces G Λ Φ W ((q + 1) * Φ.length)) (pos : 0 < q)
    (pow : ∀ g ∈ G, g ^ q ∈ T.pi) (R : Surrounds Λ ψ) (hψ : ψ ∈ G) : IsFound W S ψ ∨ RevealsBoundary Λ W q := by
  -- If three nearest walls cover the circle, at most two steps lead to the one that contains the image of the first.
  by_cases triangle : ∃ x y z, Nearest Λ ψ x ∧ Nearest Λ ψ y ∧ Nearest Λ ψ z ∧ y.Follows x ∧ z.Follows y ∧ x.Follows z
  · obtain ⟨x, y, z, hx, hy, hz, h₀, h₁, h₂⟩ := triangle
    obtain ⟨p, hp, at₀⟩ := A.flags x hx.mem y hy.mem h₀
    obtain ⟨g, -, at₁⟩ := A.flags y hy.mem z hz.mem h₁
    obtain ⟨g', -, at₂⟩ := A.flags z hz.mem x hx.mem h₂
    have s₁ := A.step at₀ at₁ (R.close hx hz h₀ h₁)
    have s₂ := A.step at₁ at₂ (R.close hy hx h₁ h₂)
    refine .inl ⟨p, hp, 1, hW, ?_⟩
    obtain h | h | h : Ccw y (ψ x) y.rev ∨ Ccw z (ψ x) z.rev ∨ Ccw x (ψ x) x.rev := by by_picture [h₀, h₁, h₂]
    · obtain ⟨c, hc, d, hd, eq⟩ := A.exists_two_steps R hψ hx hy hx hy h₀ h₀ at₀ at₀ h
      exact ⟨1, hS, 1, hS, c, hc, d, hd, by simp [mul_assoc, eq]⟩
    · obtain ⟨c, hc, d, hd, eq⟩ := A.exists_two_steps R hψ hx hy hy hz h₀ h₁ at₀ at₁ h
      exact ⟨_, s₁, 1, hS, c, hc, d, hd, by simp [mul_assoc, eq]⟩
    · obtain ⟨c, hc, d, hd, eq⟩ := A.exists_two_steps R hψ hx hy hz hx h₀ h₂ at₀ at₂ h
      exact ⟨_, s₁, _, s₂, c, hc, d, hd, by simp [mul_assoc, eq]⟩
  -- Otherwise the nearest walls carry a walk, which we translate so that it begins with a standard flag.
  obtain ⟨X, walk, near⟩ := R.exists_isWalk A.toIsGrid fun x y z hx hy hz h₀ h₁ h₂ =>
    triangle ⟨x, y, z, hx, hy, hz, h₀, h₁, h₂⟩
  obtain ⟨p, hp, at₀⟩ := A.flags _ (walk.mem 0) _ (walk.mem 1) (walk.chain 0)
  have mod := pi_le_mod (inv_mem hp)
  have keeps := A.apply_mem _ (inv_mem at₀.1)
  have moved : IsWalk Λ fun k => p⁻¹ (X k) := ⟨fun k => (keeps _).2 (walk.mem k),
    fun k => (follows_map mod).2 (walk.chain k), fun k => (walk.next k).map mod keeps⟩
  have start : (p⁻¹ (X 0), p⁻¹ (X 1)) ∈ Φ := by
    obtain ⟨-, F, hF, h₁, h₂⟩ := at₀
    simpa [← h₁, ← h₂] using hF
  refine (traces.covers_or_reveals A.toIsGrid pos pow moved start fun k => ?_).imp_left fun covers => ?_
  · refine ((R.finite_nearest_follows (X k)).image ⇑p⁻¹).subset ?_
    rintro _ ⟨⟨j, rfl⟩, (h : Ccw _ _ _)⟩
    rw [Circle.rev_apply mod, ccw_map mod] at h
    exact ⟨X j, ⟨near j, R.follows_of_mem_side (near k) (near j) h⟩, rfl⟩
  -- It covers the circle, so it passes the image of its first wall.
  obtain ⟨k, le, (h : Ccw _ _ _)⟩ := covers (p⁻¹ (ψ (X 0)))
  rw [Circle.rev_apply mod, ccw_map mod] at h
  obtain ⟨w, hw, places⟩ := traces _ moved start k le
  obtain ⟨c, hc, d, hd, eq⟩ := A.exists_two_steps (g' := p * w) R hψ (near 0) (near 1) (near k) (near (k + 1))
    (walk.chain 0) (walk.chain k) at₀ (by simpa using places.mul at₀.1) h
  exact ⟨p, hp, w, hw, 1, hS, 1, hS, c, hc, d, hd, by simp [mul_assoc, eq]⟩

/-- **Every rotation is found,** unless a walk reveals a boundary line. -/
theorem isFound (hW : 1 ∈ W) (hS : 1 ∈ S) (traces : Traces G Λ Φ W ((q + 1) * Φ.length)) (pos : 0 < q)
    (pow : ∀ g ∈ G, g ^ q ∈ T.pi) (fills : ¬ RevealsBoundary Λ W q) (hψ : ψ ∈ G) (rotation : IsRotation ψ n) :
    IsFound W S ψ := by
  have mod := A.le_mod hψ
  have order := preservesOrder_of_mem_mod mod
  have hn : 0 < n := two_pos.trans_le rotation.two_le
  by_contra lost
  refine (A.isFound_of_surrounds hW hS traces pos pow ⟨A.few, mod, A.apply_mem ψ hψ, fun x hx => ?_⟩ hψ).elim lost fills
  -- A wall without a small side crosses its image or is reversed, and then one or two steps would find `ψ`.
  rcases small_or mod x with h | h | h | h | h | h
  · exact h
  · have follows : (ψ x).Follows x := by
      have next : ¬ Ccw x (ψ⁻¹ x) (ψ x) := by
        have : ψ ^ (n - 1) * ψ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hn, rotation.pow_eq_one]
        rw [inv_eq_of_mul_eq_one_left this]
        exact rotation.next x _
      have back : Ccw (ψ x) x (ψ x).rev ↔ Ccw x (ψ⁻¹ x) x.rev := by
        simpa [Circle.rev_apply mod] using ccw_map (x := x) (y := ψ⁻¹ x) (z := x.rev) mod
      by_picture [h, next, back]
    obtain ⟨p, hp, at₀⟩ := A.flags x hx _ ((A.apply_mem ψ hψ x).2 hx) follows
    exact (lost ⟨p, hp, 1, hW, _, A.step at₀ (at₀.mul hψ) (close_of_apply_follows mod hn rotation.pow_eq_one follows),
      1, hS, 1, hS, 1, hS, by simp [mul_assoc]⟩).elim
  · exact (lost (A.isFound_of_reverses hW hS hψ hx h)).elim
  · exact (rotation.ne_one (order.eq_one_of_apply_eq hn rotation.pow_eq_one h)).elim
  all_goals exact (not_nested_apply mod hn rotation.pow_eq_one _ h).elim

end IsSurvey

end Lines

end MappingClasses
