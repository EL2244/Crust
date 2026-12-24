import FourSphere.TwistSpin.Lattice
import FourSphere.TwistSpin.LocalEmbedding
import FourSphere.Semilinear.Tactic

/-!
# A tube along a lattice path

A turtle arrives at the origin along the first axis, and then follows a list of instructions: turn, and take one step.
It carries a small disc at right angles to its path. At each corner, one fixed PL homeomorphism bends the tube.
-/
noncomputable section

namespace FourSphere.TwistSpin

open Set Filter Topology

inductive Turn | straight | left | right | up | down

/-- A homeomorphism of the plane that is the identity near the negative half of the first axis, and a quarter turn near
the positive half. -/
private def corner (s a : ℝ) : ℝ × ℝ :=
  let x := min (max s (2 * s)) (max s (2 * s) / 2 - 2 * a) + a
  (min x 0 - a, max x 0 + a)

private def uncorner (p q : ℝ) : ℝ × ℝ :=
  let a := q - max (p + q) 0
  let x := max (p + q - a) (2 * (p + q + a))
  (min x (x / 2), a)

private theorem uncorner_corner (s a : ℝ) : uncorner (corner s a).1 (corner s a).2 = (s, a) := by
  simp only [corner, uncorner, Prod.mk.injEq]; constructor <;> grind (splits := 30)

private theorem corner_uncorner (p q : ℝ) : corner (uncorner p q).1 (uncorner p q).2 = (p, q) := by
  simp only [corner, uncorner, Prod.mk.injEq]; constructor <;> grind (splits := 30)

private theorem corner_before {s a : ℝ} (h : s + 4 * |a| ≤ 0) : corner s a = (s, a) := by
  simp only [corner, Prod.mk.injEq, abs_eq_max_neg] at *; constructor <;> grind

private theorem corner_after {s a : ℝ} (h : 4 * |a| ≤ s) : corner s a = (-a, s) := by
  simp only [corner, Prod.mk.injEq, abs_eq_max_neg] at *; constructor <;> grind

/-- A homeomorphism of the whole space. -/
theorem isLocalEmbAt_of_inverse {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {f : E → F} (g : F → E)
    (hf : Continuous f) (hg : Continuous g) (left : ∀ x, g (f x) = x) (right : ∀ y, f (g y) = y) {x : E} :
    IsLocalEmbAt f univ univ x :=
  (IsOpenEmb.of_inverse hf.continuousOn hg.continuousOn (fun _ => id) (fun _ => id) (fun x _ => left x)
    (fun y _ => right y) (.refl univ)).isLocalEmbAt (mem_univ x)

namespace Turn

/-- The rotation that a turn makes. -/
def rotate {α : Type} [Neg α] : Turn → Triple α → Triple α
  | straight, v => v
  | left, v => (-v.2.1, v.1, v.2.2)
  | right, v => (v.2.1, -v.1, v.2.2)
  | up, v => (-v.2.2, v.2.1, v.1)
  | down, v => (v.2.2, v.2.1, -v.1)

/-- The homeomorphism that bends the first axis at the origin. -/
private def bend : Turn → Triple ℝ → Triple ℝ
  | straight, v => v
  | left, v => ((corner v.1 v.2.1).1, (corner v.1 v.2.1).2, v.2.2)
  | right, v => ((corner v.1 (-v.2.1)).1, -(corner v.1 (-v.2.1)).2, v.2.2)
  | up, v => ((corner v.1 v.2.2).1, v.2.1, (corner v.1 v.2.2).2)
  | down, v => ((corner v.1 (-v.2.2)).1, v.2.1, -(corner v.1 (-v.2.2)).2)

private def unbend : Turn → Triple ℝ → Triple ℝ
  | straight, v => v
  | left, v => ((uncorner v.1 v.2.1).1, (uncorner v.1 v.2.1).2, v.2.2)
  | right, v => ((uncorner v.1 (-v.2.1)).1, -(uncorner v.1 (-v.2.1)).2, v.2.2)
  | up, v => ((uncorner v.1 v.2.2).1, v.2.1, (uncorner v.1 v.2.2).2)
  | down, v => ((uncorner v.1 (-v.2.2)).1, v.2.1, -(uncorner v.1 (-v.2.2)).2)

variable (t : Turn) {v : Triple ℝ} {s : ℝ}

private theorem isLocalEmbAt_bend : IsLocalEmbAt (fun v => t.bend v) univ univ v := by
  refine isLocalEmbAt_of_inverse (fun v => t.unbend v) ?_ ?_ (fun v => ?_) fun v => ?_
  · cases t <;> simp only [bend, corner] <;> fun_prop
  · cases t <;> simp only [unbend, uncorner] <;> fun_prop
  · cases t <;> simp [bend, unbend, uncorner_corner]
  · cases t <;> simp [bend, unbend, corner_uncorner]

private theorem isLocalEmbAt_rotate : IsLocalEmbAt (fun v => t.rotate v) univ univ v := by
  have continuous : Continuous fun v : Triple ℝ => t.rotate v := by cases t <;> simp only [rotate] <;> fun_prop
  have four (v : Triple ℝ) : t.rotate (t.rotate (t.rotate (t.rotate v))) = v := by cases t <;> simp [rotate]
  exact isLocalEmbAt_of_inverse _ continuous (continuous.comp (continuous.comp continuous)) four four

private theorem bend_before (h : v.1 + 4 * ‖v.2‖ ≤ 0) : t.bend v = v := by
  have h₁ : v.1 + 4 * |v.2.1| ≤ 0 := by linarith [show |v.2.1| ≤ ‖v.2‖ from le_max_left _ _]
  have h₂ : v.1 + 4 * |v.2.2| ≤ 0 := by linarith [show |v.2.2| ≤ ‖v.2‖ from le_max_right _ _]
  cases t <;> simp [bend, corner_before, h₁, h₂]

private theorem bend_after (h : 4 * ‖v.2‖ ≤ v.1) : t.bend v = t.rotate v := by
  have h₁ : 4 * |v.2.1| ≤ v.1 := by linarith [show |v.2.1| ≤ ‖v.2‖ from le_max_left _ _]
  have h₂ : 4 * |v.2.2| ≤ v.1 := by linarith [show |v.2.2| ≤ ‖v.2‖ from le_max_right _ _]
  cases t <;> simp [bend, rotate, corner_after, h₁, h₂]

end Turn

/-- Where the turtle is after `k` steps. -/
def vertex : List Turn → ℤ → Triple ℤ
  | [], k => (k, 0)
  | t :: ts, k => if k ≤ 0 then (k, 0) else t.rotate (vertex ts (k - 1) + (1, 0))

/-- Where the point `v.2` of the turtle's disc is at time `v.1`. -/
def turtle : List Turn → Triple ℝ → Triple ℝ
  | [], v => v
  | t :: ts, v => if v.1 ≤ 1 / 2 then t.bend v else t.rotate (turtle ts (v - (1, 0)) + (1, 0))

/-- The rigid motion that gives the tube after the last turn. -/
def exit : List Turn → Triple ℝ → Triple ℝ
  | [], v => v
  | t :: ts, v => t.rotate (exit ts (v - (1, 0)) + (1, 0))

variable (ts : List Turn) {v : Triple ℝ} {s : ℝ}

theorem turtle_before (h : v.1 + 4 * ‖v.2‖ ≤ 0) : turtle ts v = v := by
  cases ts with
  | nil => rfl
  | cons t ts => rw [turtle, ite_eq_left (by linarith [norm_nonneg v.2]), t.bend_before h]

theorem turtle_after (h : ts.length ≤ v.1) : turtle ts v = exit ts v := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons, Nat.cast_succ] at h
    rw [turtle, ite_eq_right (by linarith [ts.length.cast_nonneg (α := ℝ)]), ih (le_sub_iff_add_le.2 h), exit]

private theorem turtle_cons (t : Turn) (h : 4 * ‖v.2‖ ≤ min v.1 (1 / 2)) :
    turtle (t :: ts) v = t.rotate (turtle ts (v - (1, 0)) + (1, 0)) := by
  rw [le_min_iff] at h
  refine ite_eq_right_iff.2 fun _ => ?_
  rw [t.bend_after h.1, turtle_before ts (by simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]; linarith),
    sub_add_cancel]

theorem isSemilinearMap_turtle : IsSemilinearMap (turtle ts) := by
  induction ts with
  | nil => show IsSemilinearMap fun v => v; semilinear
  | cons t ts ih =>
    show IsSemilinearMap fun v => turtle (t :: ts) v
    cases t <;> simp only [turtle, Turn.bend, Turn.rotate, corner] <;> semilinear

/-- The turtle's disc sweeps out an immersed tube. -/
theorem isLocalEmbAt_turtle (s : ℝ) : IsLocalEmbAt (turtle ts) univ univ (s, 0) := by
  induction ts generalizing s with
  | nil => exact (IsOpenEmb.inclusion (.refl univ)).isLocalEmbAt trivial
  | cons t ts ih =>
    have shift (c : Triple ℝ) {v} : IsLocalEmbAt (· + c) univ univ v :=
      isLocalEmbAt_of_inverse (· - c) (by fun_prop) (by fun_prop) (by simp) (by simp)
    rcases lt_or_ge s (1 / 2) with early | late
    · refine t.isLocalEmbAt_bend.congr ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).eventually_mem (x := ((s, 0) : Triple ℝ)) early]
        with v hv _
      exact (ite_eq_left hv.le).symm
    · have rest : IsLocalEmbAt (turtle ts) univ univ ((s, 0) + -(1, 0)) := by simpa using ih (s + -1)
      refine (t.isLocalEmbAt_rotate.comp ((shift (1, 0)).comp (rest.comp (f := (· + -(1, 0))) (shift _)))).congr ?_
      have near : IsOpen {v : Triple ℝ | 4 * ‖v.2‖ < min v.1 (1 / 2)} := isOpen_lt (by fun_prop) (by fun_prop)
      filter_upwards [near.eventually_mem (x := (s, 0)) (by simp; linarith)] with v hv _
      exact (turtle_cons ts t hv.le).symm

/-- The turtle itself walks along the lattice. -/
theorem isLatticePath_turtle : IsLatticePath (vertex ts) fun s => turtle ts (s, 0) := by
  have before (ts) {k} (h : k ≤ 0) : vertex ts k = (k, 0) := by cases ts <;> simp [vertex, h]
  induction ts with
  | nil =>
    exact fun k => ⟨(1, 0, 0), by decide, by simp [vertex, Prod.ext_iff], by simp [turtle, vertex, toReal, Prod.ext_iff]⟩
  | cons t ts ih =>
    intro k
    rcases lt_or_ge k 0 with early | late
    · refine ⟨(1, 0, 0), by decide, by simp [before _ early.le, before _ (show k + 1 ≤ 0 from early), Prod.ext_iff],
        fun u hu => ?_⟩
      have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast early
      dsimp only
      rw [turtle_before _ (by simp; linarith [hu.2]), before _ early.le]
      simp [toReal, Prod.ext_iff]
    · have after {k} (h : 0 ≤ k) : vertex (t :: ts) k = t.rotate (vertex ts (k - 1) + (1, 0)) :=
        ite_eq_right_iff.2 fun le => by rw [le.antisymm h, before ts (by decide)]; cases t <;> rfl
      obtain ⟨d, step, next, line⟩ := ih (k - 1)
      refine ⟨t.rotate d, (by cases t <;> decide : ∀ d ∈ steps, t.rotate d ∈ steps) d step, ?_, fun u hu => ?_⟩
      · rw [after late, after (by omega), show k + 1 - 1 = k - 1 + 1 by omega, next]
        cases t <;> simp [Turn.rotate, Prod.ext_iff] <;> omega
      · have : (0 : ℝ) ≤ k := by exact_mod_cast late
        dsimp only at line ⊢
        rw [turtle_cons _ _ (by simp; linarith [hu.1]), after late,
          show ((k + u, 0) - (1, 0) : Triple ℝ) = (((k - 1 : ℤ) : ℝ) + u, 0) by simp; ring, line u hu]
        cases t <;> simp [Turn.rotate, toReal, Prod.ext_iff] <;> grind

end FourSphere.TwistSpin
