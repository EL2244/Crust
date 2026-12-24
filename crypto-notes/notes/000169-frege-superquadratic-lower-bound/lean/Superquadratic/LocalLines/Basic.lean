import Superquadratic.Tautologies.Size
import Superquadratic.Hiding.Regular
import Superquadratic.LocalLines.Seams
/-!
# Local lines behave as if the planted labeling were real (Lemma 11.3)

A pair is not an assignment that any real labeling determines. Yet on a local expression that it covers, it satisfies the
equations of the brackets, and it satisfies the constraints.
-/
namespace Superquadratic.World
open ProofSystems.Frege
variable [Parameters] {W : World} {I : Finset Index} {E : Expression Variable} {ζ ζ' : State}

/-- Whether an atom flips at a site depends on the word P of the state only through one digit. -/
theorem flips_digitNear {α : Atom Variable} (level : α.level ≤ s) (z : Zone) (j : Index) (P : Word) (x : Site) :
    W.scene.Flips α (W.version ⟨z, j, digitNear x P⟩) x ↔ W.scene.Flips α (W.version ⟨z, j, P⟩) x :=
  Scene.flips_congr level fun _ near => tile_version_digitNear z j P near

/-- **Lemma 11.3(a).** The zones of an expression that is not split are equal or adjacent. -/
theorem adjacent_of_not_split (level : E.level ≤ s) (h : ¬W.Split I E) {z z' : Zone} (hz : z ∈ W.zones I E)
    (hz' : z' ∈ W.zones I E) : Adjacent z z' := by
  have room := seven_mul_ρ_le_R level
  have noticed {z : Zone} : z ∈ W.zones I E → ∃ x : Site, x.zone = z ∧ W.NoticesHigh I E x :=
    fun ⟨α, hα, j, hj, P, x, (hx : x.zone = z), high, flips⟩ => ⟨x, hx, by omega, j, hj, P, α, hα, hx ▸ flips⟩
  obtain ⟨x, rfl, hx⟩ := noticed hz
  obtain ⟨y, rfl, hy⟩ := noticed hz'
  have near : x.dist y ≤ 3 * ρ E.level := not_lt.1 fun far => h ⟨x, y, far, hx, hy⟩
  exact Site.adjacent_zone (by have := ten_mul_R_le_w; omega)

/-- **Lemma 11.3(b).** A pair at a covering zone satisfies the equation of a bracket that is not split. -/
theorem pairValue_bracket (level : E.level < s) (h : ¬W.Split I E) (pair : W.IsPair I ζ ζ')
    (covers : W.Covers I ζ.zone E) : W.pairValue ζ ζ' (.bracket E) = E.eval (W.pairValue ζ ζ') := by
  obtain ⟨e⟩ := pair.nonempty_extension
  have room := seven_mul_ρ_le_R level.le
  have child_level {α} (hα : α ∈ E.atoms) : α.level ≤ s := (Expression.level_le_of_mem_atoms hα).trans level.le
  have mem_low {α x} {y : Site} (hα : α ∈ E.atoms) (low : y.height.val ≤ 6 * ρ E.level)
      (flips : W.scene.Flips α (e.shown x) y) : α ∈ W.scene.low E.level :=
    ⟨y, low, (flips_version_of_low (child_level hα) (by omega)).1 flips⟩
  have noticesHigh {x : Site} (high : 3 * ρ E.level < x.height.val) (notices : W.scene.Notices E (e.shown x) x) :
      W.NoticesHigh I E x :=
    ⟨high, _, e.index_mem x.zone, (e.state x.zone).sum, by
      rwa [← State.ext (x := e.state x.zone) (y := ⟨x.zone, _, _⟩) (e.zone_eq _) rfl rfl]⟩
  rw [e.pairValue_eq (α := .bracket E) covers level fun _ _ flips => (Scene.flips_bracket.1 flips).1,
    Scene.equation_preserved]
  · -- The atoms in Low flip in every version, so adding them changes nothing.
    refine Expression.eval_congr fun α hα => ?_
    rw [e.pairValue_eq covers (child_level hα) fun _ _ flips => ⟨α, hα, flips⟩]
    exact negateOn_congr (or_iff_right_of_imp fun ⟨y, low, flips⟩ =>
      ⟨y, (flips_version_of_low (child_level hα) (by omega)).2 flips⟩) rfl
  intro x notices
  obtain low | high := le_or_gt x.height.val (3 * ρ E.level)
  · -- A window at the bottom adds nothing to Low.
    exact .inl fun α hα ⟨y, near, flips⟩ => mem_low hα (by have := x.height_le y; omega) flips
  · -- A higher window holds all the other flips, because E is not split.
    refine .inr fun α hα not_low => ⟨fun ⟨y, near, flips⟩ => ?_, fun ⟨y, flips⟩ => ?_⟩
    · exact ⟨y, (e.seamless covers hα (child_level hα) (by omega)).1 flips⟩
    have high' : 6 * ρ E.level < y.height.val := not_le.1 fun low => not_low (mem_low hα low flips)
    have near : x.dist y ≤ 3 * ρ E.level :=
      not_lt.1 fun far => h ⟨x, y, far, noticesHigh high notices, noticesHigh (by omega) ⟨α, hα, flips⟩⟩
    exact ⟨y, near, (e.seamless covers hα (child_level hα) (by omega)).2 flips⟩

/-- The atoms of E are variables of the tables or of sites next to x. In the regular case, E holds whenever they take
their values from the background and a version for the zone of x. -/
structure ConstraintAt (W : World) (E : Expression Variable) (x : Site) : Prop where
  near : ∀ α ∈ E.atoms, ∃ v, α = .var v ∧ ∀ y, v.BelongsTo y → x.dist y ≤ 1
  holds : W.Regular → ∀ (ζ : State) (a : Atom Variable → Bool), x.zone = ζ.zone →
    (∀ v, .var v ∈ E.atoms → a (.var v) = assignment W.tables (insert (W.version ζ) W.background) v) → E.eval a = true

theorem exists_constraintAt (W : World) (h : E.Initial constraints) : ∃ x, W.ConstraintAt E x := by
  obtain ⟨C, hC, vars, implied⟩ := h
  have holds {v : Variable → Bool} (hv : C.eval v = true) (a : Atom Variable → Bool)
      (agree : ∀ v', .var v' ∈ E.atoms → a (.var v') = v v') : E.eval a = true := by
    refine Eq.trans (Expression.eval_congr fun α hα => ?_) (implied (fun | .var v' => v v' | .bracket _ => false) hv)
    obtain ⟨v', -, rfl⟩ := vars α hα
    exact agree v' hα
  obtain ⟨x, a, rfl⟩ | ⟨j, rfl⟩ := mem_constraints.1 hC
  · refine ⟨x, fun α hα => (vars α hα).imp fun v hv => ⟨hv.2, fun y hy => ?_⟩,
      fun regular _ _ hx => holds (regular.satisfies_site hx a) _⟩
    obtain rfl | rfl | rfl := site_of_mem_vars hv.1 hy
    exacts [by simp, x.dist_up_le, x.dist_right_le]
  · exact ⟨default,
      fun α hα => (vars α hα).imp fun v hv => ⟨hv.2, fun y hy => (not_belongsTo_of_mem_vars hv.1 y hy).elim⟩,
      fun regular _ _ _ => holds (regular.satisfies_tables _ j) _⟩

/-- **Lemma 11.3(c).** Initial expressions are local, -/
theorem local_of_initial (h : E.Initial constraints) : W.Local I E := by
  obtain ⟨x₀, constraint⟩ := W.exists_constraintAt h
  have near {x : Site} : W.NoticesHigh I E x → x₀.dist x ≤ 1 := fun ⟨_, _, _, _, α, hα, flips⟩ => by
    obtain ⟨v, rfl, hv⟩ := constraint.near α hα
    exact hv x (Scene.flips_var.1 flips).1
  refine (Finset.forall_mem_insert _ _ _).2 ⟨fun ⟨x, y, far, hx, hy⟩ => ?_, fun F hF => ?_⟩
  · have := x.dist_triangle x₀ y
    rw [x.dist_comm x₀] at this
    linarith [near hx, near hy, ten_le_ρ E.level]
  · obtain ⟨α, hα, hF⟩ := Expression.mem_enclosed_iff.1 hF
    obtain ⟨v, rfl, -⟩ := constraint.near α hα
    simp at hF

/-- and in the regular case they are not false. -/
theorem Regular.not_isFalse (regular : W.Regular) (h : E.Initial constraints) : ¬W.IsFalse I E := by
  rintro ⟨-, ζ, ζ', pair, covers, falsified⟩
  obtain ⟨x, constraint⟩ := W.exists_constraintAt h
  obtain ⟨e⟩ := pair.nonempty_extension
  -- The pair gives the variables of E the values that they have in the version of the site x.
  refine Bool.false_ne_true (falsified.symm.trans (constraint.holds regular _ _ (e.zone_eq x.zone).symm fun v hv => ?_))
  have near (y) (hy : v.BelongsTo y) : x.dist y ≤ R := by
    obtain ⟨_, ⟨rfl⟩, near⟩ := constraint.near _ hv
    exact (near y hy).trans (le_trans (by decide) ten_le_R)
  rw [e.pairValue_eq covers (α := .var v) (Nat.zero_le _) fun _ _ flips => ⟨_, hv, flips⟩]
  refine Eq.trans ?_ (W.scene.negateOn_flipping_var (e.shown x) v)
  refine negateOn_congr (exists_congr fun y => ?_) rfl
  by_cases hy : v.BelongsTo y
  · exact (e.seamless covers hv (Nat.zero_le _) (near y hy)).symm
  · simp only [Scene.flips_var, hy, false_and]

end Superquadratic.World
