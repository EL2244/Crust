import MappingClasses.Closed.Periodic.Search
import MappingClasses.Leaf.Landmarks

/-!
# A reducing curve, or all rotations

This takes the place of Step 3 of Proposition 8.15. Given a curve that crosses each of its images at most three times,
we list the walks of `Search`. Suppose that one of them runs along the boundary of the subsurface that the images fill.
Then its period is a power of the push along a simple arc, whose curve crosses none of its images. The paper recovers
such an arc from the canonical reduction system of the push. We look for it among the *landmarks* of the push, a short
list of arcs that the algorithm for punctured surfaces computes on its way (`Leaf/Landmarks`).

If no reducing curve turns up, then the walks, each followed by four steps, contain a rotation about every centre.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation
open scoped Classical

namespace Lines

section
variable {T : Triangulation} [T.IsClosed] {f : Perm Cusp} {P : List T.mod} {q : ℕ} {b x ℓ : T.Circle}

/-- A non-zero power of the push along `b` has `b` or its reverse among its landmarks. -/
theorem exists_landmark_eq {φ : Lift} (lift : IsLift T T φ.1) {k : ℤ} (ne : k ≠ 0) (eq : T.act φ.1 = b.push ^ k) :
    ∃ a ∈ landmarks T φ, pointOf T a = b ∨ pointOf T a = b.rev := by
  obtain ⟨a, mem, arc, h⟩ := exists_landmark_not_separates lift
  refine ⟨a, mem, pointOf_eq arc ▸ ?_⟩
  rcases h with ⟨n, pos, same⟩ | avoids
  · by_contra! other
    have := SameArc.point_eq (b := φ.1 ^ n • a) same
    rw [← act_point (lift.pow n) arc, act_pow lift, eq, ← zpow_natCast, ← zpow_mul] at this
    exact mul_ne_zero ne (by omega) (eq_zero_of_slide_eq other.1 other.2 this.symm)
  -- Any other arc leaves the annulus between the two curves beside `b`, which the push preserves.
  have turn {β : Perm Cusp} (runs : T.RunsBeside β a.1) : T.point (a.1, β⁻¹ a.1) = (T.point (a.1, β a.1)).rev :=
    runs.isArc.point_swap ▸ SameArc.point_eq ⟨β, runs.mem, rfl, by simp⟩
  obtain ⟨r, hr, point, -⟩ := b.exists_lift arc.ne.symm
  obtain ⟨δ, hδ, fixed, β, which, h⟩ := hr.runsBeside.exists_of_isArc (z := a.2) arc
  have ⟨runs, along⟩ : T.RunsBeside β a.1 ∧ (T.point (a.1, β a.1) = b ∨ T.point (a.1, β a.1) = b.rev) := by
    have ends : T.beside (a.1, r) a.1 = r := hr.beside_apply
    rcases which with rfl | rfl
    · exact ⟨hr.runsBeside, .inl (by rw [ends, point])⟩
    · exact ⟨hr.runsBeside.other, .inr (by rw [Perm.mul_apply, loop_apply_self, turn hr.runsBeside, ends, point])⟩
  have same : T.SameArc (a.1, β a.1) (φ.1 • (a.1, β a.1)) := by
    rw [← point_eq_point_iff runs.isArc (runs.isArc.map lift), ← act_point lift runs.isArc, eq]
    rcases along with h | h <;> rw [h]
    exacts [slide_self.symm, slide_rev_self.symm]
  have curve := same.sameCurve_beside runs.isArc
  rw [runs.isArc.beside_smul lift, runs.beside_eq] at curve
  have moved : T.SameCurve β (δ⁻¹ * β * δ⁻¹⁻¹) := ⟨_, inv_mem hδ, rfl⟩
  have left := avoids _ ⟨moved.isCurve (runs.beside_eq ▸ runs.isArc.isCurve_beside), 1, one_pos,
    by simpa only [pow_one] using moved.symm.trans (curve.trans (moved.conj lift))⟩
  simp only [Separates, not_not, mem_leftOf_conj (preservesOrder_of_mem (inv_mem hδ))] at left
  rw [inv_inv, fixed] at left
  rw [SameArc.point_eq (a := a) (b := (a.1, β⁻¹ a.1))
    ⟨δ, hδ, fixed, h.resolve_right (not_not.2 (left.1 runs.mem_leftOf))⟩, turn runs]
  rcases along with h | h <;> simp [h]

/-- The curve under a boundary line crosses none of its images. -/
theorem Sweeps.reduces {θ : Perm T.Circle} (S : Sweeps (T.lines f ℓ) θ b.side) (period : HasPeriod T f q)
    (eq : x = b ∨ x = b.rev) : T.Reduces f x := fun g hg t => by
  have mod := period.le_mod hg
  have t : b.Transverse (g b) := by
    rcases eq with rfl | rfl
    · exact t
    · rw [← Circle.rev_apply mod] at t
      by_picture [back b, back (g b), t]
  have side : ⇑g⁻¹ ⁻¹' b.side = (g b).side := Set.ext fun z => by
    simpa [Circle.side, Circle.rev_apply mod] using (ccw_map (x := b) (y := g⁻¹ z) (z := b.rev) mod).symm
  refine S.not_overlap _ (side ▸ S.toIsUncrossed.preimage (inv_mem mod) fun _ => (apply_mem_lines (inv_mem hg)).2) ?_
  generalize g b = y at t
  have half {b y : T.Circle} (h : y.Follows b) : Overlap b.side y.side := by
    have inner : y.Nested (slide b (-1) y) := by simpa using slide_nested h (by omega : (-1 : ℤ) < 0)
    simp only [Overlap, Circle.side, Set.mem_ofPred_eq]
    exact ⟨⟨slide b (-1) y, (slide_follows _ h).1, inner.1.trans inner.2⟩, ⟨y, by by_picture [h]⟩,
      ⟨b.rev, by by_picture [h]⟩, b, by by_picture [h]⟩
  rcases transverse_iff.1 t with h | h
  · exact half h
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := half (rev_follows.1 h)
    exact ⟨h₁.imp fun _ => .symm, h₃.imp fun _ => .symm, h₂.imp fun _ => .symm, h₄.imp fun _ => .symm⟩

/-- All walks that are long enough to go around a centre. -/
def longWalks (P : List T.mod) (q : ℕ) (ℓ : T.Circle) : List T.mod :=
  walks (steps P (flags P ℓ)) (flags P ℓ) ((q + 1) * (flags P ℓ).length)

/-- The curves that cross none of their images, among `ℓ` and the landmarks of the possible periods of the walks. -/
def reducers (P : List T.mod) (q : ℕ) (ℓ : T.Circle) : List T.Circle :=
  (ℓ :: (longWalks P q ℓ).flatMap fun g => (longWalks P q ℓ).flatMap fun g' =>
    (landmarks T (liftOf ((g' * g⁻¹) ^ q))).map (pointOf T)).filter fun x => ∀ g ∈ P, ¬ (crossing x (g.1 x)).Follows x

/-- The rotations among the walks followed by four steps. -/
def rotationList (P : List T.mod) (q : ℕ) (ℓ : T.Circle) : List T.mod :=
  let extend (L : List T.mod) := L.flatMap fun w => (steps P (flags P ℓ)).map (w * ·)
  (extend (extend (extend (extend (longWalks P q ℓ))))).filter fun ψ =>
    ψ ^ q = 1 ∧ ψ ≠ 1 ∧ ∀ k < q, ¬ Ccw ℓ ((ψ ^ k).1 ℓ) (ψ.1 ℓ)

/-- To see whether a curve crosses one of its images, it is enough to try one lift of each power. -/
theorem reduces_iff (R : Represents (T.extended f) P) : T.Reduces f x ↔ ∀ g ∈ P, ¬ (crossing x (g.1 x)).Follows x := by
  refine ⟨fun h g hg follows => ?_, fun h _ mem t => ?_⟩
  · obtain ⟨p, hp, eq⟩ := (crossing_spec x (g.1 x)).1
    refine h _ (mul_mem (pi_le_extended hp) (R.mem g hg)) (transverse_iff.2 ?_)
    rw [Perm.mul_apply, Circle.rev_apply (pi_le_mod hp)]
    exact eq.imp (fun h => by rwa [← h]) fun h => by rwa [← h]
  · obtain ⟨g, hg, p, hp, rfl⟩ := R.exists_eq _ mem
    exact h g hg ((crossing_spec ..).2 _ (Circle.apply_mem_walls hp (g.1 x).self_mem_walls) t)

theorem of_mem_reducers (R : Represents (T.extended f) P) (h : x ∈ reducers P q ℓ) : T.Reduces f x :=
  (reduces_iff R).2 (of_decide_eq_true (List.mem_filter.1 h).2)

/-- A rotation is recognized on one orbit. -/
theorem exists_isRotation_iff (period : HasPeriod T f q) {ψ : Perm T.Circle} (hψ : ψ ∈ T.extended f) (ℓ : T.Circle) :
    (∃ n, IsRotation ψ n) ↔ ψ ^ q = 1 ∧ ψ ≠ 1 ∧ ∀ k < q, ¬ Ccw ℓ ((ψ ^ k) ℓ) (ψ ℓ) := by
  refine ⟨fun ⟨n, r⟩ => ⟨?_, r.ne_one, fun k _ => r.next ℓ k⟩, fun ⟨one, ne, first⟩ => ⟨orderOf ψ, ?_⟩⟩
  · exact eq_one_of_pow_eq_one (period.pow_mem_pi hψ) (two_pos.trans_le r.two_le)
      (by rw [pow_right_comm, r.pow_eq_one, one_pow])
  have pos := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one one) period.pos
  have := mt orderOf_eq_one_iff.1 ne
  refine (preservesOrder_of_mem_mod (period.le_mod hψ)).isRotation (x := ℓ) (by omega) rfl fun k => ?_
  rw [pow_eq_pow_mod k one]
  exact first _ (Nat.mod_lt _ period.pos)

private theorem mem_rotationList (period : HasPeriod T f q) (R : Represents (T.extended f) P) {ψ : T.mod} :
    ψ ∈ rotationList P q ℓ ↔ (∃ w ∈ longWalks P q ℓ, ∃ a ∈ steps P (flags P ℓ), ∃ b ∈ steps P (flags P ℓ),
      ∃ c ∈ steps P (flags P ℓ), ∃ d ∈ steps P (flags P ℓ), w * a * b * c * d = ψ) ∧ ∃ n, IsRotation ψ.1 n := by
  simp only [rotationList, List.mem_filter, List.flatMap_assoc, List.flatMap_map, List.mem_flatMap, List.mem_map]
  refine and_congr_right fun ⟨w, hw, a, ha, b, hb, c, hc, d, hd, eq⟩ => ?_
  have step (s : T.mod) : s ∈ steps P (flags P ℓ) → s.1 ∈ T.extended f := of_mem_steps pi_le_extended R
  rw [exists_isRotation_iff period (eq ▸ mul_mem (mul_mem (mul_mem (mul_mem (of_mem_walks step hw) (step a ha))
    (step b hb)) (step c hc)) (step d hd)) ℓ]
  simp only [decide_eq_true_eq, ne_eq, Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one]

theorem of_mem_rotationList (period : HasPeriod T f q) (R : Represents (T.extended f) P) {ψ : T.mod}
    (h : ψ ∈ rotationList P q ℓ) : ∃ n, IsRotation ψ.1 n :=
  ((mem_rotationList period R).1 h).2

/-- If no reducing curve is found, then every rotation in `Ĝ` is conjugate, by a loop, to one in the list. -/
theorem exists_mem_rotationList (period : HasPeriod T f q) (R : Represents (T.extended f) P)
    (few : ∀ g ∈ T.extended f, ℓ.CrossesAtMost (g ℓ) 3) (none : reducers P q ℓ = []) {ψ : Perm T.Circle} {n : ℕ}
    (hψ : ψ ∈ T.extended f) (rotation : IsRotation ψ n) : ∃ φ ∈ rotationList P q ℓ, ∃ p ∈ T.pi, p⁻¹ * ψ * p = φ.1 := by
  have none := List.filter_eq_nil_iff.1 none
  simp only [decide_eq_true_eq, ← reduces_iff R, List.forall_mem_cons, List.forall_mem_flatMap,
    List.forall_mem_map] at none
  have A := isSurvey_flags period R few none.1
  have traces := traces_walks A (fun _ => of_mem_steps pi_le_extended R) (fun _ h => (of_mem_flags period R h).2)
    ((q + 1) * (flags P ℓ).length)
  -- A walk along a boundary line would have given a reducing curve.
  have fills : ¬ RevealsBoundary (T.lines f ℓ) (maps (longWalks P q ℓ)) q := by
    rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨g', hg', rfl⟩, mem, U, S⟩
    obtain ⟨b, k, ne, eq, rfl⟩ := S.exists_wall A.few mem
    obtain ⟨a, ha, h⟩ := exists_landmark_eq (b := b) (isLift_liftOf ((g' * g⁻¹) ^ q)) ne (by simpa using eq)
    exact none.2 g hg g' hg' a ha (S.reduces period h)
  obtain ⟨p, hp, _, ⟨w, hw, rfl⟩, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, eq⟩ :=
    A.isFound (W := maps (longWalks P q ℓ)) ⟨1, List.mem_cons_self, rfl⟩ ⟨1, List.mem_cons_self, rfl⟩ traces period.pos
      (fun _ => period.pow_mem_pi) fills hψ rotation
  refine ⟨w * a * b * c * d, (mem_rotationList period R).2 ⟨⟨w, hw, a, ha, b, hb, c, hc, d, hd, rfl⟩, n, ?_⟩, p, hp, eq⟩
  simpa [← eq] using rotation.conj (preservesOrder_of_mem_mod (pi_le_mod (inv_mem hp)))

end

variable {A : Type} {e : A → Tree} {T : A → Triangulation} [∀ a, (T a).IsClosed] {P : ∀ a, List (T a).mod} {q : A → ℕ}
  {ℓ : ∀ a, (T a).Circle} (hT : PTime e T) (hP : PTime e P) (hq : PTime e q) (hℓ : PTime e ℓ)
include hT hP hq hℓ

@[ptime] theorem ptime_longWalks : PTime e fun a => longWalks (P a) (q a) (ℓ a) := by unfold longWalks; polytime

@[ptime] theorem ptime_reducers : PTime e fun a => reducers (P a) (q a) (ℓ a) := by unfold reducers; polytime

@[ptime] theorem ptime_rotationList : PTime e fun a => rotationList (P a) (q a) (ℓ a) := by
  simp only [rotationList]; polytime

end Lines

end MappingClasses
