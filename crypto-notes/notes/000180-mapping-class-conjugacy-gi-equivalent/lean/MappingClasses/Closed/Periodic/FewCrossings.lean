import MappingClasses.Closed.Periodic.Shorten
import MappingClasses.Closed.Periodic.Intersections
import MappingClasses.Closed.Periodic.Orbit

/-!
# A curve that crosses each of its images at most three times

This is Lemma 8.14, with the paper's algorithm. Measure a curve by the crossings of all its images with a fixed filling
list, the probes of `Shorten`. If the curve crosses an image four times, then one of six bicorn curves is shorter by a
sixth (`Bicorns`, `Intersections`). After each round we exchange its arc for one of small weight (`Shorten`), so that
the codes do not grow.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation

namespace Lines

section
variable {T : Triangulation} [T.IsClosed] {f : Perm Cusp} {F : T.mod} {q : ℕ} {x y : T.Circle}

/-- The paper's `W`, for a class `F` of order `q`, with the probes as the filling list. -/
def measure (F : T.mod) (q : ℕ) (x : T.Circle) : ℕ := ∑ j ∈ Finset.range q, ((probes T).map ((F ^ j).1 x).inter).sum

/-- The bicorn curves between the first four crossings of `x` with each image. -/
def surgeries (F : T.mod) (q : ℕ) (x : T.Circle) : List T.Circle :=
  (List.range q).flatMap fun j =>
    let y := crossing x ((F ^ j).1 x)
    [y, nextCrossing x y, nextCrossing x (nextCrossing x y)].flatMap fun y => [(bicorns x y).1, (bicorns x y).2]

/-- One round: pass to a bicorn curve that is shorter by a sixth, if there is one. -/
def improve (F : T.mod) (q : ℕ) (x : T.Circle) : T.Circle :=
  (((surgeries F q x).find? fun u => 6 * measure F q u ≤ 5 * measure F q x).map shorten).getD x

theorem measure_eq_of_mem_walls (h : y ∈ x.walls) : measure F q y = measure F q x :=
  Finset.sum_congr rfl fun j _ => congrArg List.sum <|
    List.map_congr_left fun _ _ => inter_eq_of_mem_walls ((Circle.apply_mem_walls_apply (F ^ j).2).2 h)

/-- The measure is invariant under the class. -/
theorem measure_pow_apply (period : (F ^ q).1 ∈ T.pi) (j : ℕ) : measure F q ((F ^ j).1 x) = measure F q x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have := (Finset.sum_range_succ' (fun j => ((probes T).map ((F ^ j).1 x).inter).sum) q).symm.trans
      (Finset.sum_range_succ _ q)
    rw [show ((F ^ q).1 x).inter = x.inter from
      funext fun _ => inter_eq_of_mem_walls (Circle.apply_mem_walls period x.self_mem_walls)] at this
    rw [pow_succ, Subgroup.coe_mul, Perm.mul_apply, ih]
    simpa [measure, pow_succ] using this

theorem inter_le_measure (pos : 0 < q) {d : T.Circle} (h : d ∈ probes T) : x.inter d ≤ measure F q x :=
  le_trans (by simpa using List.le_sum_of_mem (List.mem_map_of_mem (f := x.inter) h))
    (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_range.2 pos))

/-- Step 1 of Lemma 8.14. If the curve crosses an image four times, then some bicorn curve is shorter by a sixth. -/
theorem exists_shorter (period : (F ^ q).1 ∈ T.pi) {j : ℕ} (lt : j < q) (many : ¬ x.CrossesAtMost ((F ^ j).1 x) 3) :
    ∃ u ∈ surgeries F q x, 6 * measure F q u ≤ 5 * measure F q x := by
  obtain ⟨same, start⟩ := crossing_spec x ((F ^ j).1 x)
  replace start : (crossing x ((F ^ j).1 x)).Follows x :=
    not_not.1 fun h => many ⟨[], by simp, fun z hz follows => (h (start z hz (.inl follows))).elim⟩
  let Y (k : ℕ) := (nextCrossing x)^[k] (crossing x ((F ^ j).1 x))
  have next : ∀ k, IsNextCrossing x (Y k) (Y (k + 1)) := isNextCrossing_iterate start
  have within (i k : ℕ) (le : k ≤ 3) : (slide x 1 (Y i)).Nested (Y k) := not_not.1 fun h => many <| by
    rw [Circle.CrossesAtMost, ← Circle.walls_eq same]
    exact (crossesAtMost_iff (Y := Y) start next).2 ⟨i, k, le, h⟩
  have each := sum_inter_bicorns_le (U := fun k => (bicorns x (Y k)).1) (V := fun k => (bicorns x (Y k)).2)
    (Y := Y) start next (within 0 3 le_rfl) fun k lt => by
      have step : Y (k + 1) = nextCrossing x (Y k) := Function.iterate_succ_apply' ..
      rw [step]
      exact (nextCrossing_spec (crossing_follows (Y := Y) start next k)).2 fun eq =>
        nested_irrefl _ (step.trans eq ▸ within k (k + 1) lt)
  -- The measures of the six bicorns add up to at most five times that of `x`.
  have total : ∑ k ∈ Finset.range 3, (measure F q (bicorns x (Y k)).1 + measure F q (bicorns x (Y k)).2) ≤
      2 * measure F q x + 3 * measure F q (Y 0) := by
    simp only [measure, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    induction probes T with
    | nil => simp
    | cons d L ih =>
      obtain ⟨d, rfl⟩ := (F ^ i).1.surjective d
      have := each d
      simp only [List.map_cons, List.sum_cons, inter_map (F ^ i).2, Finset.sum_add_distrib] at this ih ⊢
      omega
  rw [measure_eq_of_mem_walls (y := Y 0) same, measure_pow_apply period] at total
  by_contra! none
  have long (k : ℕ) (hk : k ∈ Finset.range 3) :
      10 * measure F q x < 6 * (measure F q (bicorns x (Y k)).1 + measure F q (bicorns x (Y k)).2) := by
    have mem (u : T.Circle) (h : u ∈ [(bicorns x (Y k)).1, (bicorns x (Y k)).2]) : u ∈ surgeries F q x := by
      refine List.mem_flatMap.2 ⟨j, List.mem_range.2 lt, List.mem_flatMap.2 ⟨Y k, ?_, h⟩⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by rw [Finset.mem_range] at hk; omega
      exacts [.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))]
    have := none _ (mem _ (.head _))
    have := none _ (mem _ (.tail _ (.head _)))
    omega
  have := Finset.sum_lt_sum_of_nonempty (by simp) long
  rw [← Finset.mul_sum (a := 6), Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem improve_cases (F : T.mod) (q : ℕ) (x : T.Circle) :
    (improve F q x = x ∧ ∀ u ∈ surgeries F q x, ¬ 6 * measure F q u ≤ 5 * measure F q x) ∨
      ∃ u, improve F q x = shorten u ∧ 6 * measure F q u ≤ 5 * measure F q x := by
  unfold improve
  cases h : List.find? _ (surgeries F q x) with
  | none => exact .inl ⟨rfl, by simpa using h⟩
  | some u => exact .inr ⟨u, rfl, by simpa using List.find?_some h⟩

/-- The curve after all rounds. Four successful rounds halve the measure. -/
def shortCurve (F : T.mod) (q : ℕ) (x : T.Circle) : T.Circle :=
  (improve F q)^[4 * ((measure F q x).log2 + 1)] (shorten x)

/-- The measure is a positive integer, so in the end no round can succeed. -/
theorem crossesAtMost_shortCurve (pos : 0 < q) (period : (F ^ q).1 ∈ T.pi) (x : T.Circle) {j : ℕ} (lt : j < q) :
    (shortCurve F q x).CrossesAtMost ((F ^ j).1 (shortCurve F q x)) 3 := by
  have all (k : ℕ) {y : T.Circle} (eq : y = (improve F q)^[k] (shorten x))
      (more : ∃ u ∈ surgeries F q y, 6 * measure F q u ≤ 5 * measure F q y) :
      6 ^ k * measure F q y ≤ 5 ^ k * measure F q x := by
    induction k generalizing y with
    | zero => simp [eq, measure_eq_of_mem_walls (shorten_mem_walls x)]
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at eq
      generalize (improve F q)^[k] (shorten x) = z at eq ih
      by_cases before : ∃ u ∈ surgeries F q z, 6 * measure F q u ≤ 5 * measure F q z
      · obtain ⟨u, step, le⟩ := (improve_cases F q z).resolve_left fun h => before.elim fun u k => h.2 u k.1 k.2
        rw [eq, step, measure_eq_of_mem_walls (shorten_mem_walls u), pow_succ, mul_assoc, pow_succ', mul_assoc]
        exact (Nat.mul_le_mul_left _ le).trans (mul_left_comm (6 ^ k) .. ▸ Nat.mul_le_mul_left 5 (ih rfl before))
      · rw [improve, List.find?_eq_none.2 (by simpa using before)] at eq
        exact (before ((show y = z from eq) ▸ more)).elim
  by_contra many
  have le := all _ rfl (exists_shorter (x := shortCurve F q x) period lt many)
  obtain ⟨d, mem, crosses⟩ := exists_probe_inter_pos (shortCurve F q x)
  refine (le.trans' (Nat.le_mul_of_pos_right _ (crosses.trans_le (inter_le_measure pos mem)))).not_gt ?_
  refine (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := measure F q x)) (by positivity)).trans_le ?_
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

end

variable {A : Type} {e : A → Tree} {T : A → Triangulation} [∀ a, (T a).IsClosed] {F : ∀ a, (T a).mod} {q : A → ℕ}
  {x : ∀ a, (T a).Circle}

@[ptime] theorem btime_measure (hT : PTime e T) (hF : PTime e F) (hq : PTime e q) (hx : PTime e x) :
    BTime e fun a => measure (F a) (q a) (x a) := by
  unfold measure; polytime

/-- The rounds take polynomial time in all, because the measure bounds the weights and never grows. -/
theorem ptime_shortCurve (hT : PTime e T) (hF : PTime e F) (hq : PTime e q) (hx : PTime e x) (pos : ∀ a, 0 < q a) :
    PTime e fun a => shortCurve (F a) (q a) (x a) := by
  refine PTime.iterate_of_invariant (smallIf_shorten (H := fun a => (measure (F a) (q a) (x a)).log2 + 1) hT
    (PTime.pbound (by polytime))) (fun a i hi => ?_) (by unfold improve surgeries; polytime) (by polytime) (by polytime)
  suffices ∃ u, measure (F a) (q a) u ≤ measure (F a) (q a) (x a) ∧
      (improve (F a) (q a))^[i] (shorten (x a)) = shorten u from
    this.imp fun u h => ⟨fun d mem => ((inter_le_measure (pos a) mem).trans h.1).trans_lt Nat.lt_log2_self, h.2⟩
  refine Function.Iterate.rec (fun y => ∃ u, measure (F a) (q a) u ≤ measure (F a) (q a) (x a) ∧ y = shorten u)
    ⟨_, le_rfl, rfl⟩ ?_ i
  rintro _ ⟨v, le, rfl⟩
  obtain ⟨same, -⟩ | ⟨u, step, shorter⟩ := improve_cases (F a) (q a) (shorten v)
  · exact ⟨v, le, same⟩
  · exact ⟨u, by rw [measure_eq_of_mem_walls (shorten_mem_walls v)] at shorter; omega, step⟩

end Lines

open Lines in
/-- **Lemma 8.14.** The curve that we have found crosses each of its images at most three times. -/
theorem Lines.HasPeriod.crossesAtMost_shortCurve {T : Triangulation} [T.IsClosed] {f : Lift} {q : ℕ}
    (P : HasPeriod T f.1 q) (x : T.Circle) :
    ∀ g ∈ T.extended f.1, (shortCurve (classOf T f) q x).CrossesAtMost (g (shortCurve (classOf T f) q x)) 3 := by
  intro g hg
  obtain ⟨j, lt, p, hp, rfl⟩ := P.exists_eq_mul_pow hg
  have := Lines.crossesAtMost_shortCurve (F := classOf T f) P.pos (by simpa [coe_classOf P.isLift] using P.mem) x lt
  rw [Circle.CrossesAtMost, Perm.mul_apply, Circle.walls_eq (Circle.apply_mem_walls hp (Circle.self_mem_walls _))]
  simpa only [Subgroup.coe_pow, coe_classOf P.isLift, Circle.CrossesAtMost] using this

end MappingClasses
