import MappingClasses.Closed.Periodic.Calculus
import MappingClasses.Closed.Periodic.Walk
import MappingClasses.Closed.Periodic.Orbit

/-!
# Listing the flags, the steps and the walks

This corresponds to Step 1 of Proposition 8.15, with the steps of `Walk` in the role of `Ξ₀`. The curve crosses each of
its images at most three times, so there are only polynomially many flags up to deck transformations. A step is
determined by two standard flags, a power of the class, and one of 24 translations. A walk is determined by its first
flag, and we follow it by trying all steps.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation
open scoped Classical

namespace Lines

variable {T : Triangulation} [T.IsClosed] {G : Subgroup (Perm T.Circle)} {Λ : Set T.Circle} {x y z ℓ : T.Circle}

/-- A pair of walls. In the pairs that we list, the second follows the first. -/
abbrev Flag (T : Triangulation) : Type := T.Circle × T.Circle

/-- The classes in a list, as maps of the circle. -/
def maps (L : List T.mod) : Set (Perm T.Circle) := {g | ∃ s ∈ L, s.1 = g}

/-- `P` is a list in `G` that meets every coset of the fundamental group. -/
structure Represents (G : Subgroup (Perm T.Circle)) (P : List T.mod) : Prop where
  mem : ∀ g ∈ P, g.1 ∈ G
  exists_eq : ∀ h ∈ G, ∃ g ∈ P, ∃ p ∈ T.pi, h = p * g.1

/-- The standard flags are the first three crossings of each two images of the curve. -/
def flags (P : List T.mod) (ℓ : T.Circle) : List (Flag T) :=
  (P.flatMap fun g => [g.1 ℓ, g.1 ℓ.rev].flatMap fun x => P.flatMap fun h =>
    let y := crossing x (h.1 ℓ)
    if y.Follows x then [(x, y), (x, nextCrossing x y), (x, nextCrossing x (nextCrossing x y))] else [])

/-- A list that contains all steps. We take the first wall of one standard flag to the second wall of another, slide
along it until the two crossings are next to each other, and then by up to twelve periods more. -/
def steps (P : List T.mod) (Φ : List (Flag T)) : List T.mod :=
  1 :: Φ.flatMap fun F => Φ.flatMap fun F' => P.flatMap fun g =>
    let s := pushTo (g.1 F'.1) F.2 * g
    (List.range 24).map fun i : ℕ => pushPow F.2 (i - 12 + align F.2 (s.1 F'.2) F.1.rev) * s

/-- One move of a walk, seen from the standard flag `F`: a step, and the standard flag that it takes to the next one. -/
def move (S : List T.mod) (Φ : List (Flag T)) (F : Flag T) : T.mod × Flag T :=
  let options := (S.flatMap fun s => Φ.map fun F' => (s, F')).filter fun o =>
    o.1.1 o.2.1 = F.2 ∧ F.1.rev.Nested (o.1.1 o.2.2)
  (options.filter fun o => ∀ o' ∈ options, ¬ Ccw F.2 (o.1.1 o.2.2).rev (o'.1.1 o'.2.2).rev).headD (1, F)

/-- The standard flag after `k` moves. -/
def flagAfter (S : List T.mod) (Φ : List (Flag T)) (F : Flag T) (k : ℕ) : Flag T := (fun F => (move S Φ F).2)^[k] F

/-- The product of the first `k` steps of the walk that begins with `F`. -/
def walk (S : List T.mod) (Φ : List (Flag T)) (F : Flag T) (k : ℕ) : T.mod :=
  ((List.range k).map fun i => (move S Φ (flagAfter S Φ F i)).1).prod

/-- All walks of at most `N` steps. -/
def walks (S : List T.mod) (Φ : List (Flag T)) (N : ℕ) : List T.mod :=
  1 :: Φ.flatMap fun F => (List.range (N + 1)).map fun k => walk S Φ F k

variable {P S : List T.mod} {Φ : List (Flag T)} {F : Flag T} {f : Perm Cusp} {q : ℕ}

theorem of_mem_flags (period : HasPeriod T f q) (R : Represents (T.extended f) P) (h : F ∈ flags P ℓ) :
    F.1 ∈ T.lines f ℓ ∧ F.2 ∈ T.lines f ℓ ∧ F.2.Follows F.1 := by
  simp only [flags, List.mem_flatMap, List.mem_ite_nil_right] at h
  obtain ⟨g, hg, x, hx, h, hh, follows, mem⟩ := h
  have hx : x ∈ T.lines f ℓ := ⟨_, R.mem g hg, by simpa using hx⟩
  have h₀ := (period.fewCurves ℓ).walls_subset ⟨_, R.mem h hh, .inl rfl⟩ (crossing_spec x _).1
  have n₁ := (nextCrossing_spec follows).1
  have n₂ := (nextCrossing_spec n₁.follows).1
  have h₁ := (period.fewCurves ℓ).walls_subset h₀ n₁.mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  exacts [⟨hx, h₀, follows⟩, ⟨hx, h₁, n₁.follows⟩, ⟨hx, (period.fewCurves ℓ).walls_subset h₁ n₂.mem, n₂.follows⟩]

/-- Every flag is a translate of a standard one. -/
theorem exists_mem_flags (period : HasPeriod T f q) (R : Represents (T.extended f) P)
    (few : ∀ g ∈ T.extended f, ℓ.CrossesAtMost (g ℓ) 3) (hx : x ∈ T.lines f ℓ) (hy : y ∈ T.lines f ℓ)
    (follows : y.Follows x) : ∃ p ∈ T.pi, ∃ F ∈ flags P ℓ, p F.1 = x ∧ p F.2 = y := by
  obtain ⟨g, hg, p, hp, x, standard, rfl⟩ : ∃ g ∈ P, ∃ p ∈ T.pi, ∃ z ∈ [g.1 ℓ, g.1 ℓ.rev], x = p z := by
    obtain ⟨_, mem, eq⟩ := hx
    obtain ⟨g, hg, p, hp, rfl⟩ := R.exists_eq _ mem
    exact ⟨g, hg, p, hp, by simpa using eq⟩
  obtain ⟨y, rfl⟩ := p.surjective y
  rw [apply_mem_lines (pi_le_extended hp)] at hx hy
  rw [follows_map (pi_le_mod hp)] at follows
  obtain ⟨h, hh, wall⟩ : ∃ h ∈ P, y ∈ (h.1 ℓ).walls := by
    obtain ⟨_, mem, eq⟩ := hy
    obtain ⟨h, hh, p, hp, rfl⟩ := R.exists_eq _ mem
    exact ⟨h, hh, p, hp, Circle.rev_apply h.2 ℓ ▸ eq⟩
  obtain ⟨same, start⟩ := crossing_spec x (h.1 ℓ)
  have start := start y wall (.inl follows)
  have next := isNextCrossing_iterate start
  obtain ⟨i, j, le, passed⟩ :=
    (crossesAtMost_iff (Y := fun k => (nextCrossing x)^[k] (crossing x (h.1 ℓ))) start next).1
      (period.crossesAtMost few hx ((period.fewCurves ℓ).walls_subset hy (mem_walls_of_mem wall same)))
  obtain ⟨m, k, lt, eq⟩ :=
    exists_slide_eq_crossing (Y := fun k => (nextCrossing x)^[k] (crossing x (h.1 ℓ))) start next passed
      (mem_walls_of_mem same wall) follows
  refine ⟨_, mul_mem hp (zpow_push_mem x (-m)), (x, slide x m y), ?_, congrArg p (slide_self (k := -m)),
    congrArg p (show slide x (-m) (slide x m y) = y by simp)⟩
  simp only [flags, List.mem_flatMap, List.mem_ite_nil_right]
  refine ⟨g, hg, x, standard, h, hh, start, ?_⟩
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals simp [eq]

theorem of_mem_steps (pi_le : T.pi ≤ G) (R : Represents G P) {s : T.mod} (h : s ∈ steps P Φ) : s.1 ∈ G := by
  simp only [steps, List.mem_cons, List.mem_flatMap, List.mem_map] at h
  obtain rfl | ⟨F, -, F', -, g, hg, i, -, rfl⟩ := h
  · exact one_mem G
  · rw [Subgroup.coe_mul, coe_pushPow]
    exact mul_mem (pi_le (zpow_push_mem _ _)) (mul_mem (pi_le (pushTo_spec (g.1 F'.1) F.2).1) (R.mem g hg))

/-- Every step is in the list. -/
theorem mem_steps (R : Represents G P) {F' : Flag T} {s : Perm T.Circle} (hs : s ∈ G) (hF : F ∈ Φ) (hF' : F' ∈ Φ)
    (follows : F.2.Follows F.1) (follows' : F'.2.Follows F'.1) (few : F.1.rev.CrossesAtMost (s F'.2) 3)
    (eq : s F'.1 = F.2) (close : Close F.2 F.1.rev (s F'.2)) : s ∈ maps (steps P Φ) := by
  obtain ⟨g, hg, p, hp, rfl⟩ := R.exists_eq s hs
  obtain ⟨hr, takes⟩ := pushTo_spec (g.1 F'.1) F.2
  have takes := takes ⟨p, hp, eq⟩
  obtain ⟨m, hm⟩ := Circle.exists_eq_zpow_push (x := F.2) (mul_mem hp (inv_mem hr))
    (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 takes.symm]; exact eq)
  obtain ⟨t, ht⟩ : ∃ t, t = pushTo (g.1 F'.1) F.2 * g := ⟨_, rfl⟩
  have split : p * g.1 = F.2.push ^ m * t.1 := by simp [← hm, ht, mul_assoc]
  have hv : (t.1 F'.2).Follows F.2 := by simpa [ht, takes] using (follows_map t.2).2 follows'
  have hu := rev_follows.2 follows
  obtain ⟨lower, upper⟩ := align_spec hv.1 hu.1
  obtain ⟨k, hk⟩ : ∃ k, k = align F.2 (t.1 F'.2) F.1.rev := ⟨_, rfl⟩
  rw [← hk] at lower upper
  have near : Close F.2 F.1.rev (slide F.2 k (t.1 F'.2)) := And.symm <| close_of_between (slide_follows k hv) hu
    (by rw [slide_slide]; exact (ccw_slide_of_lt hv.1 (by omega)).trans upper) lower
  rw [split] at close few ⊢
  change Close _ _ (slide F.2 m (t.1 F'.2)) at close
  change F.1.rev.CrossesAtMost (slide F.2 m (t.1 F'.2)) 3 at few
  have h₁ := close.lt_of_slide (k := k - m) hu (slide_follows m hv) few (by simpa using near)
  have h₂ := near.lt_of_slide (k := m - k) hu (slide_follows k hv)
    (by simpa only [Circle.CrossesAtMost, Circle.walls_eq (slide_mem_walls _ _ (Circle.self_mem_walls _))] using few)
    (by simpa using close)
  refine ⟨pushPow F.2 m * t, ?_, by simp⟩
  simp only [steps, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  exact .inr ⟨F, hF, F', hF', g, hg, (m - k + 12).toNat, by omega, by rw [← ht, ← hk]; congr 2; omega⟩

/-- The lists contain all flags and steps, unless the curve crosses none of its images. -/
theorem isSurvey_flags (period : HasPeriod T f q) (R : Represents (T.extended f) P)
    (few : ∀ g ∈ T.extended f, ℓ.CrossesAtMost (g ℓ) 3) (crossed : ¬ T.Reduces f ℓ) :
    IsSurvey (T.extended f) (T.lines f ℓ) (flags P ℓ) (maps (steps P (flags P ℓ))) where
  pi_le := pi_le_extended
  le_mod := period.le_mod
  few := period.fewCurves ℓ
  nonempty := ⟨ℓ, self_mem_lines⟩
  apply_mem _ hg _ := apply_mem_lines hg
  crossed y := fun ⟨h, hh, eq⟩ => by
    obtain ⟨g, hg, t⟩ : ∃ g ∈ T.extended f, ℓ.Transverse (g ℓ) := by simpa [Reduces] using crossed
    have t := (Circle.transverse_apply_iff (period.le_mod hh)).2 t
    have mem : h (g ℓ) ∈ T.lines f ℓ := ⟨_, mul_mem hh hg, .inl rfl⟩
    rw [← Circle.rev_apply (period.le_mod hh)] at eq
    rcases transverse_iff.1 (by by_picture [t, eq, ends y (h ℓ)] : y.Transverse (h (g ℓ))) with k | k
    exacts [⟨_, mem, k⟩, ⟨_, (period.fewCurves ℓ).rev_mem mem, k⟩]
  flags _ hx _ hy follows := (exists_mem_flags period R few hx hy follows).imp fun _ h => ⟨h.1, pi_le_extended h.1, h.2⟩
  steps s hs F hF F' hF' :=
    have h := of_mem_flags period R hF
    have h' := of_mem_flags period R hF'
    mem_steps R hs hF hF' h.2.2 h'.2.2
      (period.crossesAtMost few ((period.fewCurves ℓ).rev_mem h.1) ((apply_mem_lines hs).2 h'.2.1))

private theorem headD_mem {α : Type} {L : List α} {a b : α} (h : b ∈ L) : L.headD a ∈ L := by cases L <;> simp_all

private theorem headD_mem_cons {α : Type} (L : List α) (a : α) : L.headD a = a ∨ L.headD a ∈ L := by cases L <;> simp

theorem move_cases (S : List T.mod) (Φ : List (Flag T)) (F : Flag T) :
    move S Φ F = (1, F) ∨ (move S Φ F).1 ∈ S ∧ (move S Φ F).2 ∈ Φ := by
  refine (headD_mem_cons _ _).imp_right fun h => ?_
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.1 (List.mem_filter.1 (List.mem_filter.1 h).1).1
  obtain ⟨F', hF', (eq : _ = move S Φ F)⟩ := List.mem_map.1 h
  exact eq ▸ ⟨hs, hF'⟩

theorem of_mem_walks (hS : ∀ s ∈ S, s.1 ∈ G) {N : ℕ} {w : T.mod} (h : w ∈ walks S Φ N) : w.1 ∈ G := by
  simp only [walks, List.mem_cons, List.mem_flatMap, List.mem_map] at h
  obtain rfl | ⟨F, -, k, -, rfl⟩ := h
  · exact one_mem G
  refine (G.comap T.mod.subtype).list_prod_mem (List.forall_mem_map.2 fun i _ => ?_)
  exact (move_cases S Φ _).elim (fun h => h ▸ one_mem _) fun h => hS _ h.1

/-- A move leads to the next flag of the walk. -/
theorem move_spec (A : IsSurvey G Λ Φ (maps S)) (hS : ∀ s ∈ S, s.1 ∈ G) (hΦ : ∀ F ∈ Φ, F.2 ∈ Λ ∧ F.2.Follows F.1)
    (hF : F ∈ Φ) (next : IsNext Λ F.1 F.2 z) :
    (move S Φ F).2 ∈ Φ ∧ (move S Φ F).1.1 (move S Φ F).2.1 = F.2 ∧ (move S Φ F).1.1 (move S Φ F).2.2 = z := by
  obtain ⟨p, -, hp, F', hF', eq, rfl⟩ := A.flags _ (hΦ F hF).1 z next.mem next.follows
  have bigger := slide_nested next.follows two_pos
  have wider := slide_nested (rev_follows.2 (hΦ F hF).2) two_pos
  rw [slide_zero] at bigger wider
  obtain ⟨s, hs, rfl⟩ := A.steps p hp F hF F' hF' eq ⟨fun h =>
    nested_irrefl _ (nested_trans h (nested_trans wider next.misses)),
    fun h => next.furthest _ (A.few.slide_mem _ 2 next.mem) (slide_follows 2 next.follows) h
      (by by_picture [next.follows, slide_follows 2 next.follows, bigger])⟩
  unfold move
  extract_lets options
  have mem (o : T.mod × Flag T) : o ∈ options ↔ (o.1 ∈ S ∧ o.2 ∈ Φ) ∧ o.1.1 o.2.1 = F.2 ∧
      F.1.rev.Nested (o.1.1 o.2.2) := by
    simp only [options, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    exact and_congr_left' ⟨by rintro ⟨s, hs, F, hF, rfl⟩; exact ⟨hs, hF⟩, fun h => ⟨_, h.1, _, h.2, rfl⟩⟩
  have best (o : T.mod × Flag T) (h : o ∈ options) : (o.1.1 o.2.2).Follows F.2 ∧
      ¬ Ccw F.2 (s.1 F'.2).rev (o.1.1 o.2.2).rev := by
    obtain ⟨⟨h₁, h₂⟩, eq, misses⟩ := (mem o).1 h
    have follows := eq ▸ (follows_map o.1.2).2 (hΦ _ h₂).2
    exact ⟨follows, next.furthest _ ((A.apply_mem _ (hS _ h₁) _).2 (hΦ _ h₂).1) follows misses⟩
  have ours := (mem (s, F')).2 ⟨⟨hs, hF'⟩, eq, next.misses⟩
  generalize ho : List.headD _ _ = o
  obtain ⟨option, furthest⟩ := List.mem_filter.1
    (ho ▸ headD_mem (List.mem_filter.2 ⟨ours, decide_eq_true fun o h => (best o h).2⟩))
  exact ⟨((mem o).1 option).1.2, ((mem o).1 option).2.1,
    by by_picture [next.follows, best o option, of_decide_eq_true furthest _ ours, ends (o.1.1 o.2.2) (s.1 F'.2)]⟩

/-- The listed products follow every walk that begins with a standard flag. -/
theorem traces_walks (A : IsSurvey G Λ Φ (maps S)) (hS : ∀ s ∈ S, s.1 ∈ G) (hΦ : ∀ F ∈ Φ, F.2 ∈ Λ ∧ F.2.Follows F.1)
    (N : ℕ) : Traces G Λ Φ (maps (walks S Φ N)) N := by
  intro X hX start k le
  have mem {k : ℕ} (le : k ≤ N) : walk S Φ (X 0, X 1) k ∈ walks S Φ N :=
    List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, start, List.mem_map_of_mem (List.mem_range.2 (by omega))⟩)
  refine ⟨_, ⟨_, mem le, rfl⟩, of_mem_walks hS (mem le), flagAfter S Φ (X 0, X 1) k, ?_⟩
  induction k with
  | zero => simpa [walk, flagAfter] using start
  | succ k ih =>
    obtain ⟨hF, h₁, h₂⟩ := ih (by omega)
    have hg := inv_mem (of_mem_walks hS (mem (k := k) (by omega)))
    have next := (hX.next k).map (A.le_mod hg) (A.apply_mem _ hg)
    rw [Perm.inv_eq_iff_eq.2 h₁.symm, Perm.inv_eq_iff_eq.2 h₂.symm] at next
    obtain ⟨mem, k₁, k₂⟩ := move_spec A hS hΦ hF next
    rw [flagAfter, Function.iterate_succ_apply', ← flagAfter, walk, List.range_succ, List.map_append, List.prod_append,
      ← walk, List.map_singleton, List.prod_singleton, Subgroup.coe_mul, Perm.mul_apply, Perm.mul_apply, k₁, k₂]
    exact ⟨mem, h₂, by simp⟩

/-! ## Running times -/

variable {A : Type} {e : A → Tree} {T : A → Triangulation} [∀ a, (T a).IsClosed] {P S : ∀ a, List (T a).mod}
  {Φ : ∀ a, List (Flag (T a))} {F : ∀ a, Flag (T a)} {n : A → ℕ}

@[ptime] theorem ptime_flags {ℓ : ∀ a, (T a).Circle} (hT : PTime e T) (hP : PTime e P) (hℓ : PTime e ℓ) :
    PTime e fun a => flags (P a) (ℓ a) := by
  unfold flags; polytime

@[ptime] theorem ptime_steps (hT : PTime e T) (hP : PTime e P) (hΦ : PTime e Φ) :
    PTime e fun a => steps (P a) (Φ a) := by
  unfold steps; polytime

@[ptime] theorem ptime_move (hT : PTime e T) (hS : PTime e S) (hΦ : PTime e Φ) (hF : PTime e F) :
    PTime e fun a => move (S a) (Φ a) (F a) := by
  unfold move; polytime

@[ptime] theorem ptime_flagAfter (hT : PTime e T) (hS : PTime e S) (hΦ : PTime e Φ) (hF : PTime e F) (hn : PTime e n) :
    PTime e fun a => flagAfter (S a) (Φ a) (F a) (n a) :=
  PTime.iterate_of_invariant (f := fun a F => (move (S a) (Φ a) F).2) (.mem (l := fun a => F a :: Φ a) (by polytime))
    (fun a i _ => Function.Iterate.rec (f := fun F => (move (S a) (Φ a) F).2) (· ∈ F a :: Φ a) List.mem_cons_self
      (fun G h => (move_cases (S a) (Φ a) G).elim (fun eq => by rwa [eq]) fun h => List.mem_cons_of_mem _ h.2) i)
    (by polytime) hn hF

@[ptime] theorem ptime_walks (hT : PTime e T) (hS : PTime e S) (hΦ : PTime e Φ) (hn : PTime e n) :
    PTime e fun a => walks (S a) (Φ a) (n a) := by
  unfold walks walk; polytime

end Lines

end MappingClasses
