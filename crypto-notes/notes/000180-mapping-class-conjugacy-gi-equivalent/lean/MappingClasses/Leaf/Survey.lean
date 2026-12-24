import MappingClasses.Leaf.Walk
import MappingClasses.Returns.Algorithms
import MappingClasses.Tracing.Arcs
import MappingClasses.Tracing.Classes

/-!
# Finding an arc in every basin

This is the walk around the puncture as an algorithm. We call its output the *survey*. A step multiplies the weight of
the arc by at most a polynomial power of the norm of the class. After each step we replace the arc by its *standard
lift* `tidyArc`, which is traced afresh from the coordinates and so has a short code.
-/

noncomputable section

namespace MappingClasses.Leaf

open Complexity Equiv

variable {T : Triangulation} {p a b x₀ : Cusp} {g : Lift} {H W : ℕ}

/-! ## A wide return -/

open Classical in
/-- Two wedges between the arcs `a k`, and a return that is wide for them. -/
def wideReturn (T : Triangulation) (p : Cusp) (a : ℕ → Cusp) : ℕ × ℕ × Lift :=
  ((List.range (wedges T.size)).flatMap fun i => (List.range (wedges T.size)).filterMap fun j =>
    (canFind_commonReturn.run (T, p, a i, a (i + 1), a j, a (j + 1))).map fun u =>
      if Ccw p (u.1 p) (a i) then (i, j, u) else (j, i, u⁻¹)).headD (0, 0, 1)

/-- Trying all pairs of wedges finds the return that `exists_wide` promises. -/
theorem wideReturn_spec (a : ℕ → Cusp) (simple : ∀ i ≤ wedges T.size, T.IsArc (p, a i))
    (lt : ∀ i < wedges T.size, Ccw p (a i) (a (i + 1))) (turn : Ccw p (a (wedges T.size)) (T.loop p (a 0))) :
    ∃ i < wedges T.size, ∃ j < wedges T.size, ∃ u : Lift,
      wideReturn T p a = (i, j, u) ∧ Wide T p (a i) (a (i + 1)) (a j) (a (j + 1)) u.1 := by
  have spec {i j : ℕ} (hi : i < wedges T.size) (hj : j < wedges T.size) := canFind_commonReturn.spec
    (T, p, a i, a (i + 1), a j, a (j + 1)) ⟨simple _ hi.le, simple _ hi, simple _ hj.le, simple _ hj⟩
  have wide {i j : ℕ} {u : Perm Cusp} (hi : i < wedges T.size) (near : Ccw p (u p) (a i))
      (h : u ∈ T.returns p (a (i + 1)) (a j)) (h' : u ∈ T.returns p (a i) (a (j + 1))) :
      Wide T p (a i) (a (i + 1)) (a j) (a (j + 1)) u :=
    ⟨h.1.1, h.2, near, (rises_of_mem_meets h.1 (near.trans (lt i hi))).2,
      ((rises_iff h.1.1).1 (rises_of_mem_meets h'.1 near)).2⟩
  unfold wideReturn
  generalize found : List.flatMap _ _ = L
  obtain _ | ⟨w, L⟩ := L
  · obtain ⟨i, hi, j, hj, u, h⟩ := exists_wide a simple lt turn
    have none := List.filterMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 found i (List.mem_range.2 hi)) j
      (List.mem_range.2 hj)
    refine absurd ⟨?_, ?_, ?_, ?_⟩ ((spec hi hj).1 (Option.map_eq_none_iff.1 none) u) <;>
      refine ⟨(h.rises (simple _ (by omega)).ne.symm (simple _ (by omega)).ne.symm ?_ ?_ ?_ ?_).mem h.mem, h.isArc⟩ <;>
      first | exact not_ccw_self_right | exact (lt _ ‹_›).asymm
  have mem : w ∈ w :: L := List.mem_cons_self
  simp only [← found, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at mem
  obtain ⟨i, hi, j, hj, u, e, rfl⟩ := mem
  obtain ⟨h₀, h₁, h₂, -⟩ := (spec hi hj).2 u e
  split_ifs with near
  · exact ⟨i, hi, j, hj, u, rfl, wide hi near h₂ h₁⟩
  · exact ⟨j, hj, i, hi, u⁻¹, rfl,
      wide hj ((rises_or_rises h₀.1).resolve_left fun h => near h.1).1 (inv_mem_returns h₁) (inv_mem_returns h₂)⟩

/-! ## One step -/

open Classical in
/-- A simple arc beyond the attracting leaf, for an arc `a` that moves up. -/
def beyondLeaf (T : Triangulation) (p : Cusp) (g : Lift) (a : Cusp) : Cusp :=
  let w := wideReturn T p fun k => (T.power g (3 * k)).1 a
  let u := w.2.2
  let v := canFind_isFirst.run (T, p, (T.power g (3 * w.1 + 3)).1 a, u.1⁻¹ p)
  if Ccw p (u.1 p) (g.1 (u.1 p)) then farEnd p (v.1 p) (v.1 (u.1⁻¹ p)) else u.1⁻¹ p

@[polytime] theorem polyTime_beyondLeaf :
    PolyTime fun x : Triangulation × Cusp × Lift × Cusp => beyondLeaf x.1 x.2.1 x.2.2.1 x.2.2.2 := by polytime

/-- `b` is a simple arc that is fixed or lies in the basin after that of `a`, and is not much longer than `a`. -/
structure Step (T : Triangulation) (p : Cusp) (g : Perm Cusp) (a b : Cusp) : Prop where
  isArc : T.IsArc (p, b)
  next : g b = b ∨ Adjacent p g a b
  short : ∀ {H W}, NormBits g H → weight p a < 2 ^ W → weight p b < 2 ^ (W + (iterations T.size * (H + 2) + 4))

theorem power_apply (hg : IsLift T T g.1) (n : ℕ) : (T.power g n).1 a = (g.1 ^ (n : ℤ)) a := by
  rw [hg.power_eq, Subgroup.coe_pow, zpow_natCast]

/-- The construction of `NextBasin` makes one step of the walk. -/
theorem Steady.step_beyondLeaf (hg : Steady T p g.1) (ha : T.IsArc (p, a)) (up : Ccw p a (g.1 a)) :
    Step T p g.1 a (beyondLeaf T p g a) := by
  obtain ⟨i, hi, j, hj, u, e, wide⟩ := wideReturn_spec (fun k => (g.1 ^ (3 * k : ℤ)) a)
    (fun _ _ => (hg.zpow _).isArc ha) (fun _ _ => (hg.ccw_zpow_iff up).2 (by omega)) (by simpa using hg.slow ha.ne _)
  simp only [Nat.cast_succ, mul_add_one] at wide
  have h : Lasting T p g.1 a (3 * i) (3 * j) u.1 := ⟨hg.toFixes, ha, up, wide⟩
  have simple := wide.isArc.inv wide.mem
  have back := weight_le_of_mem_meets (inv_mem_meets.2 ((h.rises (3 * i) (3 * j)).mem wide.mem))
  -- The new arc is spliced together from three iterates.
  have short {b : Cusp} (le : weight p b ≤ weight p ((g.1 ^ (3 * i + 3 : ℤ)) a) + weight p (u.1⁻¹ p)) {H W : ℕ}
      (norm : NormBits g.1 H) (lt : weight p a < 2 ^ W) : weight p b < 2 ^ (W + (iterations T.size * (H + 2) + 4)) := by
    have bound (k : ℤ) (hk : 0 ≤ k ∧ k ≤ 3 * wedges T.size := by omega) :
        weight p ((g.1 ^ k) a) < 2 ^ (W + (iterations T.size * (H + 2) + 2)) := by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
      have := ((norm.pow hg.isLift.preservesOrder n).mono (Nat.mul_le_mul_right _
        (show n ≤ iterations T.size by unfold iterations; omega))).weight_lt (hg.isLift.pow n).preservesOrder p a
      rw [← zpow_natCast g.1, (hg.zpow n).apply_eq] at this
      exact this.trans_le (pow_add 2 W _ ▸ Nat.mul_le_mul_right _ lt)
    have := bound (3 * i)
    have := bound (3 * j)
    have := bound (3 * i + 3)
    rw [show W + (iterations T.size * (H + 2) + 4) = W + (iterations T.size * (H + 2) + 2) + 2 by omega, pow_add 2 _ 2]
    omega
  rw [beyondLeaf, show wideReturn T p (fun k => (T.power g (3 * k)).1 a) = (i, j, u) by
    simpa only [power_apply hg.isLift, Nat.cast_mul, Nat.cast_ofNat] using e]
  simp only [power_apply hg.isLift, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  split_ifs with rises
  · have first := canFind_isFirst.spec (T, p, _, _) ⟨simple, _, h.shift_mem_meets rises⟩
    exact ⟨isArc_farEnd first (h.isArc_zpow _) simple, h.adjacent_farEnd rises first rfl,
      short (weight_farEnd_le first.mem)⟩
  · exact ⟨simple, h.adjacent_inv rises, short (Nat.le_add_left ..)⟩

open Classical in
/-- The next arc of the walk. -/
def nextArc (T : Triangulation) (p : Cusp) (g : Lift) (a : Cusp) : Cusp :=
  if g.1 a = a then a else beyondLeaf T p (if Ccw p a (g.1 a) then g else g⁻¹) a

theorem Steady.step_nextArc (hg : Steady T p g.1) (ha : T.IsArc (p, a)) : Step T p g.1 a (nextArc T p g a) := by
  unfold nextArc
  split_ifs with moved up
  · exact ⟨ha, .inl moved, fun _ lt => lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))⟩
  · exact hg.step_beyondLeaf ha up
  · have step := Steady.step_beyondLeaf (g := g⁻¹) hg.inv ha ((hg.up_or_up moved).resolve_left up)
    exact ⟨step.isArc, step.next.imp inv_fixed_iff.1 .of_inv, fun norm => step.short norm.inv⟩

/-! ## The walk -/

/-- The end of the lift of the arc `c` that leaves `p` in the turn that begins at `x₀`. -/
def place (T : Triangulation) (p x₀ : Cusp) (c : Chord) : Cusp :=
  let y := (T.carryCusp c.1 p).1 c.2
  (T.loop p ^ (-(canFind_wholeTurns.run (T, p, x₀, y)).val)) y

@[polytime] theorem polyTime_place :
    PolyTime fun x : Triangulation × Cusp × Cusp × Chord => place x.1 x.2.1 x.2.2.1 x.2.2.2 := by polytime

theorem place_spec {c : Chord} (ne : p ≠ x₀) (ne' : p ≠ b) (same : T.SameArc (p, b) c) :
    InTurn T p x₀ (place T p x₀ c) ∧ ∃ j : ℤ, (T.loop p ^ j) (place T p x₀ c) = b := by
  obtain ⟨x, y⟩ := c
  obtain ⟨γ, hγ, rfl, rfl⟩ : ∃ γ ∈ T.deck, γ p = x ∧ γ b = y := same
  obtain ⟨k, e⟩ := Triangulation.exists_eq_zpow_loop (p := p) (mul_mem (T.carryCusp_mem (γ p) p) hγ)
    (Triangulation.carryCusp_apply (Triangulation.puncture_deck_apply hγ p))
  simp only [place, ← Perm.mul_apply _ γ, e]
  have floor := canFind_wholeTurns.spec (T, p, x₀, _) ⟨ne.symm, ((Fixes.loop T p).zpow k).apply_ne ne'.symm⟩
  generalize canFind_wholeTurns.run _ = m at floor
  exact ⟨inTurn_of_floor floor, m.val - k,
    by simp only [zpow_apply_zpow, show m.val - k + (-m.val + k) = 0 by omega]; rfl⟩

/-- The standard lift of the arc that the walk from `x₀` reaches after `k` steps. -/
def walk (T : Triangulation) (p : Cusp) (g : Lift) (x₀ : Cusp) : ℕ → Chord
  | 0 => (p, x₀)
  | k + 1 => T.tidyArc (p, nextArc T p g (place T p x₀ (walk T p g x₀ k)))

/-- The arcs of the walk are simple and lie within one turn. Each step adds polynomially many bits to their weight. -/
theorem Steady.walk_spec (hg : Steady T p g.1) (edge : Farey p x₀) (k : ℕ) :
    let x := place T p x₀ (walk T p g x₀ k)
    T.IsArc (p, x) ∧ InTurn T p x₀ x ∧
      ∀ H, NormBits g.1 H → weight p x < 2 ^ (k * (iterations T.size * (H + 2) + 4)) := by
  have placed {b : Cusp} {c : Chord} (hb : T.IsArc (p, b)) (same : T.SameArc (p, b) c) :
      T.IsArc (p, place T p x₀ c) ∧ InTurn T p x₀ (place T p x₀ c) ∧ weight p (place T p x₀ c) = weight p b := by
    obtain ⟨within, j, e⟩ := place_spec edge.ne hb.ne same
    have same : T.SameArc (p, place T p x₀ c) (p, b) := ⟨_, zpow_mem (T.loop_mem p) j, T.zpow_loop_apply_self p j, e⟩
    exact ⟨hb.congr same.symm, within, same.weight_eq⟩
  induction k with
  | zero =>
    obtain ⟨simple, within, e⟩ := placed (Triangulation.isArc_of_farey (a := (p, x₀)) edge) (.refl _)
    exact ⟨simple, within, fun _ _ => (e.trans (weight_eq_zero_iff.2 (.inr edge))).trans_lt (Nat.two_pow_pos _)⟩
  | succ k ih =>
    have step := hg.step_nextArc ih.1
    obtain ⟨simple, within, e⟩ := placed step.isArc step.isArc.sameArc_tidyArc
    exact ⟨simple, within, fun H norm => e.trans_lt (Nat.succ_mul .. ▸ step.short norm (ih.2.2 H norm))⟩

/-- So the walk takes polynomial time. -/
theorem canFind_walk : CanFind
    (fun ((T, p, g, x₀, _) : Triangulation × Cusp × Lift × Cusp × ℕ) => Steady T p g.1 ∧ Farey p x₀)
    fun (T, p, g, x₀, k) (c : Chord) => c = walk T p g x₀ k := by
  obtain ⟨c, short⟩ := Triangulation.exists_codeLength_tidyArc_le
  obtain ⟨d, norm⟩ := exists_normBits_codeLength
  refine canFind_loop (α := Triangulation × Cusp × Lift × Cusp × ℕ) (fun (_, p, _, x₀, _) => (p, x₀))
    (fun (T, p, g, x₀, _) c => T.tidyArc (p, nextArc T p g (place T p x₀ c))) (fun (_, _, _, _, k) => k)
    (fun (T, _, g, _, k) => (T.size + k * (iterations T.size * ((codeLength g + 1) ^ d + 2) + 4) + 2) ^ c)
    (fun (T, p, g, x₀, _) k c => c = walk T p g x₀ k) (fun _ _ => rfl) ?_
  rintro ⟨T, p, g, x₀, k⟩ ⟨hg, edge⟩ i lt _ rfl
  obtain ⟨simple, -, light⟩ := hg.walk_spec edge i
  exact ⟨rfl, short _ _ _ (((hg.step_nextArc simple).short (norm g) (light _ (norm g))).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ lt)))⟩

/-- The arcs of a long enough walk, and a return that is wide for every second one of them. -/
def survey (T : Triangulation) (p : Cusp) (g : Lift) (x₀ : Cusp) : List Cusp :=
  (wideReturn T p fun k => place T p x₀ (canFind_walk.run (T, p, g, x₀, 2 * k))).2.2.1 p ::
    (List.range (2 * wedges T.size + 1)).map fun k => place T p x₀ (canFind_walk.run (T, p, g, x₀, k))

@[polytime] theorem polyTime_survey :
    PolyTime fun x : Triangulation × Cusp × Lift × Cusp => survey x.1 x.2.1 x.2.2.1 x.2.2.2 := by polytime

/-- **The survey finds a simple arc in every basin,** unless it finds one that is fixed. -/
theorem Steady.covers_survey (hg : Steady T p g.1) (edge : Farey p x₀)
    (moved : ∀ a ∈ survey T p g x₀, T.IsArc (p, a) → g.1 a ≠ a) :
    Covers T p g.1 {a | a ∈ survey T p g x₀ ∧ T.IsArc (p, a)} := by
  let x (k : ℕ) := place T p x₀ (walk T p g x₀ k)
  have run (k : ℕ) : canFind_walk.run (T, p, g, x₀, k) = walk T p g x₀ k :=
    canFind_walk.spec (T, p, g, x₀, k) ⟨hg, edge⟩
  simp only [survey, run] at moved ⊢
  have simple (k : ℕ) : T.IsArc (p, x k) := (hg.walk_spec edge k).1
  have listed {k : ℕ} {y : Cusp} (le : k ≤ 2 * wedges T.size) : x k ∈ y :: (List.range (2 * wedges T.size + 1)).map x :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))
  have start : x 0 = x₀ := by
    obtain ⟨⟨lo, hi⟩, j, e⟩ : InTurn T p x₀ (x 0) ∧ ∃ j : ℤ, (T.loop p ^ j) (x 0) = x₀ :=
      place_spec edge.ne edge.ne (.refl _)
    have order {i j : ℤ} := Triangulation.ccw_zpow_loop_iff (T := T) (i := i) (j := j) hi.ne₁₂.symm
    have : ¬ 0 < j := fun h => lo (by simpa [e] using order.2 h)
    have : 0 < j + 1 := order.1 (by rwa [← apply_zpow, e, zpow_zero])
    simpa [show j = 0 by omega] using e
  have within (k : ℕ) : InTurn T p (x 0) (x k) := by rw [start]; exact (hg.walk_spec edge k).2.1
  obtain covers | climbs := hg.covers_or_climbs x (2 * wedges T.size)
    (fun k le => moved _ (listed le) (simple k)) within fun k lt => by
      have step := hg.step_nextArc (simple k)
      obtain ⟨-, j, e⟩ := place_spec (b := nextArc T p g (x k)) edge.ne step.isArc.ne step.isArc.sameArc_tidyArc
      have next := step.next
      rw [← e, hg.fixed_loop_iff] at next
      exact ⟨j, next.resolve_left (moved _ (listed lt) (simple (k + 1)))⟩
  · exact covers.mono (by rintro _ ⟨k, le, rfl⟩; exact ⟨listed le, simple k⟩)
  -- If the walk keeps climbing, then the wide return at the head of the survey is fixed.
  obtain ⟨i, hi, j, hj, u, e, wide⟩ := wideReturn_spec (fun k => x (2 * k)) (fun _ _ => simple _)
    (fun i _ => (climbs _ (by omega)).ccw.trans (climbs (2 * i + 1) (by omega)).ccw) (within _).2
  exact absurd (hg.fixed_of_wide wide (climbs _ (by omega)) (climbs (2 * i + 1) (by omega)) (climbs _ (by omega))
    (climbs (2 * j + 1) (by omega))) (moved _ (by rw [e]; exact List.mem_cons_self) wide.isArc)

end MappingClasses.Leaf
