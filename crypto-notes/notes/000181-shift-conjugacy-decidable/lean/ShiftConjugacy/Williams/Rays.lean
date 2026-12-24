import ShiftConjugacy.EdgeShifts
import ShiftConjugacy.DimensionModules
/-!
# Beams and their classes (Section 5.1)

A beam is a finite disjoint union of rays, and its class in D_A is the sum of their classes. This is well defined,
because splitting a ray by its next edge is the relation e_i = t ∑ A_ij e_j. So a map that induces an isomorphism on
rays does so on beams, and induced isomorphisms compose.
-/
namespace ShiftConjugacy
open Matrix Finset Filter
variable {ι κ μ : Type}
variable {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {C : Matrix μ μ ℕ} {s : ℕ} {U U' : Set (edgeShift A)}
  {x y : edgeShift A}

theorem mem_ray_self (x : edgeShift A) (s : ℕ) : x ∈ ray x s := fun _ _ => rfl

theorem mem_ray_symm (h : y ∈ ray x s) : x ∈ ray y s := fun i hi => (h i hi).symm

theorem src_eq_of_mem_ray (h : y ∈ ray x s) : (y.1 s).src = (x.1 s).src := by
  rw [src_eq_tgt, src_eq_tgt, h _ (by omega)]

variable [DecidableEq ι] {v v' : DimensionModule A}

/-- `U` is a disjoint union of rays that end at time `s`, and their classes add up to `v`. -/
def IsBeamAt (s : ℕ) (U : Set (edgeShift A)) (v : DimensionModule A) : Prop :=
  ∃ ys : Finset (edgeShift A),
    (ys : Set (edgeShift A)).PairwiseDisjoint (ray · s) ∧ U = ⋃ y ∈ ys, ray y s ∧ v = ∑ y ∈ ys, rayClass y s

theorem IsBeamAt.congr (h : IsBeamAt s U v) (points : ∀ y, y ∈ U' ↔ y ∈ U) (same : v' = v) : IsBeamAt s U' v' := by
  rwa [Set.ext points, same]

theorem IsBeamAt.empty : IsBeamAt s (∅ : Set (edgeShift A)) 0 := ⟨∅, by simp, by simp, by simp⟩

theorem isBeamAt_ray (x : edgeShift A) (s : ℕ) : IsBeamAt s (ray x s) (rayClass x s) :=
  ⟨{x}, by simp, by rw [set_biUnion_singleton], by simp⟩

/-- Classes add over disjoint unions. -/
theorem IsBeamAt.biUnion {τ : Type} (t : Finset τ) {U : τ → Set (edgeShift A)} {v : τ → DimensionModule A}
    (disjoint : (t : Set τ).PairwiseDisjoint U) (h : ∀ i ∈ t, IsBeamAt s (U i) (v i)) :
    IsBeamAt s (⋃ i ∈ t, U i) (∑ i ∈ t, v i) := by
  classical
  choose! ys apart cover sum using h
  have inside {i y} (hi : i ∈ t) (hy : y ∈ ys i) : ray y s ⊆ U i := fun z hz => by
    rw [cover i hi]; exact Set.mem_iUnion₂.2 ⟨y, hy, hz⟩
  refine ⟨t.biUnion ys, fun y hy y' hy' ne => ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hy⟩ := mem_biUnion.1 hy
    obtain ⟨j, hj, hy'⟩ := mem_biUnion.1 hy'
    obtain rfl | ne' := eq_or_ne i j
    · exact apart i hi hy hy' ne
    · exact (disjoint hi hj ne').mono (inside hi hy) (inside hj hy')
  · rw [set_biUnion_biUnion]; exact Set.iUnion₂_congr cover
  · rw [sum_biUnion, sum_congr rfl sum]
    exact fun i hi j hj ne => disjoint_left.2 fun y h h' =>
      Set.disjoint_left.1 (disjoint hi hj ne) (inside hi h (mem_ray_self y s)) (inside hj h' (mem_ray_self y s))

/-- So the class of a set can be found by sorting its points according to the value of any function. -/
theorem IsBeamAt.fibers {τ : Type} [Fintype τ] (f : edgeShift A → τ) {v : τ → DimensionModule A}
    (h : ∀ u, IsBeamAt s {y | y ∈ U ∧ f y = u} (v u)) : IsBeamAt s U (∑ u, v u) :=
  (IsBeamAt.biUnion univ (fun _ _ _ _ ne => Set.disjoint_left.2 fun _ h h' => ne (h.2.symm.trans h'.2))
    fun u _ => h u).congr (by simp) rfl

variable [Fintype ι]

/-- The points that follow a path until time `s` form a ray, or there are none and the generator at its end is 0. -/
theorem isBeamAt_path (p : ℤ → Arc A) (s : ℕ) (path : ∀ i < (s : ℤ) - 1, (p i).2.1 = (p (i + 1)).1) :
    IsBeamAt s {y | ∀ i < (s : ℤ), arcAt y i = p i} (generator A s (p (s - 1)).2.1) := by
  by_cases h : ∃ x : edgeShift A, ∀ i < (s : ℤ), arcAt x i = p i
  · obtain ⟨x, h⟩ := h
    refine (isBeamAt_ray x s).congr (fun y => forall₂_congr fun i hi => ?_) ?_
    · rw [← h i hi, arcAt_eq_iff]
    · rw [← h _ (by omega), rayClass, src_eq_tgt]; rfl
  · refine IsBeamAt.empty.congr (fun y => iff_false_intro fun hy => h ⟨y, hy⟩) ?_
    -- A vertex whose generator is not 0 has a successor of the same kind, so the path could be continued forever.
    by_contra ne
    have step (v : ι) : (∃ s, generator A s v ≠ 0) → ∃ w, A v w ≠ 0 ∧ ∃ s, generator A s w ≠ 0 := fun ⟨s, ne⟩ => by
      obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero (generator_succ A s v ▸ ne)
      exact ⟨w, fun e => hw (by rw [e, zero_smul]), s + 1, fun e => hw (by rw [e, smul_zero])⟩
    obtain ⟨x, hx⟩ := exists_extension step p _ path ⟨s, ne⟩
    exact h ⟨x, fun i hi => hx i (by omega)⟩

/-- The case of a path that follows `x` and then takes one edge `e`. -/
theorem isBeamAt_branch (x : edgeShift A) {t : ℤ} (last : (s : ℤ) = t + 1) (e : Arc A) :
    IsBeamAt s {y | (∀ i < t, y.1 i = x.1 i) ∧ arcAt y t = e}
      (if e.1 = (x.1 t).src then generator A s e.2.1 else 0) := by
  split_ifs with meet
  · refine (isBeamAt_path (fun i => if i = t then e else arcAt x i) s fun i hi => ?_).congr (fun y => ?_) ?_
    · rw [ite_eq_right (by omega)]
      by_cases eq : i + 1 = t
      · rw [ite_eq_left eq, meet, ← eq]; exact (x.2 i).2
      · rw [ite_eq_right eq]; exact (x.2 i).2
    · refine ⟨fun h i hi => ?_, fun h => ⟨fun i hi => ?_, by simpa using h t (by omega)⟩⟩
      · split_ifs with eq
        · exact eq ▸ h.2
        · exact arcAt_eq_iff.2 (h.1 i (by omega))
      · exact arcAt_eq_iff.1 (by simpa [hi.ne] using h i (by omega))
    · rw [ite_eq_left (by omega)]
  · refine IsBeamAt.empty.congr (fun y => iff_false_intro ?_) rfl
    refine fun ⟨past, e⟩ => meet ?_
    rw [← e, src_eq_tgt x, ← past _ (by omega)]; exact src_eq_tgt y t

/-- Splitting every ray by its next edge keeps the class. -/
theorem IsBeamAt.succ (h : IsBeamAt s U v) : IsBeamAt (s + 1) U v := by
  obtain ⟨ys, apart, rfl, rfl⟩ := h
  refine .biUnion ys apart fun x _ => ?_
  rw [rayClass, generator_succ, ← sum_arcs]
  exact .fibers (arcAt · s) (isBeamAt_branch x rfl)

/-- At a given time, a beam determines its class. -/
theorem IsBeamAt.unique (h : IsBeamAt s U v) (h' : IsBeamAt s U v') : v = v' := by
  obtain ⟨ys, apart, rfl, rfl⟩ := h
  obtain ⟨ys', apart', cover, rfl⟩ := h'
  have partner {ys ys' : Finset (edgeShift A)} (e : ⋃ y ∈ ys, ray y s = ⋃ y ∈ ys', ray y s) (y) (hy : y ∈ ys) :
      ∃ y', ∃ _ : y' ∈ ys', y ∈ ray y' s := Set.mem_iUnion₂.1 (e ▸ Set.mem_iUnion₂.2 ⟨y, hy, mem_ray_self y s⟩)
  choose f mem near using partner cover
  refine sum_bij f mem (fun y hy y' hy' e => ?_) (fun y' hy' => ?_)
    fun y hy => congrArg _ (src_eq_of_mem_ray (near y hy))
  · exact apart.elim_set hy hy' _ (mem_ray_symm (near y hy)) (e ▸ mem_ray_symm (near y' hy'))
  · obtain ⟨y, hy, h⟩ := partner cover.symm y' hy'
    exact ⟨y, hy, apart'.elim_set (mem y hy) hy' _ (near y hy) (mem_ray_symm h)⟩

/-- `U` is a beam of class `v`. -/
def HasClass (U : Set (edgeShift A)) (v : DimensionModule A) : Prop := ∃ s, IsBeamAt s U v

theorem HasClass.eventually (h : HasClass U v) : ∀ᶠ s in atTop, IsBeamAt s U v :=
  let ⟨s, h⟩ := h; eventually_atTop.2 ⟨s, Nat.le_induction h fun _ _ => .succ⟩

/-- **The class of a beam is well defined.** -/
theorem HasClass.unique (h : HasClass U v) (h' : HasClass U v') : v = v' :=
  let ⟨_, h, h'⟩ := (h.eventually.and h'.eventually).exists; h.unique h'

theorem HasClass.of_empty (h : ∀ y, y ∉ U) : HasClass U 0 := ⟨0, Set.eq_empty_of_forall_notMem h ▸ .empty⟩

theorem HasClass.fibers {τ : Type} [Fintype τ] (f : edgeShift A → τ) {v : τ → DimensionModule A}
    (h : ∀ u, HasClass {y | y ∈ U ∧ f y = u} (v u)) : HasClass U (∑ u, v u) :=
  (eventually_all.2 fun u => (h u).eventually).exists.imp fun _ => .fibers f

/-! ## Induced isomorphisms -/

variable [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] {φ : ModuleIso A B} {ψ : ModuleIso B C}

theorem induces_iff {h : edgeShift A → edgeShift B} :
    Induces h φ ↔ ∀ x s, HasClass (h '' ray x s) (φ (rayClass x s)) :=
  forall₂_congr fun _ _ => exists_comm

theorem Induces.hasClass {h : edgeShift A ≃ edgeShift B} (induces : Induces h φ) (beam : HasClass U v) :
    HasClass (h '' U) (φ v) := by
  obtain ⟨s, ys, apart, rfl, rfl⟩ := beam
  obtain ⟨s', beams⟩ := ((eventually_all_finset ys).2 fun y _ => (induces_iff.1 induces y s).eventually).exists
  rw [Set.image_iUnion₂, map_sum]
  exact ⟨s', .biUnion ys (fun y hy y' hy' ne => (Set.disjoint_image_iff h.injective).2 (apart hy hy' ne)) beams⟩

theorem Induces.refl : Induces (Equiv.refl (edgeShift A)) (LinearEquiv.refl _ _ : ModuleIso A A) :=
  induces_iff.2 fun x s => ⟨s, show IsBeamAt s (id '' ray x s) _ by rw [Set.image_id]; exact isBeamAt_ray x s⟩

theorem Induces.trans {h : edgeShift A ≃ edgeShift B} {g : edgeShift B ≃ edgeShift C} (first : Induces h φ)
    (second : Induces g ψ) : Induces (h.trans g) (φ.trans ψ) := induces_iff.2 fun x s => by
  have := second.hasClass (induces_iff.1 first x s)
  rwa [Set.image_image] at this

theorem Realizable.trans : Realizable φ → Realizable ψ → Realizable (φ.trans ψ) :=
  fun ⟨h, c, i⟩ ⟨g, c', i'⟩ => ⟨h.trans g, c.trans c', i.trans i'⟩

end ShiftConjugacy
