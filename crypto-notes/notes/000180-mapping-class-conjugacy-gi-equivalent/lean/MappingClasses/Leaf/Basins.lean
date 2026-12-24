import MappingClasses.Returns.Crossings
import MappingClasses.Cover.Lifts
import MappingClasses.Arcs.Basic

/-!
# Basins

Let a lift `g` fix the cusp `p`. Each other cusp `a` is the end of an arc from `p`, which we also call `a`. These arcs
form a line, on which `Ccw p x y` says that `x` is *below* `y`, and `T.loop p` moves everything up by one full turn.
Since `g` preserves this order, the iterates of an arc keep moving up, or keep moving down, unless it is fixed. The arcs
that lie between two iterates of `a` form the *basin* of `a`.

We call the limits of the forward and the backward iterates the *attracting leaf* and the *repelling leaf*. For a
pseudo-Anosov map that fixes its prongs at the puncture, they are adjacent prongs of the two foliations. These limits
occur only in comments. The statements speak of the iterates that approach them.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T T' : Triangulation} {p a b r s x y z : Cusp} {g h u φ : Perm Cusp} {i j : ℤ}

/-! ## Lifts that fix a cusp -/

/-- `g` is a lift of a class of `T`, and fixes the cusp `p`. -/
structure Fixes (T : Triangulation) (p : Cusp) (g : Perm Cusp) : Prop where
  isLift : IsLift T T g
  apply_eq : g p = p

theorem zpow_apply_zpow (g : Perm Cusp) (i j : ℤ) (a : Cusp) : (g ^ i) ((g ^ j) a) = (g ^ (i + j)) a := by
  rw [zpow_add, Perm.mul_apply]

theorem apply_zpow (g : Perm Cusp) (i : ℤ) (a : Cusp) : g ((g ^ i) a) = (g ^ (i + 1)) a := by
  rw [add_comm, ← zpow_apply_zpow, zpow_one]

theorem zpow_apply (g : Perm Cusp) (i : ℤ) (a : Cusp) : (g ^ i) (g a) = (g ^ (i + 1)) a := by
  rw [← zpow_apply_zpow, zpow_one]

theorem inv_fixed_iff : g⁻¹ a = a ↔ g a = a := Perm.inv_eq_iff_eq.trans eq_comm

/-- The image of the crossing `u` under the `i`-th power of `g`. -/
def shift (g : Perm Cusp) (i : ℤ) (u : Perm Cusp) : Perm Cusp := g ^ i * u * (g ^ i)⁻¹

@[simp] theorem shift_zero : shift g 0 u = u := by simp [shift]

theorem shift_shift : shift g i (shift g j u) = shift g (i + j) u := by simp [shift, zpow_add, mul_assoc]

theorem shift_inv : shift g i u⁻¹ = (shift g i u)⁻¹ := by simp [shift, mul_assoc]

theorem shift_apply : shift g i u ((g ^ i) x) = (g ^ i) (u x) := by simp [shift]

namespace Fixes

theorem loop (T : Triangulation) (p : Cusp) : Fixes T p (T.loop p) := ⟨.of_mem (T.loop_mem p), T.loop_apply_self p⟩

variable (hg : Fixes T p g)
include hg

theorem zpow (i : ℤ) : Fixes T p (g ^ i) := ⟨hg.isLift.zpow i, Perm.zpow_apply_eq_self_of_apply_eq_self hg.apply_eq i⟩

theorem inv : Fixes T p g⁻¹ := ⟨hg.isLift.inv, inv_fixed_iff.2 hg.apply_eq⟩

theorem mul (hh : Fixes T p h) : Fixes T p (g * h) :=
  ⟨hg.isLift.mul hh.isLift, by rw [Perm.mul_apply, hh.apply_eq, hg.apply_eq]⟩

theorem ccw_iff : Ccw p (g x) (g y) ↔ Ccw p x y := by rw [← hg.isLift.ccw_iff (x := p) (y := x), hg.apply_eq]

theorem apply_ne (ne : x ≠ p) : g x ≠ p := fun e => ne (g.injective (e.trans hg.apply_eq.symm))

theorem isArc (ha : T.IsArc (p, a)) : T.IsArc (p, g a) := by
  simpa only [smul_chord, hg.apply_eq] using ha.map hg.isLift

theorem commute_loop : Commute g (T.loop p) := by
  have := hg.isLift.loop_apply p
  rw [hg.apply_eq] at this
  exact (eq_mul_inv_iff_mul_eq.1 this).symm

theorem zpow_loop_comm (i j : ℤ) (x : Cusp) : (g ^ i) ((T.loop p ^ j) x) = (T.loop p ^ j) ((g ^ i) x) := by
  rw [← Perm.mul_apply, ((hg.zpow i).commute_loop.zpow_right j).eq, Perm.mul_apply]

theorem shift_base : shift g i u p = (g ^ i) (u p) := by rw [← shift_apply, (hg.zpow i).apply_eq]

theorem shift_inv_base : (shift g i u)⁻¹ p = (g ^ i) (u⁻¹ p) := by rw [← shift_inv, hg.shift_base]

theorem shift_mem (hu : u ∈ T.deck) (i : ℤ) : shift g i u ∈ T.deck := (hg.zpow i).isLift.conj_mem hu

theorem shift_mem_meets (hu : u ∈ T.meets p r s) (i : ℤ) : shift g i u ∈ T.meets p ((g ^ i) r) ((g ^ i) s) := by
  simpa only [shift, (hg.zpow i).apply_eq] using (hg.zpow i).isLift.conj_mem_meets.2 hu

theorem shift_mem_returns (hu : u ∈ T.returns p r s) (i : ℤ) : shift g i u ∈ T.returns p ((g ^ i) r) ((g ^ i) s) := by
  simpa only [shift, (hg.zpow i).apply_eq] using (hg.zpow i).isLift.conj_mem_returns.2 hu

theorem rises_shift (hu : Rises p r s u) (i : ℤ) : Rises p ((g ^ i) r) ((g ^ i) s) (shift g i u) := by
  simpa only [shift, (hg.zpow i).apply_eq] using (hg.zpow i).isLift.rises_conj.2 hu

/-- A cusp that moves up keeps moving up. -/
theorem ccw_zpow_iff (up : Ccw p a (g a)) : Ccw p ((g ^ i) a) ((g ^ j) a) ↔ i < j := by
  have step (i : ℤ) : Ccw p ((g ^ i) a) ((g ^ (i + 1)) a) := zpow_apply g i a ▸ (hg.zpow i).ccw_iff.2 up
  have : IsTrans Cusp (Ccw p) := ⟨fun _ _ _ => Ccw.trans⟩
  have lt := Int.rel_of_forall_rel_succ_of_lt (Ccw p) (f := fun i => (g ^ i) a) step
  refine ⟨fun h => ?_, (lt ·)⟩
  obtain k | rfl | k := lt_trichotomy i j
  exacts [k, absurd h not_ccw_self_right, absurd h (lt k).asymm]

theorem not_ccw_zpow (up : Ccw p a (g a)) (le : i ≤ j) : ¬ Ccw p ((g ^ j) a) ((g ^ i) a) :=
  fun h => le.not_gt ((hg.ccw_zpow_iff up).1 h)

/-- A cusp that is not fixed is moved up by `g` or by its inverse. -/
theorem up_or_up (moved : g a ≠ a) : Ccw p a (g a) ∨ Ccw p a (g⁻¹ a) := by
  have ne : a ≠ p := fun e => moved (e ▸ hg.apply_eq)
  refine (ccw_trichotomy ne (hg.apply_ne ne)).imp_right fun h => hg.ccw_iff.1 ?_
  simpa using h.resolve_left moved.symm

/-- A cusp that returns to itself is fixed. -/
theorem fixed_of_zpow_eq (e : (g ^ i) a = (g ^ j) a) (ne : i ≠ j) : g a = a := by
  have key {g : Perm Cusp} {i j : ℤ} (hg : Fixes T p g) (up : Ccw p a (g a)) (e : (g ^ i) a = (g ^ j) a) : j ≤ i :=
    not_lt.1 fun h => ((hg.ccw_zpow_iff up).2 h).ne₂₃ e
  by_contra moved
  obtain up | up := hg.up_or_up moved
  · exact ne (le_antisymm (key hg up e.symm) (key hg up e))
  · have e' : (g⁻¹ ^ (-i)) a = (g⁻¹ ^ (-j)) a := by simpa only [inv_zpow', neg_neg] using e
    exact ne (neg_injective (le_antisymm (key hg.inv up e'.symm) (key hg.inv up e')))

/-- A cusp with a finite orbit is fixed. -/
theorem fixed_of_finite {K : Set Cusp} (hK : K.Finite) (h : ∀ n : ℕ, (g ^ (n : ℤ)) a ∈ K) : g a = a :=
  let ⟨_, _, lt, e⟩ := hK.exists_lt_map_eq_of_forall_mem h
  hg.fixed_of_zpow_eq e (by omega)

/-- If all the images of a crossing are crossings of the same two arcs, then its arc is fixed. -/
theorem fixed_of_shift_mem (h : ∀ n : ℕ, shift g n u ∈ T.meets p r s) : g (u p) = u p :=
  hg.fixed_of_finite ((finite_meets T p r s).image fun v => v p) fun n => ⟨_, h n, hg.shift_base⟩

end Fixes

/-! ## Basins -/

/-- The cusps that lie between two iterates of `a`. -/
def basin (p : Cusp) (g : Perm Cusp) (a : Cusp) : Set Cusp :=
  {x | ∃ i j : ℤ, Ccw p ((g ^ i) a) x ∧ Ccw p x ((g ^ j) a)}

/-- `x` lies above all the iterates of `a`. -/
def Above (p : Cusp) (g : Perm Cusp) (a x : Cusp) : Prop := ∀ i : ℤ, Ccw p ((g ^ i) a) x

/-- The basin of `b` begins where that of `a` ends. -/
structure Adjacent (p : Cusp) (g : Perm Cusp) (a b : Cusp) : Prop where
  above : Above p g a b
  tendsto : ∀ x, Above p g a x → ∃ t : ℤ, Ccw p ((g ^ t) b) x

theorem basin_inv : basin p g⁻¹ a = basin p g a := Set.ext fun _ =>
  ⟨fun ⟨i, j, h⟩ => ⟨-i, -j, by simpa only [inv_zpow'] using h⟩,
    fun ⟨i, j, h⟩ => ⟨-i, -j, by simpa only [inv_zpow', neg_neg] using h⟩⟩

theorem Above.of_inv (h : Above p g⁻¹ a x) : Above p g a x := fun i => by simpa only [inv_zpow', neg_neg] using h (-i)

theorem Adjacent.of_inv (h : Adjacent p g⁻¹ a b) : Adjacent p g a b :=
  ⟨h.above.of_inv, fun x hx =>
    let ⟨t, ht⟩ := h.tendsto x (.of_inv (by rwa [inv_inv]))
    ⟨-t, by rwa [inv_zpow'] at ht⟩⟩

theorem Above.ccw (h : Above p g a x) : Ccw p a x := by simpa using h 0

theorem mem_basin_conj (hφ : PreservesOrder φ) (h : x ∈ basin p g a) : φ x ∈ basin (φ p) (φ * g * φ⁻¹) (φ a) :=
  let ⟨i, j, hi, hj⟩ := h
  ⟨i, j, by simpa [conj_zpow] using hφ hi, by simpa [conj_zpow] using hφ hj⟩

namespace Fixes

variable (hg : Fixes T p g)
include hg

theorem mem_basin_self (moved : g a ≠ a) : a ∈ basin p g a := by
  have key {g : Perm Cusp} (hg : Fixes T p g) (up : Ccw p a (g a)) : a ∈ basin p g a :=
    ⟨-1, 1, by simpa using (hg.ccw_zpow_iff (i := -1) (j := 0) up).2 (by omega), by simpa⟩
  exact (hg.up_or_up moved).elim (key hg) fun up => basin_inv ▸ key hg.inv up

theorem zpow_mem_basin (hx : x ∈ basin p g a) (t : ℤ) : (g ^ t) x ∈ basin p g a :=
  let ⟨i, j, h⟩ := hx
  ⟨t + i, t + j, by simpa only [← zpow_apply_zpow, (hg.zpow t).ccw_iff] using h⟩

theorem loop_mem_basin (hx : x ∈ basin p g a) (k : ℤ) : (T.loop p ^ k) x ∈ basin p g ((T.loop p ^ k) a) :=
  let ⟨i, j, h⟩ := hx
  ⟨i, j, by simpa only [hg.zpow_loop_comm, ((loop T p).zpow k).ccw_iff] using h⟩

/-- Each cusp of the basin lies between two consecutive iterates. -/
theorem exists_floor (up : Ccw p a (g a)) (hx : x ∈ basin p g a) :
    ∃ i : ℤ, ¬ Ccw p x ((g ^ i) a) ∧ Ccw p x ((g ^ (i + 1)) a) := by
  obtain ⟨i, j, hi, hj⟩ := hx
  obtain ⟨k, above, least⟩ := Int.exists_least_of_bdd (P := fun k => Ccw p x ((g ^ k) a))
    ⟨i, fun k hk => ((hg.ccw_zpow_iff up).1 (hi.trans hk)).le⟩ ⟨j, hj⟩
  exact ⟨k - 1, mt (least _) (by omega), by rwa [sub_add_cancel]⟩

/-- All the cusps of a basin move in the same direction. -/
theorem up_of_mem_basin (up : Ccw p a (g a)) (hx : x ∈ basin p g a) : Ccw p x (g x) := by
  obtain ⟨i, lo, hi⟩ := hg.exists_floor up hx
  rw [← hg.ccw_iff, apply_zpow] at lo
  by_picture [hi, lo, hg.apply_ne hi.ne₁₂.symm]

theorem moved_of_mem_basin (hx : x ∈ basin p g a) : g x ≠ x := by
  have moved : g a ≠ a := fun e => by
    obtain ⟨i, j, hi, hj⟩ := hx
    rw [Perm.zpow_apply_eq_self_of_apply_eq_self e] at hi hj
    exact hi.asymm hj
  obtain up | up := hg.up_or_up moved
  · exact (hg.up_of_mem_basin up hx).ne₂₃.symm
  · exact mt inv_fixed_iff.2 (hg.inv.up_of_mem_basin up (basin_inv ▸ hx)).ne₂₃.symm

/-- A cusp that does not move up lies on the same side of all the iterates of one that does. -/
theorem ccw_zpow_of_not_up (up : Ccw p a (g a)) (h : ¬ Ccw p x (g x)) :
    (Ccw p ((g ^ i) a) x → Above p g a x) ∧ (Ccw p x ((g ^ i) a) → ∀ j : ℤ, Ccw p x ((g ^ j) a)) := by
  have outside (i j : ℤ) (hi : Ccw p ((g ^ i) a) x) : ¬ Ccw p x ((g ^ j) a) :=
    fun hj => h (hg.up_of_mem_basin up ⟨i, j, hi, hj⟩)
  refine ⟨fun hi j => ?_, fun hi j => ?_⟩
  · by_picture [(hg.ccw_zpow_iff up).2 (lt_add_one j), outside i (j + 1) hi, hi.ne₁₃]
  · by_picture [(hg.ccw_zpow_iff up).2 (sub_one_lt j), outside (j - 1) i, hi]

theorem above_zpow (h : Above p g a x) (t : ℤ) : Above p g a ((g ^ t) x) := fun i => by
  simpa only [zpow_apply_zpow, add_sub_cancel] using (hg.zpow t).ccw_iff.2 (h (i - t))

/-- A simple arc cannot spiral around a puncture, so the basin of a simple arc does not end at a cusp. -/
theorem exists_above_below (ha : T.IsArc (p, a)) (up : Ccw p a (g a)) (h : Above p g a x) :
    ∃ y, Above p g a y ∧ Ccw p y x := by
  have turn := T.ccw_loop h.ccw.ne₁₃
  refine ⟨T.loop x p, fun i => ?_, turn.rotate⟩
  have simple := ((hg.zpow (i + 1)).isArc ha).apart _ (T.loop_mem x)
  dsimp only at simple
  by_picture [(hg.ccw_zpow_iff up).2 (lt_add_one i), h (i + 1), turn, T.ccw_loop (h (i + 1)).ne₂₃, simple]

/-- No cusp lies between two adjacent basins. -/
theorem mem_basin_of_adjacent (h : Adjacent p g a b) (moved : g a ≠ a) (lo : Ccw p a x) (hi : ¬ Ccw p b x) :
    x ∈ basin p g a ∨ x ∈ basin p g b := by
  have self := hg.mem_basin_self moved
  refine or_iff_not_imp_left.2 fun outside => ?_
  obtain ⟨t, ht⟩ := h.tendsto x fun k => by
    obtain ⟨i, -, hi, -⟩ := id self
    obtain ⟨-, j, -, hj⟩ := hg.zpow_mem_basin self k
    have : ¬ Ccw p x ((g ^ j) a) := fun hx => outside ⟨i, j, hi.trans lo, hx⟩
    by_picture [hj, this, lo.ne₁₃]
  have back := (hg.zpow (-t)).ccw_iff.2 (by by_picture [ht, hi, h.above.ccw.ne₁₃] : Ccw p ((g ^ t) b) b)
  rw [zpow_apply_zpow, neg_add_cancel, zpow_zero, Perm.one_apply] at back
  exact ⟨t, -t, ht, by by_picture [back, hi, lo.ne₁₃]⟩

end Fixes

end MappingClasses.Leaf
