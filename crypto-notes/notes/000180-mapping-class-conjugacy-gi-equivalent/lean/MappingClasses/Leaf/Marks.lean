import MappingClasses.Leaf.Steady
import MappingClasses.Returns.Chain

/-!
# Marks on the axis

One period of the axis can hold exponentially many returns, because the attracting leaf may spiral for a long time. So
we single out the returns at which a spiral ends, and call their arcs *marks*. On the torus these are the convergents of
a continued fraction, and the other returns are the intermediate fractions. Unless some arc is fixed, the axis is not
one endless spiral. So it has marks. We show that the iterates of any two arcs in a basin find a common one, up to a
power of the class.
-/

noncomputable section

namespace MappingClasses.Leaf

open Equiv

variable {T T' : Triangulation} {p a b r r' s s' z : Cusp} {g φ u v w x y x' y' : Perm Cusp} {i j : ℤ}

/-! ## Consecutive returns -/

theorem finite_returns : (T.returns p r s).Finite := (finite_meets T p r s).sep _

theorem ncard_later_lt (hu : u ∈ T.returns p r s) (hv : v ∈ T.deck) (ne : u ≠ v) (h : Before p s u v) :
    {z ∈ T.returns p r s | Before p s v z}.ncard < {z ∈ T.returns p r s | Before p s u z}.ncard :=
  Set.ncard_lt_ncard ⟨fun _ hz => ⟨hz.1, h.trans hz.2⟩, fun sub => ne (h.antisymm (sub ⟨hu, .refl⟩).2 hu.1 hv)⟩
    (finite_returns.sep _)

/-- A return that is not the last has a next one. -/
theorem exists_consecutive (hu : u ∈ T.returns p r s) (hw : w ∈ T.returns p r s) (ne : u ≠ w) (h : Before p s u w) :
    ∃ v, T.Consecutive p r s u v ∧ Before p s v w := by
  obtain ⟨v, ⟨hv, ne, lo, hi⟩, most⟩ :=
    Set.exists_max_image {v ∈ T.returns p r s | u ≠ v ∧ Before p s u v ∧ Before p s v w}
      (fun v => {z ∈ T.returns p r s | Before p s v z}.ncard) (finite_returns.sep _) ⟨w, hw, ne, h, .refl⟩
  refine ⟨v, ⟨hu, hv, ne, lo, fun z hz lo' hi' => ?_⟩, hi⟩
  by_contra! new
  exact (most z ⟨hz, new.1.symm, lo', hi'.trans hi⟩).not_gt (ncard_later_lt hz hv.1.1 new.2 hi')

theorem consecutive_conj (h : T.Consecutive p r s u v) (hφ : IsLift T T' φ) :
    T'.Consecutive (φ p) (φ r) (φ s) (φ * u * φ⁻¹) (φ * v * φ⁻¹) := by
  refine ⟨hφ.conj_mem_returns.2 h.left, hφ.conj_mem_returns.2 h.right, by simpa using h.ne, hφ.before_conj.2 h.before,
    fun w => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ z, w = φ * z * φ⁻¹ := ⟨φ⁻¹ * w * φ, by simp [mul_assoc]⟩
  simpa only [hφ.conj_mem_returns, hφ.before_conj, mul_left_inj, mul_right_inj] using h.between w

theorem endsSpiral_conj (h : T.EndsSpiral p r s v) (hφ : IsLift T T' φ) :
    T'.EndsSpiral (φ p) (φ r) (φ s) (φ * v * φ⁻¹) :=
  let ⟨_, _, first, second, ne⟩ := h
  ⟨_, _, consecutive_conj first hφ, consecutive_conj second hφ, fun e =>
    ne (by simpa [mul_assoc] using congrArg (φ⁻¹ * · * φ) e)⟩

/-! ## The axis looks the same from all arcs near the two leaves -/

/-- `r` and `s` are simple arcs in the basin of `a`. The first is no earlier than the `i`-th iterate, and the second is
no later than the `j`-th. -/
structure NearLeaves (T : Triangulation) (p : Cusp) (g : Perm Cusp) (a : Cusp) (i j : ℤ) (r s : Cusp) : Prop where
  isArc_left : T.IsArc (p, r)
  isArc_right : T.IsArc (p, s)
  left_mem : r ∈ basin p g a
  right_mem : s ∈ basin p g a
  late : ¬ Ccw p r ((g ^ i) a)
  early : ¬ Ccw p ((g ^ j) a) s

namespace Fixes

variable (hg : Fixes T p g) (up : Ccw p a (g a))
include hg up

theorem nearLeaves (ha : T.IsArc (p, a)) {i' j' : ℤ} (hi : i ≤ i') (hj : j' ≤ j) :
    NearLeaves T p g a i j ((g ^ i') a) ((g ^ j') a) :=
  have mem := hg.zpow_mem_basin (hg.mem_basin_self up.ne₂₃.symm)
  ⟨(hg.zpow _).isArc ha, (hg.zpow _).isArc ha, mem _, mem _, hg.not_ccw_zpow up hi, hg.not_ccw_zpow up hj⟩

theorem mem_returns (near : NearLeaves T p g a i j r s) (hu : OnAxis T p g a i j u) : u ∈ T.returns p r s :=
  hu.mem_returns hg up near.left_mem near.right_mem near.late near.early

/-- A return between two returns on the axis is on the axis. -/
theorem onAxis_of_between (ha : T.IsArc (p, a)) (near : NearLeaves T p g a i j r s) (hu : OnAxis T p g a i j u)
    (hw : OnAxis T p g a i j w) (hv : v ∈ T.returns p r s) (lo : Before p s u v) (hi : Before p s v w) :
    OnAxis T p g a i j v := fun i' j' late early => by
  have near' := hg.nearLeaves up ha late early
  have mixed : NearLeaves T p g a i j ((g ^ i') a) s :=
    ⟨near'.isArc_left, near.isArc_right, near'.left_mem, near.right_mem, near'.late, near.early⟩
  exact ⟨inv_mem_meets.1 ((lo.inv near'.isArc_left near.isArc_right (hg.mem_returns up mixed hu).1
    ⟨hi.mem_meets hv.1.1 (hg.mem_returns up mixed hw).1, hv.2⟩).mem_meets (inv_mem hv.1.1)
      (inv_mem_meets.2 (hu i' j' late early).1)), hv.2⟩

/-- Which returns on the axis are consecutive does not depend on the arcs that stand in for the two leaves. -/
theorem consecutive (ha : T.IsArc (p, a)) (near : NearLeaves T p g a i j r s) (near' : NearLeaves T p g a i j r' s')
    (hu : OnAxis T p g a i j u) (hv : OnAxis T p g a i j v) (h : T.Consecutive p r s u v) :
    T.Consecutive p r' s' u v := by
  have order {r r' s s' : Cusp} {u v : Perm Cusp} (near : NearLeaves T p g a i j r s)
      (near' : NearLeaves T p g a i j r' s') (hu : OnAxis T p g a i j u) (hv : OnAxis T p g a i j v)
      (h : Before p s u v) : Before p s' u v :=
    have mixed : NearLeaves T p g a i j r s' :=
      ⟨near.isArc_left, near'.isArc_right, near.left_mem, near'.right_mem, near.late, near'.early⟩
    (h.inv near.isArc_left near.isArc_right (hg.mem_returns up near hu).1 (hg.mem_returns up near hv)).of_inv
      near.isArc_left near'.isArc_right (hg.mem_returns up mixed hu) (hg.mem_returns up mixed hv).1
  refine ⟨hg.mem_returns up near' hu, hg.mem_returns up near' hv, h.ne, order near near' hu hv h.before,
    fun w mem lo hi => ?_⟩
  have hw := hg.onAxis_of_between up ha near' hu hv mem lo hi
  exact h.between w (hg.mem_returns up near hw) (order near' near hu hw lo) (order near' near hw hv hi)

/-- Between two different steps on the axis, some spiral ends. -/
theorem exists_endsSpiral_between (ha : T.IsArc (p, a)) (near : NearLeaves T p g a i j r s) (hx : OnAxis T p g a i j x)
    (hy' : OnAxis T p g a i j y') (h : T.Consecutive p r s x y) (h' : T.Consecutive p r s x' y') (le : Before p s x x')
    (ne : y * x⁻¹ ≠ y' * x'⁻¹) : ∃ v, ∀ r s, NearLeaves T p g a i j r s → T.EndsSpiral p r s v := by
  induction hN : {z ∈ T.returns p r s | Before p s x z}.ncard using Nat.strongRecOn generalizing x y with
  | _ N ih =>
  have next {x y z : Perm Cusp} (h : T.Consecutive p r s x y) (hz : z ∈ T.returns p r s) (le : Before p s x z)
      (ne : x ≠ z) : Before p s y z :=
    (before_total near.isArc_right h.right.1 hz.1).elim id fun k => (h.between z hz le k).resolve_left ne.symm ▸ .refl
  have le' : Before p s y x' := next h h'.left le <| by
    rintro rfl
    exact ne (by rw [(next h h'.right h'.before h'.ne).antisymm (next h' h.right h.before h.ne) h.right.1 h'.right.1.1])
  obtain ⟨z, k, hi⟩ := exists_consecutive h.right h'.right
    (fun e => h'.ne (h'.before.antisymm (e ▸ le') h'.left.1 h'.right.1.1)) (le'.trans h'.before)
  have hy := hg.onAxis_of_between up ha near hx hy' h.right h.before (le'.trans h'.before)
  have hz := hg.onAxis_of_between up ha near hy hy' k.right k.before hi
  by_cases same : z * y⁻¹ = y * x⁻¹
  · exact ih _ (hN ▸ ncard_later_lt h.left h.right.1.1 h.ne h.before) hy k le' (same ▸ ne) rfl
  · exact ⟨y, fun _ _ near' =>
      ⟨x, z, hg.consecutive up ha near near' hx hy h, hg.consecutive up ha near near' hy hz k, same⟩⟩

/-- **Some spiral on the axis ends,** because a step and its image under `g` can be equal only if `g` fixes an arc. -/
theorem exists_endsSpiral (ha : T.IsArc (p, a)) (free : ∀ z, z ≠ p → g z ≠ z) (hu : OnAxis T p g a i 0 u) :
    ∃ v, ∀ r s, NearLeaves T p g a (i + 2) 0 r s → T.EndsSpiral p r s v := by
  have moved {v : Perm Cusp} (ne : v p ≠ p) : v ≠ shift g 1 v := fun e =>
    free _ ne (by rw [← zpow_one g, ← hg.shift_base, ← e])
  have near := hg.nearLeaves up ha (le_refl (i + 1)) (le_refl 0)
  -- Between `u` and its image there is a step on the axis.
  obtain ⟨x, y, hx, hy, h⟩ : ∃ x y, OnAxis T p g a (i + 1) 0 x ∧ OnAxis T p g a (i + 1) 0 y ∧
      T.Consecutive p ((g ^ (i + 1)) a) ((g ^ (0 : ℤ)) a) x y := by
    have key {x w : Perm Cusp} (hx : OnAxis T p g a (i + 1) 0 x) (hw : OnAxis T p g a (i + 1) 0 w) (ne : x ≠ w) le :=
      (exists_consecutive (hg.mem_returns up near hx) (hg.mem_returns up near hw) ne le).imp fun y h =>
        And.intro hx (And.intro (hg.onAxis_of_between up ha near hx hw h.1.right h.1.before h.2) h.1)
    have h₀ : OnAxis T p g a (i + 1) 0 u := hu.mono (by omega) le_rfl
    have h₁ : OnAxis T p g a (i + 1) 0 (shift g 1 u) := (hu.shift hg 1).mono (by omega) (by omega)
    have ne : u ≠ shift g 1 u := moved (by by_picture [(hg.mem_returns up near h₀).1.2])
    obtain le | le := before_total near.isArc_right (hg.mem_returns up near h₀).1 (hg.mem_returns up near h₁).1
    exacts [⟨_, key h₀ h₁ ne le⟩, ⟨_, key h₁ h₀ ne.symm le⟩]
  -- This step differs from its own image, so a spiral ends between the two.
  have ne : y * x⁻¹ ≠ shift g 1 y * (shift g 1 x)⁻¹ := by
    rw [show shift g 1 y * (shift g 1 x)⁻¹ = shift g 1 (y * x⁻¹) by simp [shift, mul_assoc]]
    exact moved fun e => h.ne (inv_injective (eq_of_mem_meets near.isArc_right (inv_mem_meets.2 h.left.1)
      (inv_mem_meets.2 h.right.1) (Perm.eq_inv_iff_eq.2 e)))
  have image := consecutive_conj h (hg.zpow 1).isLift
  rw [(hg.zpow 1).apply_eq, zpow_apply_zpow, zpow_apply_zpow] at image
  have first := hg.consecutive up ha near (hg.nearLeaves (i' := i + 2) up ha (by omega) le_rfl) hx hy h
  have second := hg.consecutive up ha (hg.nearLeaves up ha le_rfl le_rfl)
    (hg.nearLeaves (i' := i + 2) (j' := 0) up ha (by omega) (by omega)) (hx.shift hg 1) (hy.shift hg 1) image
  replace near := hg.nearLeaves up ha (le_refl (i + 2)) (le_refl 0)
  obtain le | le := before_total near.isArc_right first.left.1 second.left.1
  · exact hg.exists_endsSpiral_between up ha near (hx.mono (by omega) le_rfl)
      ((hy.shift hg 1).mono (by omega) (by omega)) first second le ne
  · exact hg.exists_endsSpiral_between up ha near ((hx.shift hg 1).mono (by omega) (by omega))
      (hy.mono (by omega) le_rfl) second first le ne.symm

end Fixes

/-! ## Marks -/

/-- `z` is a mark of the arc `a`. That is, a late iterate of `a` under `g` or its inverse has a spiral of returns to `a`
that ends with the arc `z`. -/
def IsMark (T : Triangulation) (p : Cusp) (g : Perm Cusp) (a z : Cusp) : Prop :=
  ∃ h ∈ [g, g⁻¹], ∃ v, T.EndsSpiral p ((h ^ (iterations T.size + 3 : ℤ)) a) a v ∧ v p = z

theorem IsMark.of_inv (h : IsMark T p g⁻¹ a z) : IsMark T p g a z :=
  h.imp fun _ => And.imp_left fun mem => by simpa [or_comm] using mem

theorem IsMark.isArc (h : IsMark T p g a z) : T.IsArc (p, z) :=
  let ⟨_, _, _, ⟨_, _, first, _⟩, e⟩ := h
  e ▸ first.right.2

/-- Marks do not depend on the coordinates. -/
theorem IsMark.conj (h : IsMark T p g a z) (hφ : IsLift T T' φ) (size : T.size = T'.size) :
    IsMark T' (φ p) (φ * g * φ⁻¹) (φ a) (φ z) := by
  obtain ⟨h, mem, v, ends, rfl⟩ := h
  exact ⟨φ * h * φ⁻¹, by simpa [mul_assoc] using mem, φ * v * φ⁻¹,
    by simpa [conj_zpow, size] using endsSpiral_conj ends hφ, by simp⟩

/-- **Two arcs in one basin have a mark in common,** up to a power of `g`. It lies on the axis. -/
theorem Steady.exists_common_mark (hg : Steady T p g) (free : ∀ z, z ≠ p → g z ≠ z) (ha : T.IsArc (p, a))
    (up : Ccw p a (g a)) (hb : T.IsArc (p, b)) (mem : b ∈ basin p g a) :
    ∃ v, OnAxis T p g a (iterations T.size + 2) 0 v ∧ IsMark T p g a (v p) ∧
      ∃ t : ℤ, IsMark T p g b ((g ^ t) (v p)) := by
  obtain ⟨u, hu⟩ := hg.exists_onAxis ha up (hg.slow ha.ne _)
  obtain ⟨v, ends⟩ := hg.exists_endsSpiral up ha free hu
  obtain ⟨k, lo, hi⟩ := hg.exists_floor up mem
  refine ⟨v, fun i j late early => ?_, ⟨g, by simp, v, ?_, rfl⟩,
    k + 1, g, by simp, shift g (k + 1) v, ?_, hg.shift_base⟩
  · obtain ⟨_, _, first, -⟩ := ends _ _ (hg.nearLeaves up ha late early)
    exact first.right
  · simpa using ends _ _ (hg.nearLeaves (i' := iterations T.size + 3) up ha (by omega) le_rfl)
  have power := hg.toFixes.zpow
  have := endsSpiral_conj (ends ((g ^ (iterations T.size + 3 - (k + 1))) b) ((g ^ (-(k + 1))) b)
    ⟨(power _).isArc hb, (power _).isArc hb, hg.zpow_mem_basin mem _, hg.zpow_mem_basin mem _, ?_, ?_⟩)
    (power (k + 1)).isLift
  · rwa [(power _).apply_eq, zpow_apply_zpow, zpow_apply_zpow, add_sub_cancel, add_neg_cancel, zpow_zero] at this
  · rwa [← (power (iterations T.size + 3 - (k + 1))).ccw_iff, zpow_apply_zpow,
      show (iterations T.size + 3 - (k + 1) + k : ℤ) = iterations T.size + 2 by omega] at lo
  · rw [← (power (-(k + 1))).ccw_iff, zpow_apply_zpow, neg_add_cancel] at hi
    exact hi.asymm

end MappingClasses.Leaf
