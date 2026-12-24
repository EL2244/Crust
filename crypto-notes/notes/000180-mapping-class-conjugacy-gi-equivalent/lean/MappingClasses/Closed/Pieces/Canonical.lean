import MappingClasses.Closed.Pieces.Systems
import MappingClasses.Closed.Pushing.Bridge
import MappingClasses.Curves.Orbits
import MappingClasses.Pieces.Canonical

/-!
# The canonical reduction system of a closed class

Put the puncture on a curve with a finite orbit, and lift a power of the class so that it fixes the resulting arc. Apart
from that curve, the canonical system of the lift is a preimage of the canonical system of the class. This is the last
paragraph of the proof of Theorem 4.1(a).

The paper compares first-return maps. We use instead that any two curves with finite orbits are fixed by a common lift
of some power, because they cross only finitely often. So we need no Nielsen–Thurston theory of closed surfaces, and
obtain from the punctured case that a reducible class of infinite order has a canonical curve.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T T' : Triangulation} {β γ δ φ ψ f f' : Perm Cusp} {a : Chord} {R : Set (Perm Cusp)} {g p : Perm T.Circle}
  {x y : T.Circle} {n : ℕ}

/-- The walls over the canonical reduction system of the class that `f` induces on the closed surface. -/
def closedCrs (T : Triangulation) (f : Perm Cusp) : Set T.Circle :=
  {x | T.ClosedFiniteOrbit f x ∧ ∀ y, T.ClosedFiniteOrbit f y → ¬ x.Transverse y}

/-- On the closed surface, `φ` is a positive power of `f`. -/
structure IsClosedPower (T : Triangulation) (φ f : Perm Cusp) : Prop where
  isLift : IsLift T T φ
  act_eq : ∃ n : ℕ, 0 < n ∧ ∃ p ∈ T.pi, T.act φ = p * T.act f ^ n

/-- A curve with a finite orbit that lies in a piece of an invariant system is canonical, unless another such curve of
that piece crosses it. -/
theorem HasFiniteOrbit.mem_crs_of_piece (h : T.HasFiniteOrbit f γ) (hf : IsLift T T f) (hR : T.IsCurveSystem R)
    (invariant : Preserves f R) (new : γ ∉ R) (apart : ∀ β ∈ R, ¬ Crosses β γ)
    (alone : ∀ δ, T.HasFiniteOrbit f δ → (∀ β ∈ R, ¬ Crosses β δ) → ¬ Crosses γ δ) : γ ∈ T.crs f := by
  by_contra notMem
  have crs := isReduction_crs hf
  have hS := crs.system.union hR fun _ hα _ hβ => hα.2 _ (hR.hasFiniteOrbit hf invariant hβ)
  have keeps : Preserves f (T.crs f ∪ R) := fun β => or_congr (crs.preserves β) (invariant β)
  obtain ⟨Y, c, β, piece, hβ, i⟩ := hS.exists_piece_curve h.1 (not_or.2 ⟨notMem, new⟩)
    fun δ hδ cross => hδ.elim (fun k => k.2 γ h cross.symm) fun k => apart δ k cross.symm
  obtain ⟨u, hu⟩ := piece.exists_isReturnMap hf keeps
  have periodic := (((isReduction_iff hf hS keeps).2 fun _ => .inl).types Y c u piece hu).resolve_right
    fun pA => pA.2 β ((piece.hasFiniteOrbit_iff hf hu h.1.mem i hβ).2 h)
  obtain ⟨α, hα, cross⟩ := hβ.exists_crosses
  have mem := piece.embed_mem hα.mem
  have j := piece.induces_embed hα.mem
  exact alone _ ((piece.hasFiniteOrbit_iff hf hu mem j hα).1 (periodic.hasFiniteOrbit hα))
    (fun δ hδ k => piece.not_crosses mem j (.inr hδ) k.symm)
    ((piece.crosses_iff h.1.mem mem i j hβ.apply_ne hα.apply_ne).2 cross)

variable [T.IsClosed]

/-! ## Finite orbits -/

/-- If two lifts differ by a push, then so do their powers. -/
theorem exists_pi_mul_pow (hg : g ∈ T.mod) (hp : p ∈ T.pi) : ∀ n : ℕ, ∃ q ∈ T.pi, (p * g) ^ n = q * g ^ n
  | 0 => ⟨1, one_mem _, by simp⟩
  | n + 1 =>
    let ⟨q, hq, eq⟩ := exists_pi_mul_pow hg hp n
    ⟨_, mul_mem hq (conj_mem_pi (pow_mem hg n) hp), by rw [pow_succ, eq]; group⟩

namespace ClosedFiniteOrbit

theorem of_sameCurve (h : T.ClosedFiniteOrbit f x) (hf : IsLift T T f) (same : x.SameCurve y) :
    T.ClosedFiniteOrbit f y :=
  h.of_mem_walls hf same.mem_walls

theorem rev (h : T.ClosedFiniteOrbit f x) (hf : IsLift T T f) : T.ClosedFiniteOrbit f x.rev :=
  h.of_mem_walls hf (Circle.rev_mem_walls x.self_mem_walls)

theorem act (h : T.ClosedFiniteOrbit f x) (hf : IsLift T T f) (k : ℤ) : T.ClosedFiniteOrbit f ((T.act f ^ k) x) := by
  obtain ⟨n, pos, (back : x.SameCurve _)⟩ := h
  refine ⟨n, pos, ?_⟩
  rw [← Perm.mul_apply, show T.act f ^ n * T.act f ^ k = T.act f ^ k * T.act f ^ n by group]
  exact back.apply (zpow_mem (act_mem_mod hf) k)

/-- The puncture can be put on a curve with a finite orbit: some lift of a power fixes the arc `x`. -/
theorem exists_fixes (h : T.ClosedFiniteOrbit f x) (hf : IsLift T T f) : ∃ φ, T.IsClosedPower φ f ∧ T.act φ x = x := by
  obtain ⟨n, pos, p, hp, eq⟩ := h
  obtain ⟨φ, hφ, -, e⟩ := mem_mod_iff.1 (mul_mem (pi_le_mod (inv_mem hp)) (pow_mem (act_mem_mod hf) n))
  exact ⟨φ, ⟨hφ, n, pos, _, inv_mem hp, e⟩, by simp [e, eq]⟩

end ClosedFiniteOrbit

namespace IsClosedPower

omit [T.IsClosed] in
theorem refl (hf : IsLift T T f) : T.IsClosedPower f f := ⟨hf, 1, Nat.one_pos, 1, one_mem _, by simp⟩

theorem closedFiniteOrbit_iff (h : T.IsClosedPower φ f) (hf : IsLift T T f) :
    T.ClosedFiniteOrbit φ x ↔ T.ClosedFiniteOrbit f x := by
  obtain ⟨n, pos, p, hp, eq⟩ := h.act_eq
  have same (k : ℕ) : ((T.act f ^ (n * k)) x).SameCurve ((T.act φ ^ k) x) := by
    obtain ⟨q, hq, e⟩ := exists_pi_mul_pow (pow_mem (act_mem_mod hf) n) hp k
    exact ⟨q, hq, by rw [eq, e, pow_mul]; rfl⟩
  refine ⟨fun ⟨k, hk, (back : x.SameCurve _)⟩ => ⟨n * k, Nat.mul_pos pos hk, back.trans (same k).symm⟩,
    fun ⟨k, hk, (back : x.SameCurve _)⟩ => ⟨k, hk, Circle.SameCurve.trans ?_ (same k)⟩⟩
  rw [mul_comm, pow_mul]
  exact back.pow (pow_mem (act_mem_mod hf) k) n

theorem closedCrs_eq (h : T.IsClosedPower φ f) (hf : IsLift T T f) : T.closedCrs φ = T.closedCrs f := by
  simp only [closedCrs, h.closedFiniteOrbit_iff hf]

theorem closedPeriodic (h : T.IsClosedPower φ f) (hf : IsLift T T f) (periodic : T.ClosedPeriodic φ) :
    T.ClosedPeriodic f := by
  obtain ⟨n, pos, p, hp, eq⟩ := h.act_eq
  obtain ⟨k, hk, mem⟩ := periodic
  obtain ⟨q, hq, e⟩ := exists_pi_mul_pow (pow_mem (act_mem_mod hf) n) hp k
  rw [eq, e, ← pow_mul] at mem
  exact ⟨n * k, Nat.mul_pos pos hk, by simpa using mul_mem (inv_mem hq) mem⟩

theorem not_isPeriodic (h : T.IsClosedPower φ f) (hf : IsLift T T f) (infinite : ¬ T.ClosedPeriodic f) :
    ¬ T.IsPeriodic φ := fun ⟨n, pos, mem⟩ =>
  infinite (h.closedPeriodic hf ⟨n, pos, by rw [← act_pow h.isLift, act_of_mem mem]; exact one_mem _⟩)

end IsClosedPower

/-- The canonical curves form a curve system. -/
theorem isWallSystem_closedCrs (hf : IsLift T T f) : T.IsWallSystem (T.closedCrs f) where
  rev_mem x h := ⟨h.1.rev hf, fun y hy cross => h.2 y hy (by simpa [Circle.Transverse] using Linked.swap_left cross)⟩
  apply_mem x h p hp := ⟨h.1.of_sameCurve hf ⟨p, hp, rfl⟩, fun _ hy cross =>
    let ⟨w, same, cross⟩ := cross.exists_of_mem_walls (Circle.SameCurve.symm ⟨p, hp, rfl⟩).mem_walls
    h.2 w (hy.of_sameCurve hf same) cross⟩
  not_transverse _ h y hy := h.2 y hy.1

/-- The canonical system is invariant. -/
theorem act_mem_closedCrs (hf : IsLift T T f) (x : T.Circle) : T.act f x ∈ T.closedCrs f ↔ x ∈ T.closedCrs f := by
  have key {x} (h : x ∈ T.closedCrs f) (k : ℤ) : (T.act f ^ k) x ∈ T.closedCrs f :=
    ⟨h.1.act hf k, fun y hy cross => h.2 _ (hy.act hf (-k))
      ((Circle.transverse_apply_apply (zpow_mem (act_mem_mod hf) k)).1 (by simpa using cross))⟩
  exact ⟨fun h => by simpa using key h (-1), fun h => by simpa using key h 1⟩

/-- A canonical curve returns, with its direction, within `T.size` steps. -/
theorem exists_period_of_mem_closedCrs (hf : IsLift T T f) (hx : x ∈ T.closedCrs f) :
    ∃ n, 0 < n ∧ n ≤ T.size ∧ x.SameCurve ((T.act f ^ n) x) :=
  (isWallSystem_closedCrs hf).exists_period (act_mem_mod hf) (fun x => (act_mem_closedCrs hf x).2) hx

theorem SameCurve.axis_pow (same : T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹)) (hγ : T.IsCurve γ) (hf : IsLift T T f) :
    (T.axis γ).SameCurve ((T.act f ^ n) (T.axis γ)) :=
  act_pow hf n ▸ (same.axis hγ).trans (hγ.sameCurve_act_axis (hf.pow n)).symm

/-- A finite orbit stays finite when the puncture is filled in. -/
theorem HasFiniteOrbit.closedFiniteOrbit (h : T.HasFiniteOrbit f γ) (hf : IsLift T T f) :
    T.ClosedFiniteOrbit f (T.axis γ) :=
  let ⟨hγ, n, pos, same⟩ := h
  ⟨n, pos, same.axis_pow hγ hf⟩

/-- A canonical curve of the punctured surface stays disjoint from the curves that have a finite orbit there. -/
private theorem not_transverse_of_mem_crs (hf : IsLift T T f) (hγ : γ ∈ T.crs f) (hδ : T.HasFiniteOrbit f δ)
    (hy : (T.axis δ).SameCurve y) : ¬ (T.axis γ).Transverse y := fun cross => by
  obtain ⟨α, same, rfl⟩ := hδ.1.exists_axis_eq hy
  obtain ⟨β, same', cross⟩ := hγ.1.1.exists_crosses_of_transverse (same.isCurve hδ.1) cross
  exact hγ.2 β (hδ.of_sameCurve hf (same.trans same')) cross

/-! ## A lift that fixes an arc -/

namespace IsArc

variable (ha : T.IsArc a) (hφ : IsLift T T φ) (fixed : T.act φ (T.point a) = T.point a)
include ha hφ fixed

/-- A curve that misses the arc, and has a finite orbit on the closed surface, has one on the punctured surface. -/
theorem hasFiniteOrbit_of_avoids (hγ : T.IsCurve γ) (avoids : T.Avoids γ a) (h : T.ClosedFiniteOrbit φ (T.axis γ)) :
    T.HasFiniteOrbit φ γ := by
  obtain ⟨n, pos, (back : (T.axis γ).SameCurve _)⟩ := h
  have stays : T.act (φ ^ n) (T.point a) = T.point a := by
    rw [act_pow hφ, Perm.pow_apply_eq_self_of_apply_eq_self fixed]
  rw [← act_pow hφ] at back
  exact (ha.sameCurve_or_mem_pushOffs hγ (hγ.conj (hφ.pow n)) avoids
    (avoids.conj_of_sameArc (hφ.pow n) (ha.sameArc_of_act_eq (hφ.pow n) stays))
    (back.trans (hγ.sameCurve_act_axis (hφ.pow n)))).elim (fun same => ⟨hγ, n, pos, same⟩)
    fun h => ha.isCurveSystem_pushOffs.hasFiniteOrbit hφ (ha.preserves_pushOffs_of_act_eq hφ fixed) h.1

/-- Let the curve of `y` have a finite orbit. Then some lift of a power still fixes the arc, and under this lift some
preimage of the curve has a finite orbit. -/
theorem exists_common_lift (h : T.ClosedFiniteOrbit φ y) : ∃ ψ δ, T.IsClosedPower ψ φ ∧
    T.act ψ (T.point a) = T.point a ∧ T.HasFiniteOrbit ψ δ ∧ (T.axis δ).SameCurve y := by
  by_cases apart : ∀ z ∈ (T.point a).walls, ¬ y.Transverse z
  · obtain ⟨δ, hδ, avoids, rfl⟩ := ha.exists_avoids apart
    exact ⟨φ, δ, .refl hφ, fixed, ha.hasFiniteOrbit_of_avoids hφ fixed hδ avoids h, .refl _⟩
  generalize T.point a = x at apart fixed
  obtain ⟨z, hz, cross⟩ : ∃ z ∈ x.walls, y.Transverse z := by simpa using apart
  obtain ⟨w, same, cross⟩ := Circle.Transverse.exists_of_mem_walls (z := x) (Linked.symm cross)
    (Circle.walls_eq hz ▸ x.self_mem_walls)
  obtain ⟨n, pos, (back : w.SameCurve _)⟩ := h.of_sameCurve hφ same
  have hg := pow_mem (act_mem_mod hφ) n
  have stays (k : ℕ) : ((T.act φ ^ n) ^ k) x = x := by rw [← pow_mul, Perm.pow_apply_eq_self_of_apply_eq_self fixed]
  -- Two of the images of `w` cross `x` at the same point of the closed surface.
  obtain ⟨s, few⟩ := x.finite_transverse w
  have (k : ℕ) := few _ (back.pow hg k).mem_walls
    (by simpa only [stays] using (Circle.transverse_apply_apply (pow_mem hg k)).2 cross)
  choose t ht using this
  obtain ⟨i, j, lt, eq⟩ := s.finite_toSet.exists_lt_map_eq_of_forall_mem ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  -- So a power of the lift, followed by a push along `x`, fixes both `x` and one of these images, `v`.
  have push := mul_mem (inv_mem (zpow_mem x.push_mem_pi (t i))) (zpow_mem x.push_mem_pi (t (d + i)))
  obtain ⟨ψ, hψ, -, e⟩ := mem_mod_iff.1 (mul_mem (pi_le_mod push) (pow_mem hg d))
  obtain ⟨v, hv⟩ : ∃ v, ((T.act φ ^ n) ^ i) w = v := ⟨_, rfl⟩
  have also : T.act ψ (T.point v.chord) = T.point v.chord := by
    simp only [pow_add, Perm.mul_apply, hv] at eq
    simp [e, ← eq]
  refine ⟨ψ, T.beside v.chord, ⟨hψ, n * d, Nat.mul_pos pos (by omega), _, push, by rw [e, pow_mul]⟩, ?_, ?_, ?_⟩
  · simp only [e, Perm.mul_apply, stays, ← zpow_neg, Perm.zpow_apply_eq_self_of_apply_eq_self x.push_apply_self]
  · exact v.isArc.isCurveSystem_pushOffs.hasFiniteOrbit hψ (v.isArc.preserves_pushOffs_of_act_eq hψ also)
      (subset_saturate (.inl rfl))
  · exact ((same.trans (hv ▸ back.pow hg i)).trans (by simpa using v.isArc.sameCurve_axis_beside)).symm

/-- Consider the curves that miss the arc and have a finite orbit on the closed surface. One that crosses none of the
others is canonical for the lift, unless it lies beside the arc. -/
theorem mem_crs_of_avoids (hγ : T.IsCurve γ) (avoids : T.Avoids γ a) (new : γ ∉ T.pushOffs a)
    (finite : T.ClosedFiniteOrbit φ (T.axis γ))
    (alone : ∀ δ, T.IsCurve δ → T.Avoids δ a → T.ClosedFiniteOrbit φ (T.axis δ) → ¬ Crosses γ δ) : γ ∈ T.crs φ :=
  (ha.hasFiniteOrbit_of_avoids hφ fixed hγ avoids finite).mem_crs_of_piece hφ ha.isCurveSystem_pushOffs
    (ha.preserves_pushOffs_of_act_eq hφ fixed) new ((ha.avoids_iff hγ).1 avoids)
    fun δ hδ apart => alone δ hδ.1 ((ha.avoids_iff hδ.1).2 apart) (hδ.closedFiniteOrbit hφ)

/-- The canonical curves of the lift are canonical on the closed surface, unless they lie beside the arc. -/
theorem mem_curvesOver_of_mem_crs (hγ : γ ∈ T.crs φ) (new : γ ∉ T.pushOffs a) : γ ∈ T.curvesOver (T.closedCrs φ) a := by
  have avoids := (ha.avoids_iff hγ.1.1).2 fun β hβ cross =>
    hγ.2 β (ha.isCurveSystem_pushOffs.hasFiniteOrbit hφ (ha.preserves_pushOffs_of_act_eq hφ fixed) hβ) cross.symm
  refine ⟨hγ.1.1, avoids, hγ.1.closedFiniteOrbit hφ, fun y hy => ?_⟩
  obtain ⟨ψ, δ, hψ, also, hδ, same⟩ := ha.exists_common_lift hφ fixed hy
  refine not_transverse_of_mem_crs hψ.isLift ?_ hδ same
  exact ha.mem_crs_of_avoids hψ.isLift also hγ.1.1 avoids new
    ((hψ.closedFiniteOrbit_iff hφ).2 (hγ.1.closedFiniteOrbit hφ))
    fun β hβ aβ finite => hγ.2 β (ha.hasFiniteOrbit_of_avoids hφ fixed hβ aβ ((hψ.closedFiniteOrbit_iff hφ).1 finite))

/-- If the class has infinite order, and all canonical curves of the lift lie beside the arc, then the arc closes up to
a canonical curve. -/
theorem point_mem_closedCrs (infinite : ¬ T.ClosedPeriodic φ) (sub : T.crs φ ⊆ T.pushOffs a) :
    T.point a ∈ T.closedCrs φ := by
  refine ⟨⟨1, Nat.one_pos, 1, one_mem _, by simpa using fixed⟩, fun y hy cross => ?_⟩
  obtain ⟨ψ, δ, hψ, also, hδ, same⟩ := ha.exists_common_lift hφ fixed hy
  -- The common lift has a canonical curve. It lies beside the arc, so it would cross the preimage of `y`.
  obtain ⟨γ, hγ⟩ : (T.crs ψ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Ne, crs_eq_empty_iff hψ.isLift]
    exact not_or.2 ⟨hψ.not_isPeriodic hφ infinite, fun pA => pA.2 δ hδ⟩
  have beside : γ ∈ T.pushOffs a := by
    by_contra new
    obtain ⟨curve, avoids, mem⟩ := hψ.closedCrs_eq hφ ▸ ha.mem_curvesOver_of_mem_crs hψ.isLift also hγ new
    exact new <| sub <| ha.mem_crs_of_avoids hφ fixed curve avoids new mem.1
      fun β hβ aβ finite k => mem.2 _ finite (ha.transverse_of_crosses curve hβ avoids aβ k)
  rw [← ha.curvesOver_walls] at beside
  obtain ⟨w, same', cross⟩ := cross.exists_of_mem_walls beside.2.2
  exact not_transverse_of_mem_crs hψ.isLift hγ hδ (same.trans same') cross

/-- With the puncture on a canonical curve, the canonical system of the lift gives that of the closed class. -/
theorem curvesOver_closedCrs (mem : T.point a ∈ T.closedCrs φ) :
    T.curvesOver (T.closedCrs φ) a = T.pushOffs a ∪ T.crs φ := by
  ext γ
  by_cases new : γ ∈ T.pushOffs a
  · exact iff_of_true ((isWallSystem_closedCrs hφ).pushOffs_subset ha mem new) (.inl new)
  refine ⟨fun ⟨hγ, avoids, h⟩ => .inr ?_, fun h => ha.mem_curvesOver_of_mem_crs hφ fixed (h.resolve_left new) new⟩
  exact ha.mem_crs_of_avoids hφ fixed hγ avoids new h.1
    fun β hβ aβ finite k => h.2 _ finite (ha.transverse_of_crosses hγ hβ avoids aβ k)

end IsArc

/-- **Fact 6.3(b) on closed surfaces.** A reducible class of infinite order has a canonical curve. -/
theorem closedCrs_nonempty (hf : IsLift T T f) (infinite : ¬ T.ClosedPeriodic f) (h : T.ClosedFiniteOrbit f x) :
    (T.closedCrs f).Nonempty := by
  obtain ⟨φ, hφ, fixed⟩ := h.exists_fixes hf
  rw [← point_chord x] at fixed
  rw [← hφ.closedCrs_eq hf]
  by_cases sub : T.crs φ ⊆ T.pushOffs x.chord
  · exact ⟨_, x.isArc.point_mem_closedCrs hφ.isLift fixed (mt (hφ.closedPeriodic hf) infinite) sub⟩
  · obtain ⟨γ, hγ, new⟩ := Set.not_subset.1 sub
    exact ⟨_, (x.isArc.mem_curvesOver_of_mem_crs hφ.isLift fixed hγ new).2.2⟩

end Triangulation

end MappingClasses
