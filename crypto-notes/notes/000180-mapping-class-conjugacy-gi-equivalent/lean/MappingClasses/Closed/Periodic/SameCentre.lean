import MappingClasses.Closed.Periodic.Branched.Area
import MappingClasses.Closed.Realization.Main
import MappingClasses.Closed.Words.Homotopy
import MappingClasses.Periodic.Algorithm

/-!
# Telling two centres apart

Our search finds each centre many times, so we need a test that the paper does not: whether two rotations of order `n`
over the same class have the same centre on the surface. Put the puncture at the centre of the first. Take a path from a
point to its image under the second. The `n` images of this path join up to a contractible loop. It winds equally often
around the `n` points of any free orbit, but its winding number about the centre of the second rotation is not a
multiple of `n`. So its *area*, the sum of its winding numbers about the lifts of the puncture, is a multiple of `n`
unless that centre lies over the puncture. `Branched/Area` computes areas modulo `n`.
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv Triangulation Branched

section
variable {T : Triangulation} [T.IsClosed] {φ γ : Perm Cusp} {ψ : Perm T.Circle} {n : ℕ}

/-- A rotation about a point other than the puncture has a lift of finite order to the cusps. -/
private theorem exists_finite_lift (hφ : IsLift T T φ) (r : IsRotation (T.act φ) n)
    (coset : ψ * (T.act φ)⁻¹ ∈ T.pi) (finite : IsOfFinOrder ψ) (other : ψ ∉ T.centre (T.act φ)) :
    ∃ κ, κ * φ⁻¹ ∈ T.deck ∧ T.filled κ = ψ ∧ κ ^ n = 1 := by
  have pos := Nat.zero_lt_of_lt r.two_le
  have ne : T.act φ ^ 1 ∉ T.pi := fun mem => r.ne_one (Lines.eq_one_of_pow_eq_one mem pos r.pow_eq_one)
  obtain ⟨B⟩ := ClosedPeriodic.nonempty_cover ⟨n, pos, r.pow_eq_one ▸ one_mem _⟩ hφ
  obtain ⟨v, α, hv, first⟩ :=
    B.exists_vertex (ψ := T.act φ) (by simp) ne (isOfFinOrder_iff_pow_eq_one.2 ⟨n, pos, r.pow_eq_one⟩)
  obtain ⟨w, β, hw, rfl⟩ := B.exists_vertex (j := 1) coset ne finite
  have coset' : B.Φ β * (B.Φ α)⁻¹ ∈ T.pi := first.symm ▸ coset
  have apart := mt (Cover.mem_centre_iff hv hw coset' fun one => ne (by simpa [one] using coset)).2 (first.symm ▸ other)
  have differ : (β * α⁻¹).1 ∈ B.S.deck := Cover.map_mem_pi_iff.1 (by rwa [map_mul, map_inv])
  obtain ⟨m, based⟩ := B.exists_isBasedAt v
  obtain ⟨χ, hχ, acts, descends⟩ := based.exists_descends α (congrArg _ hv.symm)
  have top := based.apply_top hχ descends hv
  have same := (act_eq_act_iff hχ hφ).1 ((filled_of_apply_top top).symm.trans (acts.trans first))
  have mem := (m ⟨_, differ⟩).2
  refine ⟨(m ⟨_, differ⟩).1 * χ, by rw [mul_assoc]; exact mul_mem mem same, ?_, ?_⟩
  · rw [filled_mul (.of_mem mem) hχ, filled_of_mem mem, acts, ← eq_mul_inv_iff_mul_eq, ← map_inv, ← map_mul]
    exact based.closeUp _
  have pow : β.1 ^ n ∈ B.S.deck := by
    simpa using mul_mem (descends.isLift.pow_mul_inv_mem (f' := β.1) differ n)
      (Cover.map_mem_pi_iff (κ := α ^ n) |>.1 (by rw [map_pow, first, r.pow_eq_one]; exact one_mem _))
  have power := ((Descends.of_deck _ ⟨_, differ⟩).mul descends).pow n
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] at power
  exact (power.unique (.of_deck _ ⟨_, pow⟩) based.keeps.surjective).trans
    (congrArg Subtype.val (based.keeps.eq_one (γ := ⟨_, pow⟩) (Ne.symm apart)
      (Perm.pow_apply_eq_self_of_apply_eq_self hw n)))

/-- The area shows whether the centre of a rotation lies over the puncture. -/
private theorem sheet_ne_iff (hφ : IsLift T T φ) (top : φ ⊤ = ⊤)
    (r : IsRotation (T.act φ) n) (hγ : γ ∈ T.deck) (finite : IsOfFinOrder (T.push γ * T.act φ)) {e : Fin T.size}
    (unit : HasArea T e (T.loop ⊤) (1 : ZMod n)) :
    sheet T e ((γ * φ) ^ n) ((0, 0) : ZMod n × ZMod n) ≠ (0, 0) ↔ T.push γ * T.act φ ∈ T.centre (T.act φ) := by
  have area {κ} {k : ZMod n} (mem : κ * φ⁻¹ ∈ T.deck) (acts : T.filled κ = T.push γ * T.act φ)
      (h : HasArea T e (κ ^ n) k) : HasArea T e ((γ * φ) ^ n) k := by
    have hκ : IsLift T T κ := by simpa using hφ.deck_mul mem
    simpa [mul_assoc] using unit.contractible_mul_pow hκ ((push_eq_push_iff hγ mem).1 (by
      rw [← filled_of_mem mem, filled_mul hκ hφ.inv, filled_inv hφ, filled_of_apply_top top, acts,
        mul_inv_cancel_right])) h
  constructor
  · refine fun ne => of_not_not fun other => ne ?_
    obtain ⟨κ, mem, acts, one⟩ := exists_finite_lift hφ r (by simpa using push_mem_pi hγ) finite other
    exact ((area mem acts (one ▸ .one)).sheet _).trans (sub_self _)
  rintro ⟨p, hp, conj⟩ zero
  obtain ⟨δ, hδ, rfl⟩ := mem_pi_iff.1 hp
  obtain ⟨k, pow⟩ := exists_eq_zpow_loop ((act_eq_one_iff (hφ.pow n)).1 ((act_pow hφ n).trans r.pow_eq_one))
    (Perm.pow_apply_eq_self_of_apply_eq_self top n)
  rw [(area (κ := δ * φ * δ⁻¹) (by simpa [mul_assoc] using mul_mem hδ (hφ.conj_mem (inv_mem hδ)))
    (by rw [← conj, filled_mul (hφ.deck_mul hδ) (.of_mem (inv_mem hδ)), filled_mul (.of_mem hδ) hφ,
      filled_inv (.of_mem hδ), filled_of_mem hδ, filled_of_apply_top top])
    (by rw [conj_pow, pow]; exact (unit.zpow k).conj hδ)).sheet] at zero
  -- If `n` divided `k`, then some lift of the class would have finite order and fix a cusp.
  obtain ⟨c, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k n).1 (by simpa using zero)
  have mem := zpow_mem (T.loop_mem ⊤) c
  have comm : Commute φ (T.loop ⊤) := mul_inv_eq_iff_eq_mul.1 (by rw [← hφ.loop_apply, top])
  have one := (hφ.mul_deck (inv_mem mem)).preservesOrder.eq_one_of_apply_eq (x := ⊤) (Nat.zero_lt_of_lt r.two_le)
    (by rw [(comm.zpow_right c).inv_right.mul_pow, pow, inv_pow, zpow_mul', zpow_natCast, mul_inv_cancel])
    (by rw [Perm.mul_apply, ← zpow_neg, T.zpow_loop_apply_self, top])
  exact r.ne_one (act_of_mem (mul_inv_eq_one.1 one ▸ mem))

/-- Some edge lies on the left of another. -/
private theorem exists_edge_mem_side (T : Triangulation) [T.IsClosed] :
    ∃ i j : Fin T.size, T.point (T.edge j) ∈ (T.point (T.edge i)).side := by
  have arc (i : Fin T.size) : T.IsArc (T.edge i) := isArc_of_farey (T.over_edge i).farey
  have rev (i : Fin T.size) : T.point (T.edge (T.rev i)) = (T.point (T.edge i)).rev :=
    (SameArc.point_eq (b := (T.edge i).swap) ((T.over_edge _).exists_deck (T.over_edge i).rev)).trans (arc i).point_swap
  have ne {i j : Fin T.size} (ne : i ≠ j) : T.point (T.edge i) ≠ T.point (T.edge j) := fun eq =>
    have ⟨γ, hγ, a, b⟩ := (point_eq_point_iff (arc i) (arc j)).1 eq
    ne ((a ▸ b ▸ (T.over_edge i).map hγ).unique (T.over_edge j))
  have i : Fin T.size := ⟨0, T.size_pos⟩
  obtain ⟨j, a, b⟩ : ∃ j, j ≠ i ∧ j ≠ T.rev i := by
    by_cases eq : T.next i = T.rev i
    exacts [⟨T.next (T.next i), fun h => T.next_ne _ ((T.next_next_next i).trans h.symm), eq ▸ T.next_ne _⟩,
      ⟨_, T.next_ne i, eq⟩]
  exact (Circle.mem_side_or (ne a) (rev i ▸ ne b)).elim (⟨i, j, ·⟩) fun h => ⟨T.rev i, j, (rev i).symm ▸ h⟩

end

/-- Given a point-pushing map, and two arcs of which the second lies on the left of the first, one can find the loop. -/
private theorem canFind_loopOfPush : CanFind (fun ((T, φ, a, b) : Triangulation × Lift × Chord × Chord) =>
      T.IsClosed ∧ IsLift T T φ.1 ∧ T.act φ.1 ∈ T.pi ∧ T.IsArc a ∧ T.IsArc b ∧ T.point b ∈ (T.point a).side)
    fun (T, φ, _) (γ : Lift) => γ.1 ∈ T.deck ∧ T.push γ.1 = T.act φ.1 := by
  refine ⟨fun (T, φ, a, b) =>
    let P := canFind_pushBetween.run (T, a, φ.1 a.1, φ.1 a.2)
    let k := canFind_pushFloor.run (T, a, b, (P.1.1⁻¹ * φ.1) b.1, (P.1.1⁻¹ * φ.1) b.2)
    P.2 * toLift (modularPow ((T.carryCusp ⊤ a.1).1⁻¹ * (T.carryCusp ⊤ a.2).1) k.val), by polytime, ?_⟩
  rintro ⟨T, φ, a, b⟩ ⟨closed, hφ, mem, ha, hb, side⟩
  obtain ⟨pushes, same⟩ := canFind_pushBetween.spec (T, a, φ.1 a.1, φ.1 a.2) ⟨closed, ha, ha.map hφ⟩
  dsimp only
  generalize canFind_pushBetween.run _ = P at pushes same
  -- The push `P` moves `a` as `φ` does, so they differ by a power of the push along `a`, which we read off at `b`.
  have rest := pushes.isLift.inv.mul hφ
  obtain ⟨l, power⟩ := Circle.exists_eq_zpow_push (x := T.point a) (mul_mem (inv_mem (push_mem_pi pushes.mem)) mem)
    (Perm.inv_eq_iff_eq.2 (by
      rw [← pushes.act_eq, act_point hφ ha, act_point pushes.isLift ha]
      exact (same ⟨_, mem, act_point hφ ha⟩).point_eq.symm))
  have moves : T.point ((P.1.1⁻¹ * φ.1) • b) = ((T.point a).push ^ l) (T.point b) := by
    rw [← act_point rest hb, act_mul pushes.isLift.inv hφ, act_inv pushes.isLift, pushes.act_eq, power]
  obtain ⟨below, above⟩ := canFind_pushFloor.spec (T, a, b, (P.1.1⁻¹ * φ.1) b.1, (P.1.1⁻¹ * φ.1) b.2)
    ⟨closed, ha, hb, hb.map rest, side, by rwa [← smul_chord, moves, Circle.zpow_push_mem_side]⟩
  generalize canFind_pushFloor.run _ = k at below above
  rw [← smul_chord, moves] at below above
  have nearer {i j : ℤ} (lt : i + 1 ≤ j) :
      Ccw (T.point a) (((T.point a).push ^ j) (T.point b)) (((T.point a).push ^ i) (T.point b)) :=
    Lines.ccw_slide_of_lt side lt
  obtain rfl : k.val = l := by
    obtain h | h | h | h : k.val = l ∨ l + 1 ≤ k.val ∨ k.val + 1 = l ∨ k.val + 1 + 1 ≤ l := by omega
    exacts [h, absurd (nearer h) below, absurd (h ▸ rfl) above.ne₂₃, absurd (nearer h) above.asymm]
  have start := T.carryCusp_mem ⊤ a.1
  have along := mul_mem (inv_mem start) (T.carryCusp_mem ⊤ a.2)
  have reach (p : Cusp) := carryCusp_apply (puncture_eq_iff.2 (T.exists_deck_apply ⊤ p))
  rw [Subgroup.coe_mul, modularPow_eq (deck_le_modular along), coe_toLift (T.deck_le_lifts (zpow_mem along _))]
  refine ⟨mul_mem pushes.mem (zpow_mem along _), ?_⟩
  have top : (T.carryCusp ⊤ a.1).1⁻¹ a.1 = ⊤ := Perm.inv_eq_iff_eq.2 (reach _).symm
  have wall := (ha.map (.of_mem (inv_mem start))).push_wall along
    (by simp only [smul_chord, top, Perm.mul_apply, reach])
  rw [push_mul pushes.mem (zpow_mem along _), push_zpow along, ← wall, ← eq_inv_mul_iff_mul_eq, power,
    ← point_deck_smul (inv_mem start) a, smul_chord, top, wall_top]

/-- The test, for rotations of order `N + 1`, where `φ` fixes the base point and `γ` is the loop by which they differ.
In a cover in which the loop around the puncture has area one, `(γ φ) ^ (N + 1)` does not have area zero. -/
@[irreducible] private def Winds (T : Triangulation) (φ γ : Lift) (N : ℕ) : Prop := ∃ e : Fin T.size,
  (∀ s : ZMod (N + 1) × ZMod (N + 1), sheet T e (T.loop ⊤) s = (s.1, s.2 - 1)) ∧
    sheet T e (T.power (γ * φ) (N + 1)).1 ((0, 0) : ZMod (N + 1) × ZMod (N + 1)) ≠ (0, 0)

@[local ptime] private theorem pdec_winds {A : Type} {e : A → Tree} {T : A → Triangulation} {φ γ : A → Lift}
    {N : A → ℕ} (hT : PTime e T) (hφ : PTime e φ) (hγ : PTime e γ) (hN : PTime e N) :
    PDec e fun a => Winds (T a) (φ a) (γ a) (N a) := by
  unfold Winds
  polytime

/-- One can decide whether two rotations that cover the same class turn about the same point of the surface. -/
theorem canFind_sameCentre : CanFind
    (fun ((T, φ, ψ) : Triangulation × Lift × Lift) => T.IsClosed ∧ IsLift T T φ.1 ∧ IsLift T T ψ.1 ∧
      T.act ψ.1 * (T.act φ.1)⁻¹ ∈ T.pi ∧ (∃ n, IsRotation (T.act φ.1) n) ∧ ∃ n, IsRotation (T.act ψ.1) n)
    fun (T, φ, ψ) (b : Bool) => b ↔ T.act ψ.1 ∈ T.centre (T.act φ.1) := by
  classical
  refine ⟨fun (T, φ, ψ) => ∃ i j : Fin T.size,
    Ccw (T.direction (T.edge i)) (T.direction (T.edge j)) (T.direction (T.edge i).swap) ∧
      Winds T (T.carryCusp (φ.1 ⊤) ⊤ * φ) (canFind_loopOfPush.run (T, ψ * φ⁻¹, T.edge i, T.edge j))
        (canFind_order.run (T, φ) - 1), by polytime, ?_⟩
  rintro ⟨T, φ, ψ⟩ ⟨closed, hφ, hψ, coset, ⟨n, r⟩, n', r'⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt r.two_le)
  have least : IsLeast {k | 0 < k ∧ φ.1 ^ k ∈ T.deck} (N + 1) := by
    simp only [← act_eq_one_iff (hφ.pow _), act_pow hφ]
    exact ⟨⟨N.succ_pos, r.pow_eq_one⟩, fun k h => r.orderOf_eq ▸ orderOf_le_of_pow_eq_one h.1 h.2⟩
  have periodic : T.IsPeriodic φ.1 := ⟨_, least.1⟩
  have order : canFind_order.run (T, φ) = N + 1 :=
    Eq.trans (canFind_order.spec (T, φ) ⟨hφ, periodic⟩) (periodic.isLeast_order.unique least)
  have arc (i : Fin T.size) : T.IsArc (T.edge i) := isArc_of_farey (T.over_edge i).farey
  have right (i j : Fin T.size) (side : T.point (T.edge j) ∈ (T.point (T.edge i)).side) :
      Winds T (T.carryCusp (φ.1 ⊤) ⊤ * φ) (canFind_loopOfPush.run (T, ψ * φ⁻¹, T.edge i, T.edge j)) N ↔
        T.act ψ.1 ∈ T.centre (T.act φ.1) := by
    have acts : T.act (ψ * φ⁻¹).1 = T.act ψ.1 * (T.act φ.1)⁻¹ := act_inv hφ ▸ act_mul hψ hφ.inv
    obtain ⟨hγ, pushes⟩ := canFind_loopOfPush.spec (T, ψ * φ⁻¹, T.edge i, T.edge j)
      ⟨closed, hψ.mul hφ.inv, acts ▸ coset, arc i, arc j, side⟩
    generalize canFind_loopOfPush.run _ = γ at hγ pushes
    have hδ := T.carryCusp_mem (φ.1 ⊤) ⊤
    have test e := sheet_ne_iff (n := N + 1) (γ := γ.1) (e := e) (hφ.deck_mul hδ)
      (carryCusp_apply (puncture_eq_iff.2 (T.exists_deck_apply _ _)))
    simp only [act_deck_mul hδ hφ, pushes, acts, inv_mul_cancel_right] at test
    replace test e := test e r hγ (isOfFinOrder_iff_pow_eq_one.2 ⟨n', Nat.zero_lt_of_lt r'.two_le, r'.pow_eq_one⟩)
    obtain ⟨e, unit⟩ := exists_hasArea_loop T (N + 1)
    rw [Winds, IsLift.power_eq (f := γ * (_ * φ)) ((hφ.deck_mul hδ).deck_mul hγ)]
    exact ⟨fun ⟨e, unit, ne⟩ => (test e ⟨T.loop_mem ⊤, fun s => (unit s).trans (Prod.ext (sub_zero _).symm rfl)⟩).1 ne,
      fun same => ⟨e, fun s => (unit.sheet s).trans (Prod.ext (sub_zero _) rfl), (test e unit).2 same⟩⟩
  simp only [decide_eq_true_eq, order, ccw_direction (arc _) (arc _) (arc _).swap, (arc _).point_swap]
  obtain ⟨i, j, side⟩ := exists_edge_mem_side T
  exact ⟨fun ⟨i, j, side, h⟩ => (right i j side).1 h, fun h => ⟨i, j, side, (right i j side).2 h⟩⟩

end MappingClasses
