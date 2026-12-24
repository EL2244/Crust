import MappingClasses.Closed.Periodic.Cut.Cells
import MappingClasses.Closed.Periodic.Cut.WallOrder
import MappingClasses.Closed.Periodic.Orbit
import MappingClasses.Periodic.ConePoints
import MappingClasses.Periodic.Invariance

/-!
# The centres in one cell

The centres in a region are those of the restriction to its piece, and the angles agree because the walls of the piece
lie in the order of its cusps. A curve that is reversed has two centres on it, as in the proof of Lemma 7.4.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Lines

variable {T : Triangulation} {f u v : Perm Cusp} {W B B' : Set T.Circle} {b ψ χ : Perm T.Circle} {w : T.Circle} {q : ℕ}

/-- The centres of `f` in the cell that the walls in `B` bound. -/
def centresIn (T : Triangulation) (f : Perm Cusp) (B : Set T.Circle) : Set (Set (Perm T.Circle)) :=
  T.centre '' {ψ ∈ T.rotations f 1 | Set.MapsTo ψ B B}

/-- `ψ` is a lift of the class `f` of the closed surface. -/
def Covers (T : Triangulation) (f : Perm Cusp) (ψ : Perm T.Circle) : Prop := ψ * (T.act f)⁻¹ ∈ T.pi

theorem mem_rotations_one : ψ ∈ T.rotations f 1 ↔ Covers T f ψ ∧ ∃ n, IsRotation ψ n := by
  simp only [rotations, pow_one, Covers, Set.mem_ofPred_eq]

namespace Covers

theorem act : Covers T f (T.act f) := by simp [Covers]

theorem mul (h : Covers T f ψ) (hb : b ∈ T.pi) : Covers T f (b * ψ) := by
  simpa only [Covers, mul_assoc] using mul_mem hb h

theorem div_mem (h : Covers T f ψ) (h' : Covers T f χ) : ψ * χ⁻¹ ∈ T.pi := by
  simpa [mul_assoc] using mul_mem h (inv_mem h')

theorem mem_extended (h : Covers T f ψ) : ψ ∈ T.extended f := by
  simpa using mul_mem (pi_le_extended h) (pow_mem_extended (f := f) 1)

variable [T.IsClosed]

theorem mem_mod (h : Covers T f ψ) (hf : IsLift T T f) : ψ ∈ T.mod := by
  simpa using mul_mem (pi_le_mod h) (act_mem_mod hf)

theorem conj (h : Covers T f ψ) (hf : IsLift T T f) (hb : b ∈ T.pi) : Covers T f (b * ψ * b⁻¹) := by
  simpa [mul_assoc] using (h.mul (conj_mem_pi (h.mem_mod hf) (inv_mem hb))).mul hb

end Covers

variable [T.IsClosed]

/-- Cells that differ by a loop have the same centres. -/
theorem centre_mem_centresIn (hf : IsLift T T f) (hψ : ψ ∈ T.rotations f 1) (hb : b ∈ T.pi)
    (keeps : Set.MapsTo ψ (b '' B) (b '' B)) : T.centre ψ ∈ centresIn T f B := by
  obtain ⟨covers, n, r⟩ := mem_rotations_one.1 hψ
  refine ⟨_, ⟨mem_rotations_one.2 ⟨covers.conj hf (inv_mem hb), n,
    r.conj (preservesOrder_of_mem_mod (pi_le_mod (inv_mem hb)))⟩,
    fun x hx => ?_⟩, (centre_eq_centre_iff.2 ⟨_, inv_mem hb, rfl⟩).symm⟩
  obtain ⟨y, hy, eq⟩ := keeps ⟨x, hx, rfl⟩
  simpa [← eq] using hy

/-- A loop that takes one rotation to another takes the cell of the first to that of the second. -/
theorem BoundsCell.mapsTo (h : BoundsCell W B) (h' : BoundsCell W B') (hW : T.IsWallSystem W) (hf : IsLift T T f)
    (hb : b ∈ T.pi) (keeps : Set.MapsTo ψ B B) (hχ : b * ψ * b⁻¹ ∈ T.rotations f 1)
    (keeps' : Set.MapsTo (b * ψ * b⁻¹) B' B') : Set.MapsTo b B B' := fun x hx => by
  obtain ⟨covers, n, r⟩ := mem_rotations_one.1 hχ
  refine (h.image (pi_le_mod hb) (hW.apply_mem_iff ⟨b, hb⟩)).subset_of_mapsTo h' (covers.mem_mod hf)
    (apply_ne_of_isRotation r (covers.mem_mod hf)) ?_ keeps' ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨_, keeps hy, by simp⟩

/-! ## On a curve -/

private theorem conj_zpow_push (hψ : ψ ∈ T.mod) (reverses : ψ w = w.rev) (k : ℤ) :
    ψ * w.push ^ k = w.push ^ (-k) * ψ := by
  rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, ← Circle.push_apply hψ, reverses, Circle.push_rev, inv_zpow']

/-- A lift of a periodic class that reverses a wall is a half turn. -/
private theorem isRotation_of_reverses (period : HasPeriod T f q) (h : Covers T f ψ) (reverses : ψ w = w.rev) :
    IsRotation ψ 2 := by
  have mod := h.mem_mod period.isLift
  have order := preservesOrder_of_mem_mod mod
  have back : ψ w.rev = w := by rw [← Circle.rev_apply mod, reverses, Circle.rev_rev]
  have fixed : (ψ ^ 2) w = w := by simp [sq, reverses, back]
  obtain ⟨k, eq⟩ := Circle.exists_eq_zpow_push (period.pow_mem_pi (pow_mem h.mem_extended 2))
    (Perm.pow_apply_eq_self_of_apply_eq_self fixed q)
  have comm := conj_zpow_push mod reverses k
  rw [← eq, (((Commute.refl ψ).pow_right 2).pow_right q).eq, mul_left_inj, eq, ← mul_inv_eq_one, ← zpow_sub] at comm
  obtain rfl : k = 0 := by have := Circle.zpow_push_eq_one comm; omega
  have square := order.pow 2 |>.eq_one_of_apply_eq period.pos eq fixed
  refine order.isRotation (x := w) le_rfl (orderOf_eq_prime square fun one => w.rev_ne (by simp [← reverses, one]))
    fun k => ?_
  rw [pow_eq_pow_mod k square]
  obtain eq | eq := Nat.mod_two_eq_zero_or_one k <;> simp [eq, not_ccw_self_left, not_ccw_self_right]

theorem exists_of_mem_centresIn_pair (hf : IsLift T T f) {c} (mem : c ∈ centresIn T f {w, w.rev}) :
    ∃ ψ, Covers T f ψ ∧ ψ w = w.rev ∧ T.centre ψ = c := by
  obtain ⟨ψ, ⟨hψ, keeps⟩, eq⟩ := mem
  obtain ⟨covers, n, r⟩ := mem_rotations_one.1 hψ
  exact ⟨ψ, covers, (keeps (.inl rfl)).resolve_left (apply_ne_of_isRotation r (covers.mem_mod hf) w).symm, eq⟩

/-- The lifts that reverse a wall are the reflections of an infinite dihedral group, so they form two classes. -/
theorem ncard_centresIn_pair (period : HasPeriod T f q) (h : Covers T f ψ) (reverses : ψ w = w.rev) :
    (centresIn T f {w, w.rev}).ncard = 2 := by
  have mod := h.mem_mod period.isLift
  have pi (k : ℤ) := zpow_mem w.push_mem_pi k
  have turned (k : ℤ) : (w.push ^ k * ψ) w = w.rev := by rw [Perm.mul_apply, reverses, w.zpow_push_apply_rev]
  have conj (m k : ℤ) : w.push ^ m * (w.push ^ k * ψ) * (w.push ^ m)⁻¹ = w.push ^ (k + 2 * m) * ψ := by
    rw [← zpow_neg, mul_assoc, mul_assoc, conj_zpow_push mod reverses, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]
    congr 2
    omega
  have half (k : ℤ) : w.push ^ k * ψ ∈ T.rotations f 1 ∧ Set.MapsTo (w.push ^ k * ψ) {w, w.rev} {w, w.rev} := by
    refine ⟨mem_rotations_one.2 ⟨h.mul (pi k), 2, isRotation_of_reverses period (h.mul (pi k)) (turned k)⟩, ?_⟩
    rintro x (eq | eq) <;> rw [eq]
    exacts [.inr (turned k),
      .inl (by rw [← Circle.rev_apply ((h.mul (pi k)).mem_mod period.isLift), turned, Circle.rev_rev])]
  have ne : T.centre (w.push ^ (0 : ℤ) * ψ) ≠ T.centre (w.push ^ (1 : ℤ) * ψ) := fun same => by
    obtain ⟨b, hb, eq⟩ := centre_eq_centre_iff.1 same
    have cell := boundsCell_pair w.isWallSystem_walls w.self_mem_walls
    have fixed := cell.mapsTo cell w.isWallSystem_walls period.isLift hb (half 0).2 (eq ▸ (half 1).1) (eq ▸ (half 1).2)
      (.inl rfl)
    obtain ⟨m, rfl⟩ := Circle.exists_eq_zpow_push hb (fixed.resolve_right (Circle.apply_ne_rev hb w))
    rw [conj, mul_left_inj, ← mul_inv_eq_one, ← zpow_sub] at eq
    have := Circle.zpow_push_eq_one eq
    omega
  rw [← Set.ncard_pair ne]
  refine congrArg _ (Set.Subset.antisymm (fun c hc => ?_) (by rintro _ (rfl | rfl) <;> exact ⟨_, half _, rfl⟩))
  obtain ⟨χ, covers, reverses', rfl⟩ := exists_of_mem_centresIn_pair period.isLift hc
  obtain ⟨k, eq⟩ := Circle.exists_eq_zpow_push (x := w.rev) (covers.div_mem h)
    (by rw [Perm.mul_apply, Perm.inv_eq_iff_eq.2 reverses.symm, reverses'])
  rw [Circle.push_rev, inv_zpow', mul_inv_eq_iff_eq_mul] at eq
  obtain ⟨m, parity | parity⟩ : ∃ m, -k = 0 + 2 * m ∨ -k = 1 + 2 * m := ⟨-k / 2, by omega⟩
  · exact .inl (centre_eq_centre_iff.2 ⟨_, pi m, by rw [conj, eq, parity]⟩).symm
  · exact .inr (centre_eq_centre_iff.2 ⟨_, pi m, by rw [conj, eq, parity]⟩).symm

/-! ## In a piece -/

/-- A correspondence between two sets that respects their classes matches up the classes. -/
private theorem nonempty_equiv_image {α β α' β' : Type} {s : Set α} {t : Set β} {F : α → α'} {G : β → β'}
    (R : α → β → Prop) (forth : ∀ a ∈ s, ∃ b ∈ t, R a b) (back : ∀ b ∈ t, ∃ a ∈ s, R a b)
    (respects : ∀ a ∈ s, ∀ a' ∈ s, ∀ b b', R a b → R a' b' → (F a = F a' ↔ G b = G b')) :
    Nonempty (F '' s ≃ G '' t) := by
  choose a ha eq using fun c : F '' s => c.2
  choose b hb r using fun c => forth _ (ha c)
  refine ⟨.ofBijective (fun c => ⟨_, b c, hb c, rfl⟩) ⟨fun c d same => Subtype.ext ?_, ?_⟩⟩
  · rw [← eq c, ← eq d, respects _ (ha c) _ (ha d) _ _ (r c) (r d)]
    exact congrArg Subtype.val same
  · rintro ⟨_, y, hy, rfl⟩
    obtain ⟨x, hx, rel⟩ := back y hy
    exact ⟨⟨_, x, hx, rfl⟩, Subtype.ext ((respects _ (ha _) x hx _ y (r _) rel).1 (eq _))⟩

variable {I E : Type} {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp} {opp : E → E}
  (C : ClosedCut T W piece pieceOf cusp opp) {i : I}

/-- `ψ` permutes the walls of the piece `i` as `u` permutes its cusps. -/
def Permutes (i : I) (ψ : Perm T.Circle) (u : Perm Cusp) : Prop := ∀ p, ψ (C.wall i p) = C.wall i (u p)

namespace Permutes

variable {C}

omit [T.IsClosed] in
theorem mul (h : Permutes C i ψ u) (h' : Permutes C i χ v) : Permutes C i (ψ * χ) (u * v) := fun p => by
  simp [h _, h' _]

omit [T.IsClosed] in
theorem inv (h : Permutes C i ψ u) : Permutes C i ψ⁻¹ u⁻¹ := fun p => Perm.inv_eq_iff_eq.2 (by simp [h _])

omit [T.IsClosed] in
theorem pow (h : Permutes C i ψ u) : ∀ n : ℕ, Permutes C i (ψ ^ n) (u ^ n)
  | 0 => fun _ => rfl
  | n + 1 => (h.pow n).mul h

theorem unique (h : Permutes C i ψ u) (h' : Permutes C i ψ v) : u = v :=
  Equiv.ext fun p => C.wall_injective i ((h p).symm.trans (h' p))

theorem of_mem_pi (h : Permutes C i b u) (hb : b ∈ T.pi) : u ∈ (piece i).deck ∧ (C.chart i u).1 = b := by
  obtain ⟨-, g, hg, rfl, -⟩ := C.exists_chart_eq hb (h ⊤)
  exact unique (C.chart_wall hg) h ▸ ⟨hg, rfl⟩

theorem eq_one (h : Permutes C i b 1) (hb : b ∈ T.pi) : b = 1 :=
  (h.of_mem_pi hb).2.symm.trans (congrArg Subtype.val (C.atlas.chart_one i))

variable (h : Permutes C i ψ u) (period : HasPeriod T f q) (covers : Covers T f ψ)
include h period covers

/-- The restriction of a periodic class to a piece is periodic. -/
theorem isPeriodic : (piece i).IsPeriodic u :=
  ⟨q, period.pos, ((h.pow q).of_mem_pi (period.pow_mem_pi covers.mem_extended)).1⟩

/-- A lift and its restriction turn by the same angle. -/
theorem isRotation_iff {n : ℕ} : IsRotation ψ n ↔ IsRotation u n := by
  have order := preservesOrder_of_mem_mod (covers.mem_mod period.isLift)
  have walls {x y z} := (C.preservesOrder_wall i).ccw_iff (x := x) (y := y) (z := z)
  have order' : PreservesOrder u := fun _ _ _ ccw => by simpa only [h _, walls] using order (walls.2 ccw)
  have same : orderOf ψ = orderOf u := orderOf_eq_orderOf_iff.2 fun k =>
    ⟨fun one => (h.pow k).unique fun _ => by rw [one]; rfl, fun one => (order.pow k).eq_one_of_apply_eq period.pos
      (eq_one (by simpa [one] using (h.pow k).pow q) (period.pow_mem_pi (pow_mem covers.mem_extended k)))
      (x := C.wall i ⊤) (by rw [h.pow k, one, Perm.one_apply])⟩
  have next (k : ℕ) : Ccw (C.wall i ⊤) ((ψ ^ k) (C.wall i ⊤)) (ψ (C.wall i ⊤)) ↔ Ccw ⊤ ((u ^ k) ⊤) (u ⊤) := by
    rw [h.pow k, h, walls]
  exact ⟨fun r => order'.isRotation r.two_le (same ▸ r.orderOf_eq) fun k => mt (next k).2 (r.next _ k),
    fun r => order.isRotation r.two_le (same ▸ r.orderOf_eq) fun k => mt (next k).1 (r.next _ k)⟩

/-- The centres in a region correspond to those of the restriction. -/
theorem nonempty_equiv :
    Nonempty (centresIn T f (Set.range (C.wall i)) ≃ (piece i).conjClass '' (piece i).rotationLifts u 1) := by
  have hf := period.isLift
  have cell := boundsCell_of_boundsRegion (C.boundsRegion i)
  refine nonempty_equiv_image (Permutes C i) (fun χ ⟨hχ, keeps⟩ => ?_) (fun v ⟨same, n, r⟩ => ?_)
    fun χ hχ χ' hχ' v v' k k' => ?_
  · obtain ⟨lies, n, r⟩ := mem_rotations_one.1 hχ
    obtain ⟨p, eq⟩ := keeps ⟨u⁻¹ ⊤, rfl⟩
    obtain ⟨-, g, hg, eq, -⟩ := C.exists_chart_eq (lies.div_mem covers) ((congrArg χ (h.inv ⊤)).trans eq.symm)
    have k : Permutes C i χ (g * u) := by simpa [eq] using mul (C.chart_wall hg) h
    exact ⟨_, ⟨by simpa using hg, n, (k.isRotation_iff period lies).1 r⟩, k⟩
  · rw [pow_one] at same
    have k : Permutes C i ((C.chart i (v * u⁻¹)).1 * ψ) v := by simpa using mul (C.chart_wall same) h
    have lies := covers.mul (C.chart i (v * u⁻¹)).2
    exact ⟨_, ⟨mem_rotations_one.2 ⟨lies, n, (k.isRotation_iff period lies).2 r⟩,
      fun _ ⟨p, eq⟩ => ⟨_, eq ▸ (k p).symm⟩⟩, k⟩
  rw [centre_eq_centre_iff, conjClass_eq_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨p, eq⟩ := cell.mapsTo cell C.system hf hb hχ.2 hχ'.1 hχ'.2 ⟨⊤, rfl⟩
    obtain ⟨-, g, hg, rfl, -⟩ := C.exists_chart_eq hb eq.symm
    have chart : Permutes C i _ g := C.chart_wall hg
    exact ⟨g, hg, ((chart.mul k).mul chart.inv).unique k'⟩
  · rintro ⟨g, hg, rfl⟩
    have chart : Permutes C i _ g := C.chart_wall hg
    have both := ((chart.mul k).mul chart.inv).mul k'.inv
    rw [mul_inv_cancel] at both
    exact ⟨_, (C.chart i g).2, mul_inv_eq_one.1 <| both.eq_one <|
      ((mem_rotations_one.1 hχ.1).1.conj hf (C.chart i g).2).div_mem (mem_rotations_one.1 hχ'.1).1⟩

end Permutes

end Lines

end MappingClasses
