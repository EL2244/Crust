import MappingClasses.Curves.Finite

/-!
# Pushing an arc off its puncture

A simple arc with both ends at one puncture can be pushed off the puncture to either side. We say that the two closed
paths *run beside* the arc. Each is a curve or a peripheral loop, and the curves make up the set `Γ(a)` of Section 6.1.
An arc between two different punctures is first replaced by the arc that goes out along it, around its far end and back.
A curve that crosses an arc crosses a path beside it, and hence every curve is crossed by another.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

/-- `γ` is the closed path that is obtained by pushing the simple arc from `x` to `γ x` off its puncture, to the right.
Some lifts of the arc form the chain `…, γ⁻¹ x, x, γ x, …`, and on its right the angle at `x` is less than a full
turn. -/
structure RunsBeside (T : Triangulation) (γ : Perm Cusp) (x : Cusp) : Prop where
  mem : γ ∈ T.deck
  isArc : T.IsArc (x, γ x)
  ccw : Ccw x (γ⁻¹ x) (γ x)
  ccw_loop : Ccw x (γ x) (T.loop x (γ⁻¹ x))

variable {T T' : Triangulation} {β γ δ φ : Perm Cusp} {x y z : Cusp} {a : Chord}

private theorem inv_apply_ne (mem : γ ∈ T.deck) (ne : x ≠ γ x) : γ⁻¹ x ≠ γ x :=
  fun eq => ne (eq_of_deck_swap mem rfl (by simp [← eq]))

/-- A simple arc with both ends at one puncture has a path beside it. -/
theorem IsArc.exists_runsBeside (h : T.IsArc (x, δ x)) (hδ : δ ∈ T.deck) : ∃ γ, T.RunsBeside γ x ∧ γ x = δ x := by
  obtain ⟨k, floor⟩ := T.exists_floor_loop (p := x) (x := δ⁻¹ x) (mt Perm.inv_eq_iff_eq.1 h.ne) (y := δ x) h.ne.symm
  obtain ⟨γ, mem, same, back⟩ : ∃ γ ∈ T.deck, γ x = δ x ∧ γ⁻¹ x = (T.loop x ^ k) (δ⁻¹ x) :=
    ⟨δ * T.loop x ^ (-k), mul_mem hδ (zpow_mem (T.loop_mem x) _), congrArg δ (T.zpow_loop_apply_self ..), by simp⟩
  rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, ← back, ← same] at floor
  rw [← same] at h
  have moved : γ⁻¹ x ≠ x := mt Perm.inv_eq_iff_eq.1 h.ne
  exact ⟨γ, ⟨mem, h, by by_picture [floor, moved, inv_apply_ne mem (show x ≠ γ x from h.ne)], floor.2⟩, same⟩

/-- Going out along a simple arc, around its far end and back gives a simple arc, if the ends of the first arc are
different punctures. -/
theorem IsArc.around (h : T.IsArc (x, y)) (ne : ∀ δ ∈ T.deck, δ x ≠ y) : T.IsArc (x, T.loop y x) := by
  have turn : Ccw y x (T.loop y x) := T.ccw_loop h.ne
  refine ⟨turn.ne₂₃, fun δ hδ => ?_⟩
  show ¬ Linked x (T.loop y x) (δ x) (δ (T.loop y x))
  have turn' := preservesOrder_of_mem hδ turn
  by_cases fixed : δ y = y
  · obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hδ fixed
    have outside (k : ℤ) : ¬ (Ccw y x ((T.loop y ^ k) x) ∧ Ccw y ((T.loop y ^ k) x) (T.loop y x)) := fun ⟨h₀, h₁⟩ => by
      have := (T.ccw_zpow_loop_iff (p := y) (x := x) (i := 0) h.ne).1 h₀
      have := (T.ccw_zpow_loop_iff (p := y) (x := x) (i := k) (j := 1) h.ne).1 (by rwa [zpow_one])
      omega
    have next := outside (k + 1)
    rw [zpow_add_one, Perm.mul_apply] at next
    by_picture [turn, outside k, next]
  have same : T.SameArc (x, y) (T.loop y x, y) := ⟨_, T.loop_mem y, rfl, T.loop_apply_self y⟩
  have h₁ : ¬ Linked x y (δ x) (δ y) := h.apart δ hδ
  have h₂ : ¬ Linked (T.loop y x) y (δ x) (δ y) := h.apart.congr same (.refl _) δ hδ
  have h₃ : ¬ Linked x y (δ (T.loop y x)) (δ y) := h.apart.congr (.refl _) same δ hδ
  have h₄ : ¬ Linked (T.loop y x) y (δ (T.loop y x)) (δ y) := h.apart.congr same same δ hδ
  have n₁ : δ (T.loop y x) ≠ y := ne _ (mul_mem hδ (T.loop_mem y))
  have n₂ : x ≠ δ y := mt Perm.inv_eq_iff_eq.2 (ne _ (inv_mem hδ))
  have n₃ : T.loop y x ≠ δ y := mt Perm.inv_eq_iff_eq.2 (ne _ (mul_mem (inv_mem hδ) (T.loop_mem y)))
  by_picture [turn, fixed, n₂, n₃, ne δ hδ, h₁, h₂, n₁, h₃, h₄]

/-- A peripheral loop is like an axis that has only its cusp on one side. -/
theorem mem_leftOf_loop_inv (ne : x ≠ y) : x ∈ leftOf (T.loop y)⁻¹ := by
  have before : Ccw y ((T.loop y)⁻¹ x) x := by simpa using (T.ccw_zpow_loop_iff (i := -1) (j := 0) ne).2 (by omega)
  show Ccw _ _ (T.loop y x)
  by_picture [before, T.ccw_loop ne]

/-- The loop around the far end runs beside the arc that goes around that end. -/
theorem IsArc.runsBeside_loop (h : T.IsArc (x, y)) (ne : ∀ δ ∈ T.deck, δ x ≠ y) : T.RunsBeside (T.loop y)⁻¹ x := by
  have mem := inv_mem (T.loop_mem y)
  have fixed : (T.loop y)⁻¹ y = y := Perm.inv_eq_iff_eq.2 (T.loop_apply_self y).symm
  have after : Ccw y x (T.loop y x) := T.ccw_loop h.ne
  have before : Ccw y ((T.loop y)⁻¹ x) x := by simpa using (T.ccw_zpow_loop_iff (i := -1) (j := 0) h.ne).2 (by omega)
  refine ⟨mem, (h.around ne).swap.congr ⟨_, mem, by simp, rfl⟩, Ccw.rotate (mem_leftOf_loop_inv h.ne), ?_⟩
  have twice := mul_mem (T.loop_mem x) (T.loop_mem y)
  have swap : (T.loop y)⁻¹ x ≠ T.loop x (T.loop y x) := fun eq =>
    before.ne₂₃ (eq_of_deck_swap twice (by simp [T.loop_apply_self]) eq.symm)
  have moved := preservesOrder_of_mem (T.loop_mem x) after
  have apart := h.apart.congr (a' := ((T.loop y)⁻¹ x, y)) ⟨_, mem, rfl, fixed⟩ (.refl _)
  have h₁ := apart _ (T.loop_mem x)
  have h₂ := apart _ twice
  have h₃ := h.apart _ twice
  have n₁ := ne _ twice
  have n₂ : (T.loop y)⁻¹ x ≠ T.loop x y := mt Perm.inv_eq_iff_eq.2 (ne _ (mul_mem (inv_mem (T.loop_mem x)) mem))
  simp only [Perm.mul_apply, T.loop_apply_self, inv_inv] at moved h₁ h₂ h₃ n₁ ⊢
  by_picture [before, T.ccw_loop (p := x) (x := y) h.ne.symm, h₁, n₂, moved, h₂, h₃, n₁, swap]

namespace RunsBeside

variable (h : T.RunsBeside γ x)
include h

theorem conj (hφ : IsLift T T' φ) : T'.RunsBeside (φ * γ * φ⁻¹) (φ x) where
  mem := hφ.conj_mem h.mem
  isArc := by simpa [smul_chord] using h.isArc.map hφ
  ccw := by simpa using hφ.ccw h.ccw
  ccw_loop := by simpa [hφ.loop_apply] using hφ.ccw h.ccw_loop

/-- The path on the other side of the arc, in the other direction. -/
theorem other : T.RunsBeside (γ⁻¹ * T.loop x) x := by
  have fixed := T.loop_apply_self x
  refine ⟨mul_mem (inv_mem h.mem) (T.loop_mem x), h.isArc.swap.congr ⟨γ⁻¹, inv_mem h.mem, by simp, by simp [fixed]⟩, ?_,
    by simpa [fixed] using h.ccw⟩
  rw [← (preservesOrder_of_mem (T.loop_mem x)).ccw_iff]
  simpa [fixed] using h.ccw_loop

/-- The path on the other side, based at the other end of the arc. -/
theorem reverse : T.RunsBeside (γ * (T.loop x)⁻¹)⁻¹ (γ x) := by simpa using h.other.conj (.of_mem h.mem)

theorem mem_leftOf : x ∈ leftOf γ := h.ccw.rotate.rotate

/-- The angle at `x`, with its sides, meets none of its images. -/
theorem eq_one (hδ : δ ∈ T.deck) (fixed : δ x = x) (inside : ¬ Ccw (γ x) y (γ⁻¹ x))
    (inside' : ¬ Ccw (γ x) (δ y) (γ⁻¹ x)) : δ = 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hδ fixed
  have nonpos {y : Cusp} (k : ℤ) (inside : ¬ Ccw (γ x) y (γ⁻¹ x)) (inside' : ¬ Ccw (γ x) ((T.loop x ^ k) y) (γ⁻¹ x)) :
      k < 1 := by
    have order := preservesOrder_of_mem (T.loop_mem x)
    have later : Ccw x (γ⁻¹ x) y ∨ γ⁻¹ x = y := by by_picture [h.ccw, inside]
    rw [← order.ccw_iff, ← (T.loop x).injective.eq_iff, T.loop_apply_self] at later
    rw [← T.ccw_zpow_loop_iff (p := x) (x := y) fun eq => inside (eq ▸ h.mem_leftOf), zpow_one]
    by_picture [h.ccw, h.ccw_loop, later, inside']
  have := nonpos k inside inside'
  have := nonpos (-k) inside' (by simpa using inside)
  simp [show k = 0 by omega]

/-- The arc determines the path. -/
theorem unique (h' : T.RunsBeside β x) (eq : γ x = β x) : γ = β := by
  wlog inside : ¬ Ccw (γ x) (β⁻¹ x) (γ⁻¹ x) generalizing β γ
  · exact (this h' h eq.symm (eq ▸ (not_not.1 inside).asymm)).symm
  exact (inv_mul_eq_one.1 (h.eq_one (y := γ⁻¹ x) (mul_mem (inv_mem h'.mem) h.mem) (by simp [eq]) not_ccw_self_right
    (by simpa using inside))).symm

/-- The path goes around only once, since otherwise the arc would cross its image under the root. -/
private theorem primitive {n : ℕ} (hδ : δ ∈ T.deck) (eq : δ ^ n = γ)
    (clockwise : ∀ i j : ℕ, i < j → Ccw y ((δ ^ j) x) ((δ ^ i) x)) : n = 1 := by
  have pos : n ≠ 0 := fun zero => h.isArc.ne (by simp [← eq, zero])
  by_contra ne
  have apart : ¬ Linked ((δ ^ 0) x) ((δ ^ n) x) ((δ ^ 1) x) ((δ ^ (n + 1)) x) := by
    simpa [pow_succ', eq] using h.isArc.apart δ hδ
  by_picture [clockwise 0 1 (by omega), clockwise 1 n (by omega), clockwise n (n + 1) (by omega), apart]

/-- If the path fixes a cusp, it is the clockwise loop around that cusp. -/
theorem eq_loop_inv (fixed : γ y = y) : γ = (T.loop y)⁻¹ := by
  have ne : x ≠ y := fun eq => h.isArc.ne (eq ▸ fixed.symm)
  have order (i j : ℤ) := (T.ccw_zpow_loop_iff (i := i) (j := j) ne).2
  obtain ⟨k, rfl⟩ := exists_eq_zpow_loop h.mem fixed
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n := Int.exists_eq_neg_ofNat <| not_lt.1 fun pos =>
    have after : Ccw y x ((T.loop y ^ k) x) := order 0 k pos
    have before : Ccw y ((T.loop y ^ k)⁻¹ x) x := zpow_neg (T.loop y) k ▸ order (-k) 0 (by omega)
    by by_picture [after, before, h.ccw]
  simp [h.primitive (n := n) (y := y) (inv_mem (T.loop_mem y)) (by simp) fun i j lt => by
    simpa using order (-j) (-i) (by omega)]

/-- A chord that crosses the curve crosses the chain or ends on it. -/
theorem of_separates (ne : ∀ z, γ z ≠ z) (left : a.1 ∈ leftOf γ) (right : a.2 ∉ leftOf γ) :
    ∃ k : ℤ, a.1 = (γ ^ k) x ∨ Linked a.1 a.2 ((γ ^ k) x) ((γ ^ k) (γ x)) :=
  (isHyperbolic h.mem ne).exists_linked_left h.mem_leftOf left right

/-- The path crosses no lift of the arc. -/
theorem not_separates (ne : ∀ z, γ z ≠ z) (hδ : δ ∈ T.deck) : ¬ Separates γ (δ x) (δ (γ x)) := by
  have axis := isHyperbolic h.mem ne
  -- A lift of the arc that leaves the chain does not leave it inside the angle.
  have stays {δ y} (hδ : δ ∈ T.deck) (apart : T.Apart (x, y) (x, γ x)) (side : ¬ Ccw (γ x) y (γ⁻¹ x))
      (hy : y ∈ leftOf γ) (left : δ x ∈ leftOf γ) : δ y ∈ leftOf γ := by
    by_contra right
    obtain ⟨k, eq | linked⟩ := axis.exists_linked_left h.mem_leftOf left right
    · have right : ((γ ^ k)⁻¹ * δ) y ∉ leftOf γ := by rwa [← zpow_neg, Perm.mul_apply, axis.zpow_apply_mem_leftOf]
      refine right (h.eq_one (δ := (γ ^ k)⁻¹ * δ) (mul_mem (inv_mem (zpow_mem h.mem k)) hδ) (by simp [eq]) side ?_ ▸ hy)
      have before := axis.ccw_left (axis.inv_apply_mem_leftOf.2 h.mem_leftOf) right
      rw [← Perm.mul_apply γ, mul_inv_cancel, Perm.one_apply] at before
      by_picture [axis.ccw_left h.mem_leftOf right, before]
    · exact apart.congr (a' := (δ x, δ y)) ⟨δ, hδ, rfl, rfl⟩ (.refl _) _ (zpow_mem h.mem k) linked
  refine not_not.2 ⟨stays hδ h.isArc.apart not_ccw_self_left (axis.apply_mem_leftOf.2 h.mem_leftOf), fun left => ?_⟩
  simpa using stays (y := γ⁻¹ x) (mul_mem hδ h.mem)
    (h.isArc.apart.swap_left.congr ⟨γ⁻¹, inv_mem h.mem, by simp, rfl⟩ (.refl _)) not_ccw_self_right
    (axis.inv_apply_mem_leftOf.2 h.mem_leftOf) left

/-- The path is a curve, unless it is a peripheral loop. -/
theorem isCurve (ne : ∀ z, γ z ≠ z) : T.IsCurve γ := by
  have axis := isHyperbolic h.mem ne
  refine ⟨h.mem, ne, fun δ hδ n eq => ?_, fun δ hδ crosses => ?_⟩
  · have root := isHyperbolic hδ fun z fixed => ne z (eq ▸ Perm.pow_apply_eq_self_of_apply_eq_self fixed n)
    have left := h.mem_leftOf
    rw [← eq, root.leftOf_pow (Nat.pos_of_ne_zero fun zero => ne x (by simp [← eq, zero]))] at left
    obtain ⟨y, right⟩ := root.exists_right
    exact h.primitive (y := y) hδ eq fun i j lt => by simpa using (root.ccw_zpow_left left right).2 (Int.ofNat_lt.2 lt)
  · obtain ⟨k, separates⟩ := crosses.exists_separates axis ((IsLift.of_mem hδ).conj_mem h.mem) (δ x)
    exact h.not_separates ne (mul_mem hδ (zpow_mem h.mem k)) (by simpa [conj_zpow] using separates)

/-- An axis that crosses no lift of the arc, and that separates `x` from a cusp on the right of the curve, lies on the
right of the curve. -/
theorem leftOf_inv_subset (ne : ∀ z, γ z ≠ z) (hβ : IsHyperbolic β)
    (apart : ∀ δ ∈ T.deck, ¬ Separates β (δ x) (δ (γ x))) (hx : x ∉ leftOf β) (hy : y ∈ leftOf β) (hy' : y ∉ leftOf γ) :
    leftOf β ⊆ leftOf γ⁻¹ := fun z hz => (isHyperbolic h.mem ne).mem_leftOf_inv.2 fun left => by
  have chain (k : ℤ) := mt (zpow_apply_mem_leftOf_iff (fun k => apart _ (zpow_mem h.mem k)) k).1 hx
  obtain ⟨k, eq | linked⟩ := (isHyperbolic h.mem ne).exists_linked_left h.mem_leftOf left hy'
  exacts [chain k (eq ▸ hz), hβ.not_linked hz hy (chain k) (by simpa [zpow_add_one] using chain (k + 1)) linked]

/-- A simple arc that leaves `x` inside the angle crosses the curve, or ends at the puncture inside the loop. -/
theorem notMem_leftOf (arc : T.IsArc (x, z)) (inside : Ccw (γ⁻¹ x) z (γ x)) : z ∉ leftOf γ := by
  intro (left : Ccw _ _ _)
  have h₁ : ¬ Linked x z (γ x) (γ z) := arc.apart γ h.mem
  have h₂ : ¬ Linked x z (γ⁻¹ x) (γ⁻¹ z) := arc.apart _ (inv_mem h.mem)
  by_picture [h.ccw, inside, h₁, h₂, left]

/-- So any simple arc from `x` is the given arc in one of its directions, or leaves the pair of pants around it. -/
theorem exists_of_isArc (arc : T.IsArc (x, z)) : ∃ δ ∈ T.deck, δ x = x ∧ ∃ β, (β = γ ∨ β = γ⁻¹ * T.loop x) ∧
    (δ z = β⁻¹ x ∨ δ z ∉ leftOf β) := by
  have other := h.other
  obtain ⟨k, floor⟩ := T.exists_floor_loop other.ccw.ne₁₂.symm (y := z) arc.ne.symm
  have mem := zpow_mem (T.loop_mem x) (-k)
  have fixed := T.zpow_loop_apply_self x (-k)
  refine ⟨_, mem, fixed, ?_⟩
  replace arc : T.IsArc (x, (T.loop x ^ (-k)) z) := arc.congr ⟨_, mem, fixed, rfl⟩
  simp only [← (preservesOrder_of_mem mem).ccw_iff (x := x) (y := z), fixed] at floor
  generalize (T.loop x ^ (-k)) z = w at *
  replace floor : ¬ Ccw x w ((γ⁻¹ * T.loop x)⁻¹ x) ∧ Ccw x w (γ x) := by simpa [zpow_add_one] using floor
  have inside := other.notMem_leftOf arc
  have ccw := other.ccw
  rw [Perm.mul_apply γ⁻¹, T.loop_apply_self] at inside ccw
  obtain first | second : (w = γ⁻¹ x ∨ Ccw (γ⁻¹ x) w (γ x)) ∨
      w = (γ⁻¹ * T.loop x)⁻¹ x ∨ Ccw ((γ⁻¹ * T.loop x)⁻¹ x) w (γ⁻¹ x) := by by_picture [h.ccw, ccw, floor]
  exacts [⟨γ, .inl rfl, first.imp_right (h.notMem_leftOf arc)⟩, ⟨_, .inr rfl, second.imp_right inside⟩]

end RunsBeside

/-- A curve that crosses an arc crosses one of the two paths beside it (Section 6.1). Otherwise the lift that is nearest
to `x` would wind all the way around `x`. -/
theorem IsCurve.exists_crosses_of_separates (hβ : T.IsCurve β) (hδ : δ ∈ T.deck) (h : Separates β x (δ x)) :
    ∃ β', T.SameCurve β β' ∧ (Crosses β' δ ∨ Crosses β' (δ * (T.loop x)⁻¹)) := by
  have hR := hβ.isCurveSystem
  have self : β ∈ T.saturate {β} := subset_saturate rfl
  obtain ⟨γ, ⟨mem, left, right⟩, nearest⟩ := (hR.finite_between (δ x) x).exists_maximalFor leftOf _ <| by
    by_cases left : δ x ∈ leftOf β
    · exact ⟨β, self, left, fun mem => h (iff_of_true mem left)⟩
    · exact ⟨β⁻¹, hR.inv_mem β self, by simp_all [hβ.isHyperbolic.mem_leftOf_inv, Separates]⟩
  have curve := hR.isCurve γ mem
  suffices Crosses γ δ ∨ Crosses γ (δ * (T.loop x)⁻¹) by
    obtain ⟨_, rfl, same | same⟩ := mem
    exacts [⟨γ, same, this⟩, ⟨γ⁻¹, by simpa using same.inv, by simpa only [crosses_inv_left]⟩]
  by_contra! apart
  have back {ε} (hε : ε ∈ T.deck) (eq : ε x = δ x) (apart : ¬ Crosses γ ε) : ε⁻¹ x ∈ leftOf γ := by
    by_contra right'
    have side {z} : z ∈ leftOf (ε⁻¹ * γ⁻¹ * ε⁻¹⁻¹) ↔ ε z ∉ leftOf γ := by
      rw [mem_leftOf_conj (preservesOrder_of_mem hε).inv, inv_inv, curve.isHyperbolic.mem_leftOf_inv]
    by_cases next : ε (δ x) ∈ leftOf γ
    · obtain ⟨k, rfl⟩ := curve.exists_zpow_of_not_crosses hε apart left next right' (by simpa using right)
      exact right ((curve.isHyperbolic.zpow_apply_mem_leftOf k).1 (eq ▸ left))
    have mem' := hR.conj_mem _ (hR.inv_mem γ mem) _ (inv_mem hε)
    have hx := mt (side (z := x)).1 (not_not.2 (eq ▸ left))
    exact right' ((hR.subset_total mem mem' left (side.2 next) right hx).elim (nearest ⟨mem', side.2 next, hx⟩) id
      (side.2 (by simpa using right)))
  refine curve.loop_apply_notMem (back hδ rfl apart.1) right one_ne_zero ?_
  simpa using back (mul_mem hδ (inv_mem (T.loop_mem x)))
    (congrArg δ (Perm.inv_eq_iff_eq.2 (T.loop_apply_self x).symm)) apart.2

/-- Every curve is crossed by another. -/
theorem IsCurve.exists_crosses (h : T.IsCurve γ) : ∃ β, T.IsCurve β ∧ Crosses γ β := by
  obtain ⟨x, y, edge, hx, hy⟩ := h.isHyperbolic.exists_farey
  obtain ⟨δ, hδ, arc, right⟩ : ∃ δ ∈ T.deck, T.IsArc (x, δ x) ∧ δ x ∉ leftOf γ := by
    by_cases! same : ∃ δ ∈ T.deck, δ x = y
    · exact same.imp fun δ ⟨hδ, eq⟩ => ⟨hδ, eq ▸ ⟨isArc_of_farey edge, hy⟩⟩
    · exact ⟨_, T.loop_mem y, IsArc.around (isArc_of_farey edge) same,
        by simpa using h.loop_apply_notMem hx hy one_ne_zero⟩
  obtain ⟨β, beside, eq⟩ := arc.exists_runsBeside hδ
  obtain ⟨_, ⟨ε, hε, rfl⟩, crosses⟩ :=
    h.exists_crosses_of_separates (x := x) beside.mem fun same => right (eq ▸ same.1 hx)
  obtain ⟨β, z, beside, crosses⟩ : ∃ β z, T.RunsBeside β z ∧ Crosses (ε * γ * ε⁻¹) β :=
    crosses.elim (⟨_, _, beside, ·⟩) fun c => ⟨_, _, beside.reverse, crosses_inv_right.2 c⟩
  refine ⟨_, (beside.isCurve (crosses.symm.apply_ne beside.mem)).conj (.of_mem (inv_mem hε)), ?_⟩
  rw [← crosses_conj (preservesOrder_of_mem hε)]
  simpa [mul_assoc] using crosses

end Triangulation

end MappingClasses
