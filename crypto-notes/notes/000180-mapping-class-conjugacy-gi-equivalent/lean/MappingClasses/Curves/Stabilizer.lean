import MappingClasses.Curves.Axes
import MappingClasses.Arcs.Crossings

/-!
# The lifts of a closed geodesic

Two arcs cross only finitely often. It follows that the lifts of a closed geodesic are locally finite, and that the deck
transformations that keep one of them form a cyclic group. So a lift of a curve can be recovered from the cusps on its
left. We then decide whether a deck transformation crosses a curve from how it moves the sides of that curve.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {α β γ δ φ : Perm Cusp} {x y : Cusp}

namespace Triangulation

/-! ## Lifts of one curve -/

theorem SameCurve.refl (γ : Perm Cusp) : T.SameCurve γ γ := ⟨1, one_mem _, by simp⟩

theorem SameCurve.symm (h : T.SameCurve γ β) : T.SameCurve β γ := by
  obtain ⟨δ, mem, rfl⟩ := h
  exact ⟨δ⁻¹, inv_mem mem, by simp [mul_assoc]⟩

theorem SameCurve.trans (h : T.SameCurve γ β) (h' : T.SameCurve β α) : T.SameCurve γ α := by
  obtain ⟨δ, mem, rfl⟩ := h
  obtain ⟨ε, mem', rfl⟩ := h'
  exact ⟨ε * δ, mul_mem mem' mem, by simp [mul_assoc]⟩

theorem SameCurve.inv (h : T.SameCurve γ β) : T.SameCurve γ⁻¹ β⁻¹ := by
  obtain ⟨δ, mem, rfl⟩ := h
  exact ⟨δ, mem, conj_inv.symm⟩

theorem SameCurve.conj (h : T.SameCurve γ β) (hφ : IsLift T T' φ) : T'.SameCurve (φ * γ * φ⁻¹) (φ * β * φ⁻¹) := by
  obtain ⟨δ, mem, rfl⟩ := h
  exact ⟨_, hφ.conj_mem mem, by simp [mul_assoc]⟩

theorem SameCurve.mem (h : T.SameCurve γ β) (mem : γ ∈ T.deck) : β ∈ T.deck :=
  let ⟨_, hδ, eq⟩ := h
  eq ▸ (IsLift.of_mem hδ).conj_mem mem

theorem IsCurve.inv (h : T.IsCurve γ) : T.IsCurve γ⁻¹ where
  mem := inv_mem h.mem
  apply_ne := h.isHyperbolic.inv.apply_ne
  primitive δ mem n eq := h.primitive δ⁻¹ (inv_mem mem) n (by rw [inv_pow, eq, inv_inv])
  simple δ mem := by
    rw [← conj_inv, crosses_inv_left, crosses_inv_right]
    exact h.simple δ mem

/-- Classes take curves to curves. -/
theorem IsCurve.conj (h : T.IsCurve γ) (hφ : IsLift T T' φ) : T'.IsCurve (φ * γ * φ⁻¹) where
  mem := hφ.conj_mem h.mem
  apply_ne x fixed := h.apply_ne (φ⁻¹ x) (Perm.eq_inv_iff_eq.2 fixed)
  primitive δ mem n eq := h.primitive _ (hφ.inv.conj_mem mem) n (by rw [conj_pow, eq]; simp [mul_assoc])
  simple δ mem := by
    simpa [mul_assoc] using mt (crosses_conj hφ.preservesOrder).1 (h.simple _ (hφ.inv_conj_mem mem))

theorem SameCurve.isCurve (h : T.SameCurve γ β) (hγ : T.IsCurve γ) : T.IsCurve β :=
  let ⟨_, hδ, eq⟩ := h
  eq ▸ hγ.conj (.of_mem hδ)

/-- Every crossing of an arc with a closed geodesic comes from a crossing with an arc that follows the geodesic for two
periods. -/
theorem SameCurve.exists_crosser (same : T.SameCurve γ β) (mem : γ ∈ T.deck) (h : IsHyperbolic γ)
    (separates : Separates β x y) (b : Cusp) : ∃ δ ∈ T.crossers (γ⁻¹ b, γ b) (x, y), δ⁻¹ * γ * δ = β := by
  obtain ⟨δ, hδ, rfl⟩ := same
  simp only [Separates, mem_leftOf_conj (preservesOrder_of_mem hδ)] at separates
  obtain ⟨k, linked⟩ := h.exists_linked_of_separates separates b
  exact ⟨γ ^ k * δ⁻¹, ⟨mul_mem (zpow_mem mem k) (inv_mem hδ), linked⟩,
    by simp [mul_assoc, (Commute.self_zpow γ k).left_comm]⟩

/-- A chord crosses only finitely many lifts of a closed geodesic. -/
theorem finite_separates (mem : γ ∈ T.deck) (h : IsHyperbolic γ) (x y : Cusp) :
    {β | T.SameCurve γ β ∧ Separates β x y}.Finite := by
  refine ((T.finite_crossers (γ⁻¹ ⊤, γ ⊤) (x, y)).image fun δ => δ⁻¹ * γ * δ).subset fun β ⟨same, separates⟩ => ?_
  exact same.exists_crosser mem h separates ⊤

/-! ## The stabilizer of an axis -/

/-- A peripheral loop keeps no axis, since its powers carry every cusp all the way round. -/
private theorem eq_one_of_keeps (h : IsHyperbolic γ) (hδ : δ ∈ T.deck)
    (keeps : ∀ (k : ℤ) x, (δ ^ k) x ∈ leftOf γ ↔ x ∈ leftOf γ) (hy : y ∉ leftOf γ) (fixed : δ y = y) : δ = 1 := by
  obtain ⟨k, rfl⟩ := exists_eq_zpow_loop hδ fixed
  obtain ⟨x, hx⟩ := h.exists_left
  by_contra nontrivial
  have pos : 0 < k * k := mul_self_pos.2 fun zero => nontrivial (by simp [zero])
  have left (i : ℤ) : (T.loop y ^ (k * (k * i))) x ∈ leftOf γ := by rwa [zpow_mul, keeps]
  obtain ⟨j, floor⟩ := T.exists_floor_loop (ne_of_mem_of_not_mem hx hy) (h.apply_ne y)
  have order (i j : ℤ) := (T.ccw_zpow_loop_iff (i := i) (j := j) (ne_of_mem_of_not_mem hx hy)).2
  have large : |j| + 2 ≤ k * (k * (|j| + 2)) := mul_assoc k k _ ▸ le_mul_of_one_le_left (by positivity) pos
  have below := order (k * (k * -(|j| + 2))) j (by have := neg_abs_le j; simp only [mul_neg]; omega)
  have above := floor.2.trans (order (j + 1) (k * (k * (|j| + 2))) (by have := le_abs_self j; omega))
  by_picture [below, floor.1, above, h.not_linked (left (-(|j| + 2))) (left (|j| + 2)) hy (mt h.apply_mem_leftOf.1 hy)]

open scoped Pointwise in
/-- The deck transformations that keep an axis and its sides are the powers of one of them. -/
theorem exists_root (mem : γ ∈ T.deck) (h : IsHyperbolic γ) : ∃ τ ∈ T.deck, ∃ n : ℕ, 0 < n ∧ τ ^ n = γ ∧
    ∀ δ ∈ T.deck, (∀ x, δ x ∈ leftOf γ ↔ x ∈ leftOf γ) → ∃ k : ℤ, δ = τ ^ k := by
  let H := T.deck ⊓ MulAction.stabilizer (Perm Cusp) (leftOf γ)
  have sides {δ} (hδ : δ ∈ H) : ∀ x, δ x ∈ leftOf γ ↔ x ∈ leftOf γ := MulAction.mem_stabilizer_set.1 hδ.2
  obtain ⟨x, y, -, hx, hy⟩ := h.exists_farey
  have right {δ} (hδ : δ ∈ H) : δ y ∉ leftOf γ := mt (sides hδ y).1 hy
  have ne {δ} (hδ : δ ∈ H) : δ y ≠ x := fun eq => right hδ (eq ▸ hx)
  -- The group keeps the order of the right side, and its orbits there are discrete.
  have mono {ε δ δ'} (hε : ε ∈ H) (hδ : δ ∈ H) (hδ' : δ' ∈ H) (lt : Ccw x (δ y) (δ' y)) : Ccw x (ε (δ y)) (ε (δ' y)) :=
    h.ccw_from_left ((sides hε x).2 hx) hx (right (mul_mem hε hδ)) (right (mul_mem hε hδ'))
      (preservesOrder_of_mem hε.1 lt)
  have finite {δ} (hδ : δ ∈ H) : {ε | ε ∈ H ∧ Ccw x y (ε y) ∧ ¬ Ccw x (δ y) (ε y)}.Finite :=
    (T.finite_crossers (y, γ (δ y)) (x, y)).subset fun ε ⟨hε, after, before⟩ => ⟨hε.1, by
      show Linked y (γ (δ y)) (ε x) (ε y)
      have left := (sides hε x).2 hx
      have far := mt h.apply_mem_leftOf.1 (right hδ)
      by_picture [after, before, h.ccw_right hx (right hδ), h.not_linked hx left hy far, ne_of_mem_of_not_mem left hy,
        ne_of_mem_of_not_mem left far]⟩
  -- So one of its members moves `y` forward by the least amount, and division with remainder shows that it generates.
  have self : γ ∈ H := ⟨mem, MulAction.mem_stabilizer_set.2 fun _ => h.apply_mem_leftOf⟩
  obtain ⟨τ, ⟨hτ, pos, le⟩, least⟩ := (finite self).exists_minimalFor (fun ε : Perm Cusp => {z | Ccw x z (ε y)}) _
    ⟨γ, self, h.ccw_right hx hy, not_ccw_self_right⟩
  have power {δ} (hδ : δ ∈ H) (nonneg : ¬ Ccw x (δ y) y) : ∃ n : ℕ, τ ^ n = δ := by
    by_contra! none
    -- If `δ` is no power of `τ`, then no power overtakes it, as the remainder would move `y` less than `τ` does.
    have below (n : ℕ) : ¬ Ccw x (δ y) ((τ ^ n) y) := by
      induction n with
      | zero => exact nonneg
      | succ n ih =>
        intro lt
        have rest := mul_mem (inv_mem (pow_mem hτ n)) hδ
        have lt : Ccw x (((τ ^ n)⁻¹ * δ) y) (τ y) := by
          simpa [pow_succ] using mono (inv_mem (pow_mem hτ n)) hδ (pow_mem hτ _) lt
        obtain neg | fixed | pos := ccw_trichotomy (ne rest) (ne (one_mem H))
        · exact ih (by simpa using mono (pow_mem hτ n) rest (one_mem H) neg)
        · exact none n (inv_mul_eq_one.1 (eq_one_of_keeps h rest.1 (fun k => sides (zpow_mem rest k)) hy fixed))
        · exact not_ccw_self_right
            (least ⟨rest, pos, fun gt => le (gt.trans lt)⟩ (fun _ (hz : Ccw _ _ _) => hz.trans lt) lt)
    -- But the powers are all different, and only finitely many can stay behind `δ`.
    have increasing (i n : ℕ) : Ccw x ((τ ^ i) y) ((τ ^ (i + n + 1)) y) := by
      induction n with
      | zero => exact mono (pow_mem hτ i) (one_mem H) hτ pos
      | succ n ih => exact ih.trans (mono (pow_mem hτ (i + n + 1)) (one_mem H) hτ pos)
    obtain ⟨i, j, lt, eq⟩ := (finite hδ).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => τ ^ (n + 1))
      fun n => by exact ⟨pow_mem hτ _, by simpa using increasing 0 n, below _⟩
    exact (increasing (i + 1) (j - i - 1)).ne₂₃ (by rw [eq, show i + 1 + (j - i - 1) = j by omega])
  obtain ⟨n, eq⟩ := power self (h.ccw_right hx hy).asymm
  refine ⟨τ, hτ.1, n, Nat.pos_of_ne_zero fun zero => h.apply_ne x (by simp [← eq, zero]), eq, fun δ mem keeps => ?_⟩
  have hδ : δ ∈ H := ⟨mem, MulAction.mem_stabilizer_set.2 keeps⟩
  by_cases neg : Ccw x (δ y) y
  · obtain ⟨n, eq⟩ := power (inv_mem hδ) (by simpa using (mono (inv_mem hδ) hδ (one_mem H) neg).asymm)
    exact ⟨-n, by simp [eq]⟩
  · obtain ⟨n, eq⟩ := power hδ neg
    exact ⟨n, by simp [eq]⟩

/-- No deck transformation exchanges the sides of an axis, since its orbits would alternate between them. -/
theorem leftOf_conj_ne_inv (h : IsHyperbolic γ) (hδ : δ ∈ T.deck) : leftOf (δ * γ * δ⁻¹) ≠ leftOf γ⁻¹ := fun eq => by
  have swaps (x : Cusp) : δ x ∉ leftOf γ ↔ x ∈ leftOf γ := by
    rw [← h.mem_leftOf_inv, ← eq, apply_mem_leftOf_conj (preservesOrder_of_mem hδ)]
  have axis := T.isHyperbolic hδ fun x fixed => by simpa [fixed] using swaps x
  obtain ⟨x, y, -, hx, hy⟩ := axis.exists_farey
  wlog left : y ∈ leftOf γ generalizing y
  · exact this (δ y) (mt axis.apply_mem_leftOf.1 hy) (not_not.1 (mt (swaps y).1 left))
  have left' := not_not.1 (mt (swaps _).1 ((swaps y).2 left))
  have hy' := mt axis.apply_mem_leftOf.1 hy
  by_picture [axis.ccw_right hx hy, axis.ccw_right hx hy', axis.ccw_right hx (mt axis.apply_mem_leftOf.1 hy'),
    h.not_linked left left' ((swaps _).2 left) ((swaps _).2 left')]

/-- A curve generates the stabilizer of its axis. -/
theorem IsCurve.exists_zpow (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (keeps : ∀ x, δ x ∈ leftOf γ ↔ x ∈ leftOf γ) :
    ∃ k : ℤ, δ = γ ^ k := by
  obtain ⟨τ, mem, n, -, eq, all⟩ := exists_root h.mem h.isHyperbolic
  obtain rfl : τ = γ := by rwa [h.primitive τ mem n eq, pow_one] at eq
  exact all δ hδ keeps

theorem IsCurve.exists_zpow_of_leftOf_eq (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (eq : leftOf (δ * γ * δ⁻¹) = leftOf γ) :
    ∃ k : ℤ, δ = γ ^ k :=
  h.exists_zpow hδ fun x => by rw [← apply_mem_leftOf_conj (x := x) (preservesOrder_of_mem hδ), eq]

theorem IsCurve.exists_zpow_of_conj_eq (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (eq : δ * γ * δ⁻¹ = γ) :
    ∃ k : ℤ, δ = γ ^ k :=
  h.exists_zpow_of_leftOf_eq hδ (congrArg leftOf eq)

/-- A lift of a curve is determined by its left side. -/
theorem IsCurve.eq_of_leftOf_eq (h : T.IsCurve γ) (hβ : T.IsCurve β) (eq : leftOf γ = leftOf β) : γ = β := by
  obtain ⟨k, rfl⟩ := h.exists_zpow hβ.mem fun x => eq ▸ hβ.isHyperbolic.apply_mem_leftOf
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simp [hβ.primitive γ h.mem n (by simp)]
  · obtain rfl := hβ.primitive γ⁻¹ h.inv.mem n (by simp)
    exact absurd (by simpa using eq) (leftOf_conj_ne_inv h.isHyperbolic (one_mem T.deck))

/-- No curve is its own reverse. -/
theorem IsCurve.not_sameCurve_inv (h : T.IsCurve γ) : ¬ T.SameCurve γ γ⁻¹ :=
  fun ⟨_, mem, eq⟩ => leftOf_conj_ne_inv h.isHyperbolic mem (congrArg leftOf eq)

/-- Curves with a common power are equal, up to their direction. -/
theorem IsCurve.eq_of_zpow_eq (h : T.IsCurve γ) (hβ : T.IsCurve β) {i j : ℤ} (hi : i ≠ 0) (eq : γ ^ i = β ^ j) :
    γ = β ∧ i = j ∨ γ = β⁻¹ ∧ i = -j := by
  have side {γ} (h : IsHyperbolic γ) {i : ℤ} (hi : i ≠ 0) :
      leftOf γ = leftOf (γ ^ i) ∨ leftOf γ⁻¹ = leftOf (γ ^ i) := by
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · exact .inl (by simpa using (h.leftOf_pow (n := n) (by omega)).symm)
    · exact .inr (by simpa using (h.inv.leftOf_pow (n := n) (by omega)).symm)
  have hj : j ≠ 0 := fun zero => hi (h.isHyperbolic.zpow_injective (by simp [eq, zero]))
  obtain rfl | rfl : γ = β ∨ γ = β⁻¹ := by
    obtain a | a := eq ▸ side h.isHyperbolic hi <;> obtain b | b := side hβ.isHyperbolic hj <;> rw [← b] at a
    exacts [.inl (h.eq_of_leftOf_eq hβ a), .inr (h.eq_of_leftOf_eq hβ.inv a),
      .inr (inv_eq_iff_eq_inv.1 (h.inv.eq_of_leftOf_eq hβ a)), .inl (inv_inj.1 (h.inv.eq_of_leftOf_eq hβ.inv a))]
  · exact .inl ⟨rfl, h.isHyperbolic.zpow_injective eq⟩
  · exact .inr ⟨rfl, h.isHyperbolic.zpow_injective (by simpa using eq)⟩

/-! ## How a deck transformation moves a curve -/

/-- If `δ` crosses an axis, then the left side of the axis meets its image under `δ`. -/
theorem _root_.MappingClasses.Crosses.exists_apply_mem (h : Crosses γ δ) (hγ : IsHyperbolic γ) (hδ : δ ∈ T.deck) :
    ∃ x, x ∈ leftOf γ ∧ δ x ∈ leftOf γ := by
  have axis := T.isHyperbolic hδ (h.symm.apply_ne hδ)
  obtain ⟨⟨a, ha, left⟩, ⟨b, hb, right⟩, -⟩ := (hγ.crosses_iff axis).1 h
  by_contra! none
  have before : Ccw a (δ⁻¹ b) b := by simpa using axis.ccw_right left (mt axis.inv_apply_mem_leftOf.1 right)
  have outside : δ⁻¹ b ∉ leftOf γ := fun mem => none _ mem (by simpa using hb)
  by_picture [before, axis.ccw_right left right, hγ.not_linked ha hb outside (none b hb)]

/-- If `δ` moves one side of a curve properly into itself, then it moves every cusp into that side in the end. Otherwise
infinitely many images of the curve would cross one chord. -/
theorem IsCurve.exists_pow_mem_leftOf (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (inside : leftOf (δ * γ * δ⁻¹) ⊂ leftOf γ)
    (y : Cusp) : ∃ n : ℕ, (δ ^ n) y ∈ leftOf γ := by
  by_contra! never
  have order := (preservesOrder_of_mem hδ).inv.pow
  have grows : StrictMono fun n : ℕ => leftOf (δ⁻¹ ^ n * γ * (δ⁻¹ ^ n)⁻¹) := strictMono_nat_of_lt_succ fun n => by
    rw [show δ⁻¹ ^ n * γ * (δ⁻¹ ^ n)⁻¹ = δ⁻¹ ^ (n + 1) * (δ * γ * δ⁻¹) * (δ⁻¹ ^ (n + 1))⁻¹ by
      simp [pow_succ, mul_assoc]]
    exact ⟨(leftOf_conj_subset (order _)).2 inside.1, mt (leftOf_conj_subset (order _)).1 inside.2⟩
  obtain ⟨x, hx⟩ := h.isHyperbolic.exists_left
  refine Set.infinite_of_injective_forall_mem (.of_comp (f := leftOf) grows.injective)
    (fun n => ?_) (finite_separates h.mem h.isHyperbolic x y)
  refine ⟨⟨_, pow_mem (inv_mem hδ) n, rfl⟩, fun same => never n ?_⟩
  simpa using (mem_leftOf_conj (order n)).1 (same.1 (grows.monotone n.zero_le (by simpa using hx)))

/-- Such a `δ` crosses the curve, since each of its orbits passes from one side of the curve to the other. -/
theorem IsCurve.crosses_of_ssubset (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (inside : leftOf (δ * γ * δ⁻¹) ⊂ leftOf γ) :
    Crosses γ δ := by
  have enters := h.exists_pow_mem_leftOf hδ inside
  have leaves := (h.conj (.of_mem hδ)).inv.exists_pow_mem_leftOf (inv_mem hδ) <| by
    rw [show δ⁻¹ * (δ * γ * δ⁻¹)⁻¹ * δ⁻¹⁻¹ = γ⁻¹ by simp [mul_assoc]]
    have image := (h.conj (.of_mem hδ)).isHyperbolic
    exact ⟨(h.isHyperbolic.leftOf_inv_subset image).2 inside.1, mt (image.leftOf_inv_subset h.isHyperbolic).1 inside.2⟩
  replace leaves (y : Cusp) : ∃ n : ℕ, (δ⁻¹ ^ n) y ∉ leftOf γ := (leaves y).elim fun n mem => ⟨n + 1, by
    rwa [(h.conj (.of_mem hδ)).isHyperbolic.mem_leftOf_inv, mem_leftOf_conj (preservesOrder_of_mem hδ),
      ← Perm.mul_apply, ← pow_succ'] at mem⟩
  have axis := T.isHyperbolic hδ fun y fixed => (leaves y).elim fun n right => (enters y).elim fun m left => right <| by
    rw [Perm.pow_apply_eq_self_of_apply_eq_self fixed] at left
    rwa [Perm.pow_apply_eq_self_of_apply_eq_self (Perm.inv_eq_iff_eq.2 fixed.symm)]
  have back (n : ℕ) (y : Cusp) : (δ⁻¹ ^ n) y ∈ leftOf δ ↔ y ∈ leftOf δ := by
    simpa using axis.zpow_apply_mem_leftOf (x := y) (-n)
  obtain ⟨x, y, -, hx, hy⟩ := axis.exists_farey
  exact (h.isHyperbolic.crosses_iff axis).2 ⟨(enters x).elim fun n mem => ⟨_, mem, (axis.pow_apply_mem_leftOf n).2 hx⟩,
    (enters y).elim fun n mem => ⟨_, mem, mt (axis.pow_apply_mem_leftOf n).1 hy⟩,
    (leaves x).elim fun n mem => ⟨_, mem, (back n x).2 hx⟩, (leaves y).elim fun n mem => ⟨_, mem, mt (back n y).1 hy⟩⟩

/-- If each side of a curve meets its image under `δ`, then `δ` runs along the curve or moves one of the sides properly
into itself. -/
private theorem IsCurve.zpow_or_ssubset (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (hx : x ∈ leftOf γ) (hx' : δ x ∈ leftOf γ)
    (hy : y ∉ leftOf γ) (hy' : δ y ∉ leftOf γ) :
    (∃ k : ℤ, δ = γ ^ k) ∨ leftOf (δ * γ * δ⁻¹) ⊂ leftOf γ ∨ leftOf γ ⊂ leftOf (δ * γ * δ⁻¹) := by
  refine (em (leftOf (δ * γ * δ⁻¹) = leftOf γ)).imp (h.exists_zpow_of_leftOf_eq hδ) fun ne => ?_
  rw [← apply_mem_leftOf_conj (preservesOrder_of_mem hδ)] at hx hy
  exact (h.isHyperbolic.subset_total (h.conj (.of_mem hδ)).isHyperbolic (h.simple δ hδ) hx' hx hy' hy).symm.imp
    (lt_of_le_of_ne · ne) (lt_of_le_of_ne · (Ne.symm ne))

/-- A deck transformation crosses a curve exactly when it moves one side of the curve properly into itself. -/
theorem IsCurve.crosses_iff_ssubset (h : T.IsCurve γ) (hδ : δ ∈ T.deck) :
    Crosses γ δ ↔ leftOf (δ * γ * δ⁻¹) ⊂ leftOf γ ∨ leftOf γ ⊂ leftOf (δ * γ * δ⁻¹) := by
  have axis := h.isHyperbolic
  refine ⟨fun crosses => ?_, fun nested => nested.elim (h.crosses_of_ssubset hδ) fun outside => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := crosses.exists_apply_mem axis hδ
    obtain ⟨y, hy, hy'⟩ := (crosses_inv_left.2 crosses).exists_apply_mem axis.inv hδ
    refine (h.zpow_or_ssubset hδ hx hx' (axis.mem_leftOf_inv.1 hy) (axis.mem_leftOf_inv.1 hy')).resolve_left ?_
    rintro ⟨k, rfl⟩
    obtain ⟨j, separates⟩ := crosses.exists_separates axis hδ x
    simp [Separates, ← zpow_mul, axis.zpow_apply_mem_leftOf] at separates
  · have image := (h.conj (.of_mem hδ)).isHyperbolic
    refine crosses_inv_left.1 (h.inv.crosses_of_ssubset hδ ?_)
    rw [← conj_inv]
    exact ⟨(image.leftOf_inv_subset axis).2 outside.1, mt (axis.leftOf_inv_subset image).1 outside.2⟩

/-- A deck transformation that neither crosses a curve nor runs along it moves one of its sides off itself. -/
theorem IsCurve.exists_zpow_of_not_crosses (h : T.IsCurve γ) (hδ : δ ∈ T.deck) (apart : ¬ Crosses γ δ)
    (hx : x ∈ leftOf γ) (hx' : δ x ∈ leftOf γ) (hy : y ∉ leftOf γ) (hy' : δ y ∉ leftOf γ) : ∃ k : ℤ, δ = γ ^ k :=
  (h.zpow_or_ssubset hδ hx hx' hy hy').resolve_right (mt (h.crosses_iff_ssubset hδ).2 apart)

/-- A curve does not wind all the way around a puncture. -/
theorem IsCurve.loop_apply_notMem (h : T.IsCurve γ) (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) {k : ℤ} (hk : k ≠ 0) :
    (T.loop y ^ k) x ∉ leftOf γ := fun hx' => by
  have mem := zpow_mem (T.loop_mem y) k
  have fixed := T.zpow_loop_apply_self y k
  obtain ⟨j, eq⟩ := h.exists_zpow_of_not_crosses mem (fun c => c.symm.apply_ne mem y fixed) hx hx' hy (by rwa [fixed])
  obtain rfl | hj := eq_or_ne j 0
  · exact hk (T.zpow_loop_inj.1 eq)
  · exact (h.isHyperbolic.zpow hj).apply_ne y (eq ▸ fixed)

end Triangulation

end MappingClasses
