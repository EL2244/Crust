import MappingClasses.Curves.Ladder

/-!
# Axes and their sides

The two sides of an axis are complementary intervals of cusps, and the transformation shifts each of them along itself
(compare Definition 6.5). We never need the ends of the axis, which are irrational. Two axes that do not cross have
nested sides. The *chain* `…, γ⁻¹ x, x, γ x, …` of any cusp follows the axis of `γ` on one side, so that whatever
crosses the axis meets the chain. The chords between its consecutive cusps are its *links*.
-/

noncomputable section

namespace MappingClasses

open Equiv

variable {T T' : Triangulation} {β γ δ φ : Perm Cusp} {a b x y z : Cusp}

/-! ## Moving an axis -/

theorem apply_mem_leftOf_conj (hφ : PreservesOrder φ) : φ x ∈ leftOf (φ * γ * φ⁻¹) ↔ x ∈ leftOf γ := by
  simp [leftOf, hφ.ccw_iff]

theorem mem_leftOf_conj (hφ : PreservesOrder φ) : x ∈ leftOf (φ * γ * φ⁻¹) ↔ φ⁻¹ x ∈ leftOf γ := by
  simpa using apply_mem_leftOf_conj (x := φ⁻¹ x) (γ := γ) hφ

theorem leftOf_conj (hφ : PreservesOrder φ) : leftOf (φ * γ * φ⁻¹) = φ '' leftOf γ := by
  ext x
  obtain ⟨x, rfl⟩ := φ.surjective x
  rw [apply_mem_leftOf_conj hφ, φ.injective.mem_set_image]

theorem leftOf_conj_subset (hφ : PreservesOrder φ) :
    leftOf (φ * β * φ⁻¹) ⊆ leftOf (φ * γ * φ⁻¹) ↔ leftOf β ⊆ leftOf γ := by
  rw [leftOf_conj hφ, leftOf_conj hφ, Set.image_subset_image_iff φ.injective]

theorem separates_conj (hφ : PreservesOrder φ) : Separates (φ * γ * φ⁻¹) (φ x) (φ y) ↔ Separates γ x y := by
  simp only [Separates, apply_mem_leftOf_conj hφ]

theorem crosses_conj (hφ : PreservesOrder φ) : Crosses (φ * β * φ⁻¹) (φ * γ * φ⁻¹) ↔ Crosses β γ := by
  simp only [Crosses, List.forall_mem_cons, conj_inv, leftOf_conj hφ, ← Set.image_inter φ.injective,
    Set.image_nonempty, List.not_mem_nil, false_imp_iff, implies_true]

theorem Separates.symm (h : Separates γ x y) : Separates γ y x := mt Iff.symm h

theorem Crosses.symm (h : Crosses β γ) : Crosses γ β := fun a ha b hb => Set.inter_comm .. ▸ h b hb a ha

@[simp] theorem crosses_inv_left : Crosses β⁻¹ γ ↔ Crosses β γ := by
  simp only [Crosses, inv_inv, (List.Perm.swap β β⁻¹ []).mem_iff]

@[simp] theorem crosses_inv_right : Crosses β γ⁻¹ ↔ Crosses β γ :=
  ⟨fun h => (crosses_inv_left.1 h.symm).symm, fun h => (crosses_inv_left.2 h.symm).symm⟩

/-- A deck transformation without a fixed cusp is hyperbolic. -/
theorem Triangulation.isHyperbolic (mem : γ ∈ T.deck) (h : ∀ x, γ x ≠ x) : IsHyperbolic γ :=
  ⟨T.deck_le_modular mem, fun x _ pos => mt (T.apply_eq_of_pow_apply_eq mem pos) (h x)⟩

theorem Triangulation.IsCurve.isHyperbolic (h : T.IsCurve γ) : IsHyperbolic γ := T.isHyperbolic h.mem h.apply_ne

/-- A transformation with a fixed cusp crosses nothing, since it moves all other cusps in one direction. -/
theorem Crosses.apply_ne (h : Crosses γ β) (hγ : γ ∈ T.deck) (x : Cusp) : γ x ≠ x := fun fixed => by
  have neg (k : ℤ) : (leftOf (T.loop x ^ k) ∩ leftOf β).Nonempty → k < 0 := fun ⟨y, (left : Ccw _ _ _), _⟩ => by
    have moved := mt (T.zpow_loop_apply_eq_iff (p := x) (i := k)).2 left.ne₁₂
    by_contra nonneg
    have after := (T.ccw_zpow_loop_iff (i := 0) (j := k) (mt .inl moved)).2 (by have := mt Or.inr moved; omega)
    have before := (T.ccw_zpow_loop_iff (i := -k) (j := 0) (mt .inl moved)).2 (by have := mt Or.inr moved; omega)
    rw [zpow_zero, Perm.one_apply] at after before
    rw [zpow_neg] at before
    by_picture [left, after, before]
  obtain ⟨k, rfl⟩ := T.exists_eq_zpow_loop hγ fixed
  have := neg k (h _ (by simp) β (by simp))
  have := neg (-k) (h _ (by simp) β (by simp))
  omega

/-! ## The two sides -/

namespace IsHyperbolic

variable (h : IsHyperbolic γ)
include h

theorem preservesOrder : PreservesOrder γ := modular.preservesOrder h.mem_modular

theorem inv : IsHyperbolic γ⁻¹ := ⟨inv_mem h.mem_modular, fun x n pos fixed =>
  h.pow_apply_ne x n pos (by rw [inv_pow, Perm.inv_eq_iff_eq] at fixed; exact fixed.symm)⟩

theorem pow {n : ℕ} (hn : 0 < n) : IsHyperbolic (γ ^ n) :=
  ⟨pow_mem h.mem_modular n, fun x k pos => pow_mul γ n k ▸ h.pow_apply_ne x _ (Nat.mul_pos hn pos)⟩

theorem zpow {k : ℤ} (hk : k ≠ 0) : IsHyperbolic (γ ^ k) := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h.pow (n := n) (by omega)
  · simpa using (h.pow (n := n) (by omega)).inv

theorem zpow_injective : Function.Injective fun k : ℤ => γ ^ k :=
  injective_zpow_iff_not_isOfFinOrder.2 fun finite => h.pow_apply_ne ⊤ _ finite.orderOf_pos (by simp)

/-- Every cusp lies on exactly one side. -/
theorem mem_leftOf_inv : x ∈ leftOf γ⁻¹ ↔ x ∉ leftOf γ := by
  have ne : γ x ≠ γ⁻¹ x := fun eq => h.pow_apply_ne x 2 (by omega) (by simp [pow_two, eq])
  show Ccw (γ⁻¹ x) x (γ x) ↔ ¬ Ccw (γ x) x (γ⁻¹ x)
  by_picture [ne, h.apply_ne x, h.inv.apply_ne x]

theorem leftOf_inv : leftOf γ⁻¹ = (leftOf γ)ᶜ := Set.ext fun _ => h.mem_leftOf_inv

theorem separates_inv : Separates γ⁻¹ x y ↔ Separates γ x y := by
  simp only [Separates, h.mem_leftOf_inv, not_iff_not]

theorem zpow_apply_mem_leftOf (k : ℤ) : (γ ^ k) x ∈ leftOf γ ↔ x ∈ leftOf γ := by
  have := apply_mem_leftOf_conj (x := x) (γ := γ) (h.preservesOrder.zpow k)
  rwa [(Commute.zpow_self γ k).eq, mul_inv_cancel_right] at this

theorem apply_mem_leftOf : γ x ∈ leftOf γ ↔ x ∈ leftOf γ := by simpa using h.zpow_apply_mem_leftOf (x := x) 1

theorem inv_apply_mem_leftOf : γ⁻¹ x ∈ leftOf γ ↔ x ∈ leftOf γ := by
  simpa using h.zpow_apply_mem_leftOf (x := x) (-1)

theorem pow_apply_mem_leftOf (n : ℕ) : (γ ^ n) x ∈ leftOf γ ↔ x ∈ leftOf γ := by
  rw [← zpow_natCast, h.zpow_apply_mem_leftOf]

/-- The axis crosses some edge. -/
theorem exists_farey : ∃ x y, Farey x y ∧ x ∈ leftOf γ ∧ y ∉ leftOf γ :=
  let ⟨x, y, rung⟩ := h.exists_isLadderEdge
  ⟨x, y, rung.farey, rung.sides⟩

theorem exists_left : ∃ x, x ∈ leftOf γ := let ⟨x, _, _, left, _⟩ := h.exists_farey; ⟨x, left⟩

theorem exists_right : ∃ y, y ∉ leftOf γ := let ⟨_, y, _, _, right⟩ := h.exists_farey; ⟨y, right⟩

/-- Seen from the left, the orbit of the right end of a rung runs through the whole right side. -/
private theorem eventually_between (rung : IsLadderEdge γ a b) (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) :
    ∃ N : ℕ, ∀ n ≥ N, Ccw x ((γ⁻¹ ^ n) b) y ∧ Ccw x y (γ y) ∧ Ccw x y ((γ ^ n) b) := by
  obtain ⟨N, right⟩ := rung.eventually_right hy
  obtain ⟨M, left⟩ := rung.inv.eventually_right (z := x) (by rwa [h.mem_leftOf_inv, not_not])
  refine ⟨N + M + 1, fun n hn => ?_⟩
  have ladder := rung.ladder (show -(n : ℤ) < n by omega)
  rw [zpow_neg, zpow_natCast, ← inv_pow] at ladder
  have left : Ccw ((γ ^ n) a) x ((γ⁻¹ ^ n) a) := (left n (by omega)).1.trans (left n (by omega)).2
  have outside : Ccw x ((γ⁻¹ ^ n) b) ((γ ^ n) b) := by by_picture [ladder, left]
  by_picture [outside, right n (Nat.le_of_add_right_le (k := M + 1) hn)]

/-- The two sides are intervals of the circle. -/
theorem not_linked (ha : a ∈ leftOf γ) (hb : b ∈ leftOf γ) (hx : x ∉ leftOf γ) (hy : y ∉ leftOf γ) :
    ¬ Linked a b x y := by
  obtain ⟨u, v, rung⟩ := h.exists_isLadderEdge
  obtain ⟨i, h₁⟩ := h.eventually_between rung ha hx
  obtain ⟨j, h₂⟩ := h.eventually_between rung ha hy
  obtain ⟨k, h₃⟩ := h.eventually_between rung hb hx
  obtain ⟨h₁, -, h₁'⟩ := h₁ (i + j + k) (by omega)
  obtain ⟨h₂, -, h₂'⟩ := h₂ (i + j + k) (by omega)
  obtain ⟨h₃, -, h₃'⟩ := h₃ (i + j + k) (by omega)
  by_picture [h₁, h₁', h₂, h₂', h₃, h₃']

/-- The order of the right side is the same from every cusp on the left. -/
theorem ccw_from_left (ha : a ∈ leftOf γ) (hb : b ∈ leftOf γ) (hx : x ∉ leftOf γ) (hy : y ∉ leftOf γ)
    (ccw : Ccw a x y) : Ccw b x y := by
  by_picture [ccw, h.not_linked ha hb hx hy, ne_of_mem_of_not_mem hb hx, ne_of_mem_of_not_mem hb hy]

/-- Seen from the left, the cusps on the right move counterclockwise. -/
theorem ccw_right (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) : Ccw x y (γ y) :=
  let ⟨_, _, rung⟩ := h.exists_isLadderEdge
  let ⟨N, all⟩ := h.eventually_between rung hx hy
  (all N le_rfl).2.1

/-- Seen from the right, the cusps on the left move clockwise. -/
theorem ccw_left (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) : Ccw y (γ x) x := by
  simpa using h.inv.ccw_right (y := γ x) (h.mem_leftOf_inv.2 hy)
    (by rwa [h.mem_leftOf_inv, not_not, h.apply_mem_leftOf])

/-- An orbit on the right passes every cusp on the right. -/
theorem exists_ccw_pow_right (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) (hz : z ∉ leftOf γ) :
    ∃ n : ℕ, Ccw x z ((γ ^ n) y) := by
  obtain ⟨a, b, rung⟩ := h.exists_isLadderEdge
  obtain ⟨i, h₁⟩ := h.eventually_between rung hx hy
  obtain ⟨j, h₂⟩ := h.eventually_between rung hx hz
  refine ⟨j + i, (h₂ j le_rfl).2.2.trans ?_⟩
  have moved := h.preservesOrder.pow (j + i) (h₁ i le_rfl).1
  rw [← Perm.mul_apply, show γ ^ (j + i) * γ⁻¹ ^ i = γ ^ j by simp [pow_add]] at moved
  exact h.ccw_from_left ((h.pow_apply_mem_leftOf _).2 hx) hx (mt (h.pow_apply_mem_leftOf _).1 rung.sides.2)
    (mt (h.pow_apply_mem_leftOf _).1 hy) moved

/-- The right side is a line, and `γ` is its shift. -/
theorem isLine_right (hx : x ∈ leftOf γ) : IsLine (Ccw x) {y | y ∉ leftOf γ} γ where
  irrefl _ := not_ccw_self_right
  trans := .trans
  total _ hy _ hz := ccw_trichotomy (ne_of_mem_of_not_mem hx hy).symm (ne_of_mem_of_not_mem hx hz).symm
  keeps := ⟨fun _ => not_congr h.apply_mem_leftOf, fun _ hy _ hz =>
    have hx' := h.apply_mem_leftOf.2 hx
    have hy' := mt h.apply_mem_leftOf.1 hy
    have hz' := mt h.apply_mem_leftOf.1 hz
    Iff.trans ⟨h.ccw_from_left hx hx' hy' hz', h.ccw_from_left hx' hx hy' hz'⟩ h.preservesOrder.ccw_iff⟩
  lt_apply _ := h.ccw_right hx
  cofinal _ hy _ hz := (h.exists_ccw_pow_right hx hy hz).elim fun n passes => ⟨n, by rwa [zpow_natCast]⟩

theorem ccw_zpow_right (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) {i j : ℤ} : Ccw x ((γ ^ i) y) ((γ ^ j) y) ↔ i < j :=
  (h.isLine_right hx).zpow_lt_iff hy

theorem ccw_zpow_left (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) {i j : ℤ} :
    Ccw y ((γ ^ j) x) ((γ ^ i) x) ↔ i < j := by
  have := h.inv.ccw_zpow_right (y := x) (h.mem_leftOf_inv.2 hy) (by rwa [h.mem_leftOf_inv, not_not]) (i := -j) (j := -i)
  rwa [inv_zpow', inv_zpow', neg_neg, neg_neg, neg_lt_neg_iff] at this

/-- An orbit on the right divides the right side into half-open intervals, one for each period. -/
theorem existsUnique_floor (hx : x ∈ leftOf γ) (hy : y ∉ leftOf γ) (hz : z ∉ leftOf γ) :
    ∃! k : ℤ, ¬ Ccw x z ((γ ^ k) y) ∧ Ccw x z ((γ ^ (k + 1)) y) := by
  have lt {i j : ℤ} (hi : ¬ Ccw x z ((γ ^ i) y)) (hj : Ccw x z ((γ ^ j) y)) : i < j := by
    obtain lt | rfl | gt := lt_trichotomy i j
    exacts [lt, absurd hj hi, absurd (hj.trans ((h.ccw_zpow_right hx hy).2 gt)) hi]
  exact ((h.isLine_right hx).exists_floor hy hz).imp fun k hk =>
    ⟨hk, fun j hj => by have := lt hk.1 hj.2; have := lt hj.1 hk.2; omega⟩

/-- A positive power has the same axis. -/
theorem leftOf_pow {n : ℕ} (hn : 0 < n) : leftOf (γ ^ n) = leftOf γ := by
  have subset {γ : Perm Cusp} (h : IsHyperbolic γ) {x : Cusp} (hx : x ∈ leftOf γ) : x ∈ leftOf (γ ^ n) := by
    obtain ⟨y, hy⟩ := h.exists_right
    have after := (h.ccw_zpow_left hx hy (i := 0) (j := n)).2 (by omega)
    have before := (h.ccw_zpow_left hx hy (i := -n) (j := 0)).2 (by omega)
    simp only [zpow_zero, Perm.one_apply, zpow_neg, zpow_natCast] at after before
    show Ccw _ _ _
    by_picture [after, before]
  refine Set.ext fun x => ⟨fun hx => by_contra fun right => ?_, subset h⟩
  exact (h.pow hn).mem_leftOf_inv.1 (inv_pow γ n ▸ subset h.inv (h.mem_leftOf_inv.2 right)) hx

/-! ## Two axes -/

theorem crosses_iff (hβ : IsHyperbolic β) : Crosses γ β ↔ (∃ x, x ∈ leftOf γ ∧ x ∈ leftOf β) ∧
    (∃ x, x ∈ leftOf γ ∧ x ∉ leftOf β) ∧ (∃ x, x ∉ leftOf γ ∧ x ∈ leftOf β) ∧ ∃ x, x ∉ leftOf γ ∧ x ∉ leftOf β := by
  simp [Crosses, Set.Nonempty, h.mem_leftOf_inv, hβ.mem_leftOf_inv, and_assoc]

/-- Two axes that do not cross are nested in one of four ways. -/
theorem not_crosses_iff (hβ : IsHyperbolic β) : ¬ Crosses γ β ↔
    leftOf γ ⊆ leftOf β ∨ leftOf β ⊆ leftOf γ ∨ leftOf γ ⊆ leftOf β⁻¹ ∨ leftOf β⁻¹ ⊆ leftOf γ := by
  simp only [h.crosses_iff hβ, Set.subset_def, hβ.mem_leftOf_inv]
  grind

/-- Two axes that cross a chord in the same direction, and do not cross each other, are nested. -/
theorem subset_total (hβ : IsHyperbolic β) (apart : ¬ Crosses γ β) (hx : x ∈ leftOf γ) (hx' : x ∈ leftOf β)
    (hy : y ∉ leftOf γ) (hy' : y ∉ leftOf β) : leftOf γ ⊆ leftOf β ∨ leftOf β ⊆ leftOf γ := by
  obtain s | s | s | s := (h.not_crosses_iff hβ).1 apart
  exacts [.inl s, .inr s, absurd hx' (hβ.mem_leftOf_inv.1 (s hx)), absurd (s (hβ.mem_leftOf_inv.2 hy')) hy]

theorem leftOf_inv_subset (hβ : IsHyperbolic β) : leftOf γ⁻¹ ⊆ leftOf β⁻¹ ↔ leftOf β ⊆ leftOf γ := by
  rw [h.leftOf_inv, hβ.leftOf_inv, Set.compl_subset_compl]

/-- A chord that crosses the axis also crosses, or ends on, any chain `…, x, γ x, …` on the right of the axis. -/
theorem exists_linked_right (hx : x ∉ leftOf γ) (ha : a ∈ leftOf γ) (hb : b ∉ leftOf γ) :
    ∃ k : ℤ, b = (γ ^ k) x ∨ Linked a b ((γ ^ k) x) ((γ ^ k) (γ x)) := by
  obtain ⟨k, floor, -⟩ := h.existsUnique_floor ha hx hb
  rw [zpow_add_one, Perm.mul_apply] at floor
  have ne : a ≠ (γ ^ k) x := fun eq => hx ((h.zpow_apply_mem_leftOf k).1 (eq ▸ ha))
  exact ⟨k, by by_picture [floor, ne]⟩

/-- The same holds for a chain on the left. -/
theorem exists_linked_left (hx : x ∈ leftOf γ) (ha : a ∈ leftOf γ) (hb : b ∉ leftOf γ) :
    ∃ k : ℤ, a = (γ ^ k) x ∨ Linked a b ((γ ^ k) x) ((γ ^ k) (γ x)) := by
  obtain ⟨k, meets⟩ := h.inv.exists_linked_right (x := x) (b := a) (by rwa [h.mem_leftOf_inv, not_not])
    (h.mem_leftOf_inv.2 hb) (by rwa [h.mem_leftOf_inv, not_not])
  rw [inv_zpow'] at meets
  refine meets.elim (fun eq => ⟨_, .inl eq⟩) fun linked => ⟨-k - 1, .inr ?_⟩
  simpa [zpow_sub_one] using linked.swap_left.swap_right

/-- A chord that crosses the axis can be slid along it until it crosses the chord that spans two periods around `b`. -/
theorem exists_linked_of_separates (separates : Separates γ x y) (b : Cusp) :
    ∃ k : ℤ, Linked (γ⁻¹ b) (γ b) ((γ ^ k) x) ((γ ^ k) y) := by
  wlog hb : b ∉ leftOf γ generalizing γ
  · obtain ⟨k, linked⟩ := this h.inv (h.separates_inv.2 separates) (by rwa [h.mem_leftOf_inv])
    exact ⟨-k, by simpa using linked.swap_left⟩
  wlog hx : x ∈ leftOf γ generalizing x y
  · exact (this separates.symm (by_contra fun hy => separates (iff_of_false hx hy))).imp fun _ => .swap_right
  obtain ⟨k, floor, -⟩ := h.existsUnique_floor hx hb fun hy => separates (iff_of_true hx hy)
  have linked : Linked ((γ ^ (k - 1)) b) ((γ ^ (k + 1)) b) x y := by
    by_picture [floor, (h.ccw_zpow_right hx hb).2 (show k - 1 < k by omega)]
  exact ⟨-k, by simpa [zpow_sub_one, zpow_add_one] using (h.preservesOrder.zpow k).inv.linked linked⟩

end IsHyperbolic

/-- A chain `…, x, δ x, …` lies on one side of an axis that crosses none of its links. -/
theorem zpow_apply_mem_leftOf_iff (h : ∀ k : ℤ, ¬ Separates β ((δ ^ k) x) ((δ ^ k) (δ x))) (k : ℤ) :
    (δ ^ k) x ∈ leftOf β ↔ x ∈ leftOf β := by
  simp only [Separates, not_not, ← Perm.mul_apply, ← zpow_add_one] at h
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => rwa [← h]
  | pred k ih => rwa [h, sub_add_cancel]

/-- An axis that crosses `δ` crosses some link of every chain `…, x, δ x, …`. -/
theorem Crosses.exists_separates (h : Crosses β δ) (hβ : IsHyperbolic β) (hδ : δ ∈ T.deck) (x : Cusp) :
    ∃ k : ℤ, Separates β ((δ ^ k) x) ((δ ^ k) (δ x)) := by
  wlog hx : x ∉ leftOf β generalizing β
  · simpa only [hβ.separates_inv] using this (crosses_inv_left.2 h) hβ.inv (by rwa [hβ.mem_leftOf_inv])
  have axis := T.isHyperbolic hδ (h.symm.apply_ne hδ)
  obtain ⟨⟨a, ha, left⟩, ⟨b, hb, right⟩, -⟩ := (hβ.crosses_iff axis).1 h
  by_contra! none
  have chain (k : ℤ) := mt (zpow_apply_mem_leftOf_iff none k).1 hx
  have unlinked (k : ℤ) := hβ.not_linked ha hb (chain k) (zpow_add_one δ k ▸ chain (k + 1))
  by_cases side : x ∈ leftOf δ
  · obtain ⟨k, eq | linked⟩ := axis.exists_linked_left side left right
    exacts [chain k (eq ▸ ha), unlinked k linked]
  · obtain ⟨k, eq | linked⟩ := axis.exists_linked_right side left right
    exacts [chain k (eq ▸ hb), unlinked k linked]

end MappingClasses
