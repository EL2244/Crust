import ConcreteGap.Cut.Certificate.Program
import ConcreteGap.Cut.Certificate.Routes
import ConcreteGap.Cut.Certificate.Weights

/-!
# Woven blocks

A stored number holds the blocks of two opposite coarse values. One lies in the slots under a *comb*, and the other under the
same comb, shifted so that the teeth do not meet. Filtering and rounding act slot by slot, so they treat each of these two
*strands* as if it were alone.
-/

noncomputable section
namespace ConcreteGap.Certificate
open Format
open scoped ENNReal

/-- The function `f`, moved onto the strand that begins at the slot `start`. -/
def onStrand (w comb start : ℕ) (f : ℕ → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  if start ≤ i ∧ slot w comb (i - start) ≠ 0 then f (i - start) else 0

theorem digits_strand_le (w comb start x : ℕ) (f : ℕ → ℝ≥0∞) :
    (digits w (x >>> (w * start) &&& comb)).sum f ≤ (digits w x).sum (onStrand w comb start f) := by
  refine digits_le start fun i => ?_
  rw [slot_and, slot_shiftRight, onStrand, Nat.add_sub_cancel_left]
  by_cases tooth : slot w comb i = 0
  · simp [tooth]
  · rw [ite_eq_left ⟨Nat.le_add_right _ _, tooth⟩]
    exact mul_le_mul' (Nat.cast_le.2 Nat.and_le_left) le_rfl

theorem digits_onStrand_le {w comb start x y : ℕ} (le : ∀ i, slot w comb i ≠ 0 → slot w x (start + i) ≤ slot w y i)
    (f : ℕ → ℝ≥0∞) : (digits w x).sum (onStrand w comb start f) ≤ (digits w y).sum f := by
  have shifted := digits_shiftLeft w y start fun i => f (i - start)
  simp only [Nat.add_sub_cancel] at shifted
  refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun i => ?_) shifted
  simp only [onStrand, slot_shiftLeft]
  split
  · next tooth =>
    have entry := le _ tooth.2
    rw [Nat.add_sub_cancel' tooth.1] at entry
    rw [ite_eq_left tooth.1]
    exact mul_le_mul' (Nat.cast_le.2 entry) le_rfl
  · simp

/-- Two rounded blocks can be woven, and each is found again on its strand. -/
theorem Format.weave_spec {F : Format} {comb gap x y : ℕ} (mask : F.isMask (2 ^ F.width - 1) comb = true)
    (disjoint : comb &&& comb <<< (F.width * gap) = 0) (hx : Light F.width F.bits x) (hy : Light F.width F.bits y) :
    letI woven := (x &&& comb) + (y &&& comb) <<< (F.width * gap)
    Light F.width F.bits woven ∧ ∀ i, slot F.width comb i ≠ 0 →
      slot F.width woven i ≤ slot F.width x i ∧ slot F.width woven (gap + i) ≤ slot F.width y i := by
  have teeth := slot_mask (Nat.sub_lt (Nat.two_pow_pos _) one_pos) mask
  have apart (i : ℕ) : slot F.width comb i = 0 ∨ slot F.width comb (gap + i) = 0 := by
    have both := slot_and F.width comb (comb <<< (F.width * gap)) (gap + i)
    rw [disjoint, slot_zero, slot_shiftLeft, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at both
    refine (teeth i).imp_right fun full => ?_
    rw [full, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (slot_lt ..)] at both
    exact both.symm
  have second (i : ℕ) (tooth : slot F.width comb i ≠ 0) : slot F.width ((y &&& comb) <<< (F.width * gap)) i = 0 := by
    rw [slot_shiftLeft, slot_and]
    split
    · next le => rw [(apart (i - gap)).resolve_right (by rwa [Nat.add_sub_cancel' le]), Nat.and_zero]
    · rfl
  have small (i : ℕ) : slot F.width (x &&& comb) i + slot F.width ((y &&& comb) <<< (F.width * gap)) i < 2 ^ F.bits := by
    by_cases tooth : slot F.width comb i = 0
    · rw [slot_and, tooth, Nat.and_zero, zero_add]
      exact (hy.and _).shiftLeft _ i
    · rw [second i tooth]
      exact hx.and _ i
  have slots := slot_add fun i => (small i).trans_le bits_le_base
  refine ⟨fun i => (slots i).trans_lt (small i), fun i tooth => ⟨?_, ?_⟩⟩
  · rw [slots, second i tooth, slot_and]
    exact Nat.and_le_left
  · rw [slots, slot_and, (apart i).resolve_left tooth, Nat.and_zero, zero_add, slot_shiftLeft, ite_eq_left (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, slot_and]
    exact Nat.and_le_left

namespace Weights

/-- In a stored row, the strand that begins at the slot `start` is a lower bound for `E k` at each coarse value `k`. -/
def IsStrand (G : Weights) (C comb : ℕ) (row : List ℕ) (start : ℕ) (E : ℤ → (ℤ → ℝ≥0∞) → ℝ≥0∞) : Prop := ∀ c : ℕ,
  ∃ x, G.IsBlock C x (E (c - G.margin)) ∧ ∀ i, slot G.width comb i ≠ 0 → G.unpaired row c (start + i) ≤ slot G.width x i

variable {G : Weights} {S : State} {C comb start : ℕ}

theorem IsStrand.nil {E : ℤ → (ℤ → ℝ≥0∞) → ℝ≥0∞} : G.IsStrand C comb [] start E :=
  fun _ => ⟨0, .zero, fun _ _ => by simp [unpaired]⟩

/-- **Storing a row.** The first strand holds the blocks that are sent, and the second holds them in the opposite order. -/
theorem nextRow_isStrand (valid : G.Valid) {s : Stage} {route : Table} {i : ℕ} {E : ℤ → (ℤ → ℝ≥0∞) → ℝ≥0∞}
    (mask : G.isMask (2 ^ G.width - 1) comb = true) (disjoint : comb &&& comb <<< (G.width * s.gap) = 0)
    (blocks : ∀ column : ℕ, G.IsBlock C (nth 0 (G.sent S s route i) column) (E (column - G.columns))) :
    G.IsStrand C comb (G.nextRow S s route comb i) 0 E ∧
      G.IsStrand C comb (G.nextRow S s route comb i) s.gap fun k => E (-k) := by
  have margin := valid.margin_le
  simp only [nextRow, nth_map (f := (Nat.land · comb)) (Nat.zero_and comb)]
  generalize G.sent S s route i = sent at blocks ⊢
  generalize defined : tabulate (α := ℕ) (G.margin + G.columns + 1) _ = woven
  have weave (c : ℕ) :=
    weave_spec mask disjoint (blocks (G.columns - G.margin + c)).light (blocks (G.columns + G.margin - c)).light
  have paired := unpaired_pairUp_le valid.wide (blocks := woven) (fun c => by
    rw [← defined, nth_tabulate]
    split
    exacts [(weave c).1, .zero]) ((G.margin + G.columns) / 2 + 1)
  generalize G.pairUp _ woven = row at paired ⊢
  simp only [← defined, nth_tabulate] at paired
  refine forall_and.1 fun c => ?_
  replace paired := paired c
  by_cases inside : c < G.margin + G.columns + 1
  · rw [ite_eq_left inside] at paired
    have first := blocks (G.columns - G.margin + c)
    have second := blocks (G.columns + G.margin - c)
    rw [show ((G.columns - G.margin + c : ℕ) - G.columns : ℤ) = c - G.margin by omega] at first
    rw [show ((G.columns + G.margin - c : ℕ) - G.columns : ℤ) = -(c - G.margin) by omega] at second
    exact ⟨⟨_, first, fun k tooth => by rw [zero_add]; exact (paired k).trans ((weave c).2 k tooth).1⟩,
      ⟨_, second, fun k tooth => (paired _).trans ((weave c).2 k tooth).2⟩⟩
  · simp only [ite_eq_right inside, slot_zero] at paired
    constructor <;> exact ⟨0, .zero, fun k _ => (paired _).trans (Nat.zero_le _)⟩

/-- **Reading the table.** Each strand goes through the filter to the fine point `j` and the filter to the coarse points. -/
theorem Checked.filtered_le (checked : G.Checked) {E : ℕ → ℤ → (ℤ → ℝ≥0∞) → ℝ≥0∞}
    (strands : ∀ i, G.IsStrand C comb (nth [] S.table i) start (E i)) (j c : ℕ) :
    Light G.width (G.bits + G.room) (nth 0 (G.filtered S j) c) ∧ ∀ g,
      G.weigh C (nth 0 (G.filtered S j) c >>> (G.width * start) &&& comb) g ≤
        2 ^ G.tapScale * (2 ^ G.scale * ∑' i : ℕ, G.lattice.filter i (c - G.margin) * ∑' k, G.lattice.filter j k * E i k g) := by
  simp only [filtered, nth_tabulate]
  split
  case isFalse => exact ⟨.zero, by simp [weigh]⟩
  generalize defined : G.roundAll G.tapScale _ (map _ S.table) = fine
  obtain ⟨light, le⟩ := (checked.toCoarse_areTaps c).dot (blocks := drop fine (G.firstRow c)) fun t => by
    rw [nth_drop, ← defined, nth_roundAll]
    exact light_round _ _ _
  refine ⟨light, fun g => (digits_strand_le _ _ _ _ _).trans <| le_trans (le _ _ fun t => ?_) <|
    mul_le_mul' le_rfl <| mul_le_mul' le_rfl <| ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective (G.firstRow c))
      fun i : ℕ => G.lattice.filter i (c - G.margin) * ∑' k, G.lattice.filter j k * E i k g⟩
  beta_reduce
  rw [nth_drop, ← defined, nth_roundAll]
  generalize G.firstRow c + t = i
  refine digits_round_le' checked.valid.tapScale_fits ?_
  generalize 2 * S.stage.radius + 1 + S.stage.gap = n, length (nth [] G.storedToFine j) / 2 + 1 = count
  obtain value | ⟨missing, -⟩ := nth_map_or (fun row => dot (nth [] G.storedToFine j)
    (drop (G.unpair n count (drop row (G.firstColumn j / 2))) (G.firstColumn j % 2))) [] 0 S.table i
  case inr => simp [missing]
  rw [value]
  refine le_trans (((checked.toFine_areTaps j).dot fun t => ?_).2 _ _ fun t => ?_) <|
    mul_le_mul' le_rfl <| mul_le_mul' le_rfl <| ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun t : ℕ => ((G.firstColumn j + t : ℕ) - G.margin : ℤ)) (fun a b same => by beta_reduce at same; omega)
      fun k => G.lattice.filter j k * E i k g
  · rw [nth_drop]
    exact (unpair_rounded _ _ _ _).1
  · obtain ⟨x, block, entries⟩ := strands i (G.firstColumn j + t)
    refine (digits_onStrand_le (fun k tooth => le_trans ?_ (entries k tooth)) _).trans (block.le g)
    rw [nth_drop]
    refine (slot_unpair_le checked.valid.wide _ _ _ _ _).trans_eq ?_
    rw [unpaired_drop, ← add_assoc, Nat.div_add_mod]

end Weights
end ConcreteGap.Certificate
