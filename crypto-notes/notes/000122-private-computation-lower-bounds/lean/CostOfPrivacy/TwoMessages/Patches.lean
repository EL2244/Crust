import CostOfPrivacy.Counting.Compression
import CostOfPrivacy.TwoMessages.Window

/-!
# Patches from one window compress the function (Theorem 10.2, Steps 3 and 4)

We write down the window once, and then keep adding patches that are worth their price until a constant fraction of
the truth table is known. A patch is written by labelling lines of the window with the inputs that they belong to.
-/

noncomputable section

namespace CostOfPrivacy.TwoMessages

open Finset Classical

section Overlay

variable {U P : Type} [Fintype U] [DecidableEq U] (T : P → Table U)

/-- Several tables together. Each contributes only the entries that those after it in the list leave empty. -/
def overlay : List P → Table U
  | [] => fun _ _ => False
  | p :: l => fun u b => overlay l u b ∨ (T p u b ∧ ¬∃ c, overlay l u c)

theorem filled_overlay_cons (p : P) (l : List P) :
    filled (overlay T (p :: l)) = filled (T p) ∪ filled (overlay T l) := by
  ext u
  simp only [mem_union, mem_filled, overlay]
  grind

theorem wrong_overlay_cons (p : P) (l : List P) (f : U → Bit) :
    wrong (overlay T (p :: l)) f ⊆ wrong (T p) f ∪ wrong (overlay T l) f := by
  intro u
  simp only [mem_union, mem_wrong, overlay]
  grind

/-- **Step 3.** If some table pays for itself as long as at most `bound` entries are known, then a list of tables
pays for itself and fills more than `bound` entries. -/
theorem exists_overlay {f : U → Bit} {cost : P → ℝ} {fine bound : ℝ} (cost_nonneg : ∀ p, 0 ≤ cost p) (hfine : 0 ≤ fine)
    (next : ∀ known : Finset U, #known ≤ bound → ∃ p, cost p + fine * #(wrong (T p) f) < #(filled (T p) \ known)) :
    ∃ l, bound < #(filled (overlay T l)) ∧
      (l.map cost).sum + fine * #(wrong (overlay T l) f) ≤ #(filled (overlay T l)) := by
  by_contra stuck
  have grow (m : ℕ) : ∃ l, m ≤ #(filled (overlay T l)) ∧
      (l.map cost).sum + fine * #(wrong (overlay T l) f) ≤ #(filled (overlay T l)) := by
    induction m with
    | zero => exact ⟨[], Nat.zero_le _, by simp [overlay, wrong]⟩
    | succ m ih =>
      obtain ⟨l, large, pays⟩ := ih
      obtain ⟨p, hp⟩ := next _ (not_lt.1 fun h => stuck ⟨l, h, pays⟩)
      have new : 0 < #(filled (T p) \ filled (overlay T l)) :=
        Nat.cast_pos.1 ((add_nonneg (cost_nonneg p) (mul_nonneg hfine (Nat.cast_nonneg _))).trans_lt hp)
      have errors : (#(wrong (overlay T (p :: l)) f) : ℝ) ≤ #(wrong (T p) f) + #(wrong (overlay T l) f) := by
        exact_mod_cast (card_le_card (wrong_overlay_cons T p l f)).trans (card_union_le _ _)
      refine ⟨p :: l, ?_⟩
      rw [filled_overlay_cons, ← card_sdiff_add_card, List.map_cons, List.sum_cons, Nat.cast_add]
      exact ⟨by omega, by linarith [mul_le_mul_of_nonneg_left errors hfine]⟩
  obtain ⟨l, large, -⟩ := grow (Fintype.card U + 1)
  exact absurd (card_le_univ (filled (overlay T l))) (by omega)

end Overlay

variable {n : ℕ} {π : PSM 2 n} {f : Fn 2 n} {γ : ℝ} {size : Fin 2 → ℕ}

/-- The referee's outputs in a window with `size 0` rows and `size 1` columns. -/
abbrev Outputs (size : Fin 2 → ℕ) := (∀ i, Fin (size i)) → Bit

/-- A label says that an input of party `i` goes with one of that party's lines of the window. -/
abbrev Label (n : ℕ) (size : Fin 2 → ℕ) := Σ i : Fin 2, Str n × Fin (size i)

/-- The decoder reads off the output wherever a labelled row meets a labelled column. -/
def place (outputs : Outputs size) (labels : Finset (Label n size)) : Table (Inputs 2 n) :=
  fun x b => ∃ cell : ∀ i, Fin (size i), (∀ i, ⟨i, x i, cell i⟩ ∈ labels) ∧ b = outputs cell

/-- Once the outputs in the window are written down, each patch takes one label for each of its rows and columns. -/
theorem Window.exists_labels (W : Window π) (f : Fn 2 n) : ∃ outputs : Outputs fun i => #(W i), ∀ r, ∃ labels,
    #labels ≤ ∑ i, #(W.side r i) ∧ filled (place outputs labels) = W.patch r ∧
      wrong (place outputs labels) f = W.errors f r := by
  let line (i) (a : Fin #(W i)) : π.Msg i := (W i).equivFin.symm a
  have line_mem (i a) : line i a ∈ W i := ((W i).equivFin.symm a).2
  refine ⟨fun cell => π.dec fun i => line i (cell i), fun r => ?_⟩
  let labels : Finset (Label n fun i => #(W i)) := {l | line l.1 l.2.2 = π.enc l.1 l.2.1 r}
  have mem (l) : l ∈ labels ↔ line l.1 l.2.2 = π.enc l.1 l.2.1 r := by
    simp only [labels, mem_filter, mem_univ, true_and]
  have decodes (x b) : place (fun cell => π.dec fun i => line i (cell i)) labels x b ↔
      (W.Has fun i => π.enc i (x i) r) ∧ b = π.dec fun i => π.enc i (x i) r := by
    simp only [place, mem]
    constructor
    · rintro ⟨cell, h, rfl⟩
      rw [← funext h]
      exact ⟨fun i => line_mem i _, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨fun i => (W i).equivFin ⟨_, h i⟩, by simp [line]⟩
  refine ⟨labels, ?_, by ext; simp [decodes, Window.patch], by ext; simp [decodes, Window.errors, and_assoc]⟩
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun l => ⟨l.1, l.2.1⟩) (fun l hl => ?_) ?_
  · simpa [Window.side, (mem l).1 hl] using line_mem l.1 l.2.2
  · rintro ⟨i, y, a⟩ h ⟨_, _, a'⟩ h' ⟨⟩
    obtain rfl : a = a' := (W i).equivFin.symm.injective (Subtype.ext (((mem _).1 h).trans ((mem _).1 h').symm))
    rfl

/-- The description of a function: a window, and the labels of a list of patches. -/
abbrev Description (n : ℕ) (size : Fin 2 → ℕ) := Outputs size × List (Finset (Label n size))

def Description.decode (d : Description n size) : Table (Inputs 2 n) := overlay (place d.1) d.2

/-- The bits that one patch adds to the description. -/
def patchBits (labels : Finset (Label n size)) : ℝ := 2 + #labels * (3 * n + 2)

theorem patchBits_nonneg (labels : Finset (Label n size)) : 0 ≤ patchBits labels := by
  unfold patchBits; positivity

def Description.bits (d : Description n size) : ℝ := size 0 * size 1 + 1 + (d.2.map patchBits).sum

theorem isCode_description (small : ∀ i, size i ≤ (2 ^ n) ^ 2) : IsCode (Description.bits (n := n) (size := size)) := by
  have outputs := isCode_bits (α := Outputs size) (b := size 0 * size 1) (by simp [Outputs])
  have label := isCode_bits (α := Label n size) (b := 3 * n + 1) <|
    calc _ = 2 ^ n * size 0 + 2 ^ n * size 1 := by simp [Label]
      _ ≤ 2 ^ n * (2 ^ n) ^ 2 + 2 ^ n * (2 ^ n) ^ 2 := by gcongr <;> exact small _
      _ = _ := by ring
  refine (outputs.prod label.finset_const.list).mono fun d => le_of_eq ?_
  rw [Description.bits, Nat.cast_mul, add_assoc]
  congr 4
  funext labels
  rw [patchBits]; push_cast; ring

/-- A rich window gives patches that cover a `γ / 8` fraction of the truth table, are mostly right, and take only half
of the bits that they are worth. -/
theorem Window.IsRich.exists_description {W : Window π} (rich : W.IsRich f γ (2 ^ 12 * n / γ ^ 3)) (pos : 0 < γ)
    (hn : 1 ≤ n) : ∃ d : Description n fun i => #(W i), γ * (2 ^ n) ^ 2 / 8 < #(filled d.decode) ∧
      36 / γ ^ 2 * (d.2.map patchBits).sum + (2 + γ) * #(wrong d.decode f) ≤ #(filled d.decode) := by
  obtain ⟨outputs, labelled⟩ := W.exists_labels f
  suffices next : ∀ known : Finset (Inputs 2 n), #known ≤ γ * (2 ^ n) ^ 2 / 8 → ∃ labels,
      36 / γ ^ 2 * patchBits labels + (2 + γ) * #(wrong (place outputs labels) f) <
        #(filled (place outputs labels) \ known) by
    obtain ⟨l, h⟩ := exists_overlay _ (fun _ => mul_nonneg (by positivity) (patchBits_nonneg _)) (by positivity) next
    exact ⟨(outputs, l), by rwa [List.sum_map_mul_left] at h⟩
  intro known small
  obtain ⟨r, pays⟩ := rich known small
  obtain ⟨labels, few, fills, errs⟩ := labelled r
  refine ⟨labels, ?_⟩
  rw [Window.price, ← Nat.cast_sum, show γ * (2 ^ 12 * n / γ ^ 3) / 16 = 36 / γ ^ 2 * (64 / 9 * n) by
    field_simp; ring, mul_assoc] at pays
  have nonempty : 1 ≤ ∑ i, #(W.side r i) := by
    obtain ⟨x, hx⟩ := card_pos.1 (Nat.cast_pos.1 (pays.trans_le' (by positivity)))
    have : 0 < #(W.side r 0) := card_pos.2 ⟨x 0, mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sdiff.1 hx).1).2 0⟩⟩
    rw [Fin.sum_univ_two]; omega
  rw [fills, errs]
  refine pays.trans_le' (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  generalize ∑ i, #(W.side r i) = s at few nonempty
  have : (2 + #labels * (3 * n + 2) : ℝ) ≤ 7 * (n * s) := by
    exact_mod_cast (by clear * - few nonempty hn; nlinarith : 2 + #labels * (3 * n + 2) ≤ 7 * (n * s))
  rw [patchBits]
  linarith [(by positivity : (0 : ℝ) ≤ n * s)]

/-- **Step 4.** Few functions have a rich window of a given size, if that size is well below the truth table's. -/
theorem rich_window_of_size_rare (pos : 0 < γ) (le : γ ≤ 1) (hn : 1 ≤ n) (small : ∀ i, size i ≤ (2 ^ n) ^ 2)
    (saving : ℝ) : fraction (fun f => size 0 * size 1 + 1 + saving ≤ γ ^ 3 * (2 ^ n) ^ 2 / 288 ∧
      ∃ (π : PSM 2 n) (W : Window π), (fun i => #(W i)) = size ∧ W.IsRich f γ (2 ^ 12 * n / γ ^ 3)) ≤
    2 ^ (-saving) := by
  refine (fraction_mono ?_).trans
    ((worth_noisy pos le).incompressible (isCode_description small) Description.decode saving)
  rintro f ⟨room, π, W, rfl, rich⟩
  obtain ⟨d, large, pays⟩ := rich.exists_description pos hn
  have bits_nonneg : 0 ≤ 36 / γ ^ 2 * (d.2.map patchBits).sum :=
    mul_nonneg (by positivity) (List.sum_nonneg (List.forall_mem_map.2 fun _ _ => patchBits_nonneg _))
  have fine_nonneg : 0 ≤ (2 + γ) * #(wrong d.decode f) := by positivity
  have half : 36 / γ ^ 2 * (d.2.map patchBits).sum ≤ #(filled d.decode) := by linarith
  refine ⟨d, ?_, ?_⟩
  · rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at half
    rw [Description.bits]
    linarith [mul_le_mul_of_nonneg_left large.le (sq_nonneg γ)]

/-- **Few functions have a small rich window.** -/
theorem rich_window_rare (pos : 0 < γ) (le : γ ≤ 1) (hn : 1 ≤ n) (room : 1 + 5 * n ≤ γ ^ 3 * (2 ^ n) ^ 2 / 1000) :
    fraction (fun f => ∃ (π : PSM 2 n) (W : Window π), (∀ i, 0 < #(W i)) ∧
      #(W 0) * #(W 1) ≤ γ ^ 3 * (2 ^ n) ^ 2 / 512 ∧ W.IsRich f γ (2 ^ 12 * n / γ ^ 3)) ≤ 2 ^ (-n : ℝ) := by
  refine (fraction_mono ?_).trans ((Law.pr_exists_le_card_mul_const _ fun size : Fin 2 → Fin ((2 ^ n) ^ 2) =>
    rich_window_of_size_rare (size := fun i => size i) pos le hn (fun i => (size i).2.le) (5 * n)).trans_eq ?_)
  · rintro f ⟨π, W, nonempty, area, rich⟩
    have : #(W 0) * #(W 1) < (2 ^ n) ^ 2 := by
      have table : (0 : ℝ) < (2 ^ n) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 3) pos.le le) table.le
      exact_mod_cast (by linarith : (#(W 0) * #(W 1) : ℝ) < (2 ^ n) ^ 2)
    have small : ∀ i, #(W i) < (2 ^ n) ^ 2 := Fin.forall_fin_two.2
      ⟨(Nat.le_mul_of_pos_right _ (nonempty 1)).trans_lt this, (Nat.le_mul_of_pos_left _ (nonempty 0)).trans_lt this⟩
    exact ⟨fun i => ⟨_, small i⟩, by linarith [n.cast_nonneg (α := ℝ)], π, W, rfl, rich⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring

end CostOfPrivacy.TwoMessages
