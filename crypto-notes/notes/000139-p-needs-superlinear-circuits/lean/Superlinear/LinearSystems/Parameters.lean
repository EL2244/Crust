import Superlinear.LinearSystems.Predictor
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-! # The choice of parameters (Section 21.1)

We ask the bound for predictors for a word length `w` of at most `p = √(log n)`, where the paper has `p = (log n) / 4`.
It comes with a digit length `d ≥ p ^ δ`.

The grid has one column for each layer of the switching network, which makes `m = (w / d) d² = w d` columns, and it has
one row for each word of as many lists as fit into the system. Every overhead in the reduction is then a fixed power of
`d`. This file has only the arithmetic. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Filter

/-! ## What the lengths must satisfy -/

/-- The inequalities between the size `n` of the system, the digit length `d` and the word length `w`. The numbers `e`
and `c` are those of `TallProductsAreCheap`. A cell of the grid has 6 vertices and a vertex has `3 * degree n` unknowns,
so a cell takes up `18 * degree n` unknowns. -/
structure Suitable (e c n d w : ℕ) : Prop where
  /-- One factor `d` absorbs the constants in the predictor's size (`predictorCost_le`). -/
  digit_large : 2 * c + 41 ≤ d
  digit_le : d ≤ w
  /-- Another absorbs the unknowns of a cell, and the loss from rounding the number of lists to a power of two. -/
  degree_le : 2 * (18 * degree n) ≤ d
  /-- The grid is one of those in the graph. -/
  columns_le_log : w * d ≤ Nat.log 2 n
  /-- The change of basis is cheap. -/
  columns_le_pow : w * d ≤ d ^ e
  /-- One list has enough words for a nearly uniform small matrix, and for the change of basis. -/
  many_words : w ^ 4 + w ^ c + 4 ≤ 2 ^ w
  one_list_fits : 18 * degree n * (w * d * 2 ^ w) ≤ n

variable {e c n d w : ℕ}

/-- The largest power of two of lists that fits fills the system up to a factor `d`. -/
theorem Suitable.exists_lists (h : Suitable e c n d w) : ∃ t : ℕ, t.isPowerOfTwo ∧
    6 * (w * d * (t * 2 ^ w)) ≤ vertices n ∧ n ≤ d * (t * 2 ^ w * (w * d)) := by
  have hg := (hasDegree_graph n 0).pos
  have hd : 0 < d := by have := h.digit_large; omega
  have hw : 0 < w := hd.trans_le h.digit_le
  obtain ⟨size, hsize⟩ : ∃ size, size = 18 * degree n * (w * d * 2 ^ w) := ⟨_, rfl⟩
  have pos : 0 < size := by rw [hsize]; positivity
  have below := (Nat.le_div_iff_mul_le pos).1 (Nat.pow_log_le_self 2 (Nat.div_pos (hsize ▸ h.one_list_fits) pos).ne')
  have above := (Nat.div_lt_iff_lt_mul pos).1 (Nat.lt_pow_succ_log_self (b := 2) (by omega) (n / size))
  rw [Nat.pow_succ] at above
  refine ⟨2 ^ Nat.log 2 (n / size), ⟨_, rfl⟩, ?_⟩
  generalize 2 ^ Nat.log 2 (n / size) = t at below above
  subst hsize
  exact ⟨(Nat.le_div_iff_mul_le (by omega)).2 (le_of_eq_of_le (by ring) below),
    above.le.trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ h.degree_le))⟩

/-- What the reduction needs of a grid for `t` lists whose addresses have `r` digits. -/
structure Layout (c n d w r t : ℕ) : Prop where
  digits : r * d = w
  lists : t.isPowerOfTwo
  words : Fintype.card (Position (Fin t) r d) = t * 2 ^ w
  fits : Fits n (Fin t) r d (w * d)
  /-- The small matrix is large enough to force the rank `w`. -/
  wide : 5 * w + 18 ≤ w * d
  /-- There are more words than it has entries. -/
  many : w * d * (w * d) + 4 ≤ Fintype.card (Position (Fin t) r d)
  /-- There are enough words for the change of basis. -/
  tall : d ^ c ≤ Fintype.card (Position (Fin t) r d)
  /-- The system has at most `d` unknowns for each cell. -/
  filled : n ≤ d * (t * 2 ^ w * (w * d))

theorem Suitable.exists_layout (h : Suitable e c n d w) (hd : d.isPowerOfTwo) (hw : w.isPowerOfTwo) :
    ∃ r t, Layout c n d w r t := by
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := hw
  have large := h.digit_large
  have hdw := h.digit_le
  obtain ⟨r, digits⟩ : ∃ r, r * d = w := ⟨2 ^ (j - i), by
    rw [hi, hj] at hdw ⊢
    rw [← pow_add, Nat.sub_add_cancel ((Nat.pow_le_pow_iff_right (by omega)).1 hdw)]⟩
  obtain ⟨t, lists, room, filled⟩ := h.exists_lists
  have words : Fintype.card (Position (Fin t) r d) = t * 2 ^ w := by simp [← digits, mul_comm r, pow_mul]
  have fits : Fits n (Fin t) r d (w * d) :=
    { columns := by rw [← digits, mul_assoc]
      digit_mem := mem_lengths ⟨i, hi⟩ ((Nat.le_mul_of_pos_left d (by omega)).trans h.columns_le_log)
      columns_mem := mem_lengths ⟨j + i, by rw [hi, hj, pow_add]⟩ h.columns_le_log
      room := by rwa [words] }
  have wide : w * 23 ≤ w * d := Nat.mul_le_mul_left w (by omega)
  have entries : w * d * (w * d) ≤ w ^ 4 := le_of_le_of_eq (b := w * w * (w * w)) (by gcongr) (by ring)
  have tall : d ^ c ≤ w ^ c := Nat.pow_le_pow_left hdw c
  have many : w ^ 4 + w ^ c + 4 ≤ t * 2 ^ w :=
    h.many_words.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_isPowerOfTwo lists))
  exact ⟨r, t, { digits, lists, words, fits, filled, wide := by omega, many := by omega, tall := by omega }⟩

/-- If the solver has `d` gates for each unknown, then the predictor has `d ^ 6` for each cell of the grid. The change
of basis is the largest part. -/
theorem predictorCost_le {s cells : ℕ} (large : 2 * c + 41 ≤ d) (filled : n ≤ d * cells) (small : s ≤ n * d) :
    predictorCost s n d cells (c * d ^ 5 * cells) ≤ d ^ 6 * cells := by
  have lower : 2 + 8 * d + 13 * d ^ 2 + 18 * d ^ 3 ≤ 41 * d ^ 5 := by
    have : d ≤ d ^ 5 := Nat.le_self_pow (by omega) d
    have : d ^ 2 ≤ d ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have : d ^ 3 ≤ d ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have solver : s ≤ d * cells * d := small.trans (Nat.mul_le_mul_right d filled)
  calc _ ≤ predictorCost (d * cells * d) (d * cells) d cells (c * d ^ 5 * cells) := by
        unfold predictorCost diagonalCost
        gcongr
    _ = (2 + 8 * d + 13 * d ^ 2 + 18 * d ^ 3 + 2 * c * d ^ 5) * cells := by
        unfold predictorCost diagonalCost
        ring
    _ ≤ (41 * d ^ 5 + 2 * c * d ^ 5) * cells := Nat.mul_le_mul_right _ (Nat.add_le_add_right lower _)
    _ = (2 * c + 41) * (d ^ 5 * cells) := by ring
    _ ≤ d * (d ^ 5 * cells) := Nat.mul_le_mul_right _ large
    _ = _ := by ring

/-! ## They satisfy it for large `n`

The tactic `growth` of the shared library compares rates of growth. Below, `l` stands for `log n`. -/

theorem tendsto_log : Tendsto (Nat.log 2) atTop atTop := Nat.tendsto_log_atTop one_lt_two

theorem tendsto_sqrt_log : Tendsto (fun n => (Nat.log 2 n).sqrt) atTop atTop := Nat.tendsto_sqrt_atTop.comp tendsto_log

theorem exists_many_words (c : ℕ) : ∃ w₀ : ℕ, ∀ w ≥ w₀, w ^ 4 + w ^ c + 4 ≤ 2 ^ w := by growth

/-- The lower bound `p ^ δ` on the digit length outgrows every multiple of the degree of the graph. -/
theorem eventually_degree_le {δ : ℝ} (hδ : 0 < δ) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((C * degree n : ℕ) : ℝ) ≤ ((Nat.log 2 n).sqrt : ℝ) ^ δ := by
  have : ∀ᶠ l : ℕ in atTop, C * (42 * ((Nat.log 2 l : ℝ) + 1) ^ 2) ≤ (l.sqrt : ℝ) ^ δ := by growth
  exact (tendsto_log.eventually this).mono fun n h => by unfold degree; exact_mod_cast h

/-- There is room for `√n` rows of `log² n` unknowns. -/
theorem eventually_room : ∀ᶠ n : ℕ in atTop, Nat.log 2 n * (Nat.log 2 n * 2 ^ (Nat.log 2 n / 2)) ≤ n := by
  have : ∀ᶠ l : ℕ in atTop, l ^ 2 * 2 ^ (l / 2) ≤ 2 ^ l := by growth
  filter_upwards [tendsto_log.eventually this, eventually_ge_atTop 1] with n room hn
  rw [← mul_assoc, ← sq]
  exact room.trans (Nat.pow_log_le_self 2 (by omega))

theorem le_pow_of_rpow_le {δ : ℝ} {p : ℕ} (hδ : 0 < δ) (hd : 1 ≤ d) (long : (p : ℝ) ^ δ ≤ d) : p ≤ d ^ ⌈δ⁻¹⌉₊ := by
  have power : (p : ℝ) ≤ (d : ℝ) ^ ⌈δ⁻¹⌉₊ := calc
    (p : ℝ) ≤ (d : ℝ) ^ δ⁻¹ := (Real.le_rpow_inv_iff_of_pos p.cast_nonneg d.cast_nonneg hδ).2 long
    _ ≤ (d : ℝ) ^ (⌈δ⁻¹⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hd) (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _
  exact_mod_cast power

/-- **For large `n`, all lengths that the bound for predictors may choose below `√(log n)` are suitable.** -/
theorem eventually_suitable {δ : ℝ} (hδ : 0 < δ) : ∃ e, ∀ c, ∀ᶠ n : ℕ in atTop, ∀ d w : ℕ,
    ((Nat.log 2 n).sqrt : ℝ) ^ δ ≤ d → d ≤ w → w ≤ (Nat.log 2 n).sqrt → Suitable e c n d w := by
  refine ⟨⌈δ⁻¹⌉₊ + 1, fun c => ?_⟩
  obtain ⟨w₀, many⟩ := exists_many_words c
  filter_upwards [eventually_degree_le hδ (2 * c + 41 + w₀), eventually_degree_le hδ (2 * 18), eventually_room]
    with n constants cell room d w long hdw short
  replace constants : 2 * c + 41 + w₀ ≤ d :=
    (Nat.le_mul_of_pos_right _ (hasDegree_graph n 0).pos).trans (Nat.cast_le.1 (constants.trans long))
  replace cell : 2 * 18 * degree n ≤ d := Nat.cast_le.1 (cell.trans long)
  have columns : w * d ≤ Nat.log 2 n := (Nat.mul_le_mul short (hdw.trans short)).trans (Nat.sqrt_le _)
  have half : w * 2 ≤ Nat.log 2 n := (Nat.mul_le_mul_left w (by omega)).trans columns
  have rows : 2 ^ w ≤ 2 ^ (Nat.log 2 n / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact
    { digit_large := by omega
      digit_le := hdw
      degree_le := by omega
      columns_le_log := columns
      columns_le_pow := Nat.mul_le_mul_right d (short.trans (le_pow_of_rpow_le hδ (by omega) long))
      many_words := many w (by omega)
      one_list_fits := (Nat.mul_le_mul (by omega) (Nat.mul_le_mul columns rows)).trans room }

/-- The lower bound `p ^ δ` on the digit length is at least a fixed power of `log n`. -/
theorem eventually_logb_rpow_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 n ^ (δ / 4) ≤ ((Nat.log 2 n).sqrt : ℝ) ^ δ := by
  have : ∀ᶠ l : ℕ in atTop, l + 1 ≤ l.sqrt ^ 4 := by growth
  filter_upwards [tendsto_log.eventually this, eventually_ge_atTop 1] with n large hn
  generalize (Nat.log 2 n).sqrt = p at *
  have logb_le : Real.logb 2 n ≤ (p : ℝ) ^ 4 := (Real.logb_lt_natLog_two_add_one n).le.trans (by exact_mod_cast large)
  calc Real.logb 2 n ^ (δ / 4) ≤ ((p : ℝ) ^ 4) ^ (δ / 4) :=
        Real.rpow_le_rpow (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.2 hn)) logb_le (by positivity)
    _ = (p : ℝ) ^ δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]; congr 1; push_cast; ring

end Superlinear.LinearSystems
