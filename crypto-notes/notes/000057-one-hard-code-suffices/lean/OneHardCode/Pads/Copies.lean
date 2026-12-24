import OneHardCode.Pads.Phases

/-!
# Pads on copies of a matrix

This file fixes the sizes of the stages, and proves that `U ⊗ I` is a codeword up to low rank, for every matrix `U` (Lemma
11.9). Each size is a unit `b` times a fixed power of one number `X`, which exceeds all constants and logarithms. The
exponents are not optimized. What matters is that they do not depend on the number of stages.

The stages of the second phase grow in the paper. Here they all have one size. Stage `i` has `Θ(i)` times as many index bits
to give to the selector as the first, so the bits that the stages add to the width form a harmonic series.
-/

noncomputable section
namespace OneHardCode.Pads
open Complexity Fintype Matrix
open scoped Kronecker

/-- The harmonic series with numerator `u`, with each term rounded down. -/
def series (u i : ℕ) : ℕ := ∑ t ∈ Finset.range i, u / (t + 1)

theorem series_le (u : ℕ) {i X : ℕ} (large : 4 ≤ X) (h : i < 2 ^ X) : series u i ≤ X * u := by
  have bound : (harmonic (2 ^ X) : ℝ) ≤ X := (harmonic_le_one_add_log _).trans <| by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    nlinarith [Real.log_two_lt_d9, show (4 : ℝ) ≤ X from mod_cast large]
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono h.le)).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  grw [Nat.cast_mul, ← bound, harmonic, Nat.cast_sum, Rat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ => Nat.cast_div_le.trans_eq (by simp [div_eq_inv_mul])

/-- Sizes that suit the tools. -/
structure Scale (T : Tools) where
  /-- The ratio between one size and the next. -/
  X : ℕ
  /-- The units of the first and of the second phase. -/
  (b u : ℕ)
  /-- There are at most `R` stages. Each packs its cells on a grid of dimension `D`, at the cost of `δ` bits. -/
  (R D δ : ℕ)
  unit : u = X ^ 32 * b
  large : 10 * (T.steps * T.j) + 576 * T.j + 1000 ≤ X
  stages : T.N ≤ R * b
  log : R + 1 < 2 ^ X
  root : T.N ≤ D * D
  packing : (X ^ 33 + 6) * (D + 1) ≤ δ
  overhead : (R + 1) * (δ + 10) ≤ b
  secret : T.s₀ ≤ b
  gain : T.g = X ^ 2 * u
  cost : T.σ ≤ X ^ 3 * u

namespace Scale
variable {T : Tools} (c : Scale T)

/-- Different powers of `X` are far apart. -/
theorem gap (v : ℕ) {i j : ℕ} (h : i < j := by omega) : 1000 * (c.X ^ i * v) ≤ c.X ^ j * v := by
  have large : 1000 ≤ c.X := le_add_self.trans c.large
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right v ((Nat.mul_le_mul_right _ large).trans (pow_succ' c.X i ▸ Nat.pow_le_pow_right (by omega) h))

/-- Everything that is negligible against the unit. -/
theorem small : 1000 ≤ c.X ∧ 1000 * c.X ≤ c.X ^ 33 ∧ c.X ^ 33 + 6 ≤ c.δ ∧ c.δ + 10 ≤ c.b ∧ T.s₀ ≤ c.b ∧ 1000 * c.b ≤ c.u ∧
    1000 * c.u ≤ c.X * c.u ∧ 1000 * (c.X * c.u) ≤ T.g ∧ 1000 * T.g ≤ c.X ^ 3 * c.u :=
  ⟨le_add_self.trans c.large, by simpa using c.gap (i := 1) (j := 33) 1, (Nat.le_mul_of_pos_right _ c.D.succ_pos).trans c.packing,
    (Nat.le_mul_of_pos_left _ c.R.succ_pos).trans c.overhead, c.secret, by simpa [c.unit] using c.gap (i := 0) (j := 32) c.b,
    by simpa using c.gap (i := 0) (j := 1) c.u, by simpa [c.gain] using c.gap (i := 1) (j := 2) c.u,
    by rw [c.gain]; exact c.gap c.u⟩

/-- The bits that shortening adds to the width. -/
theorem wider {v : ℕ} (pos : 0 < v) : v + T.steps * (T.j * (v + 2 + 1)) ≤ c.X * v := by
  linarith [Nat.mul_le_mul_right v c.large, Nat.le_mul_of_pos_right (T.steps * T.j) pos, Nat.zero_le (T.j * v),
    Nat.zero_le (T.steps * T.j)]

/-- The copies that shortening needs. -/
theorem room (i v : ℕ) : 576 * (c.X ^ i * v) + T.j * (576 * (c.X ^ i * v)) + 90 * (c.X ^ i * v) ≤ c.X ^ (i + 1) * v := by
  rw [pow_succ]
  linarith [Nat.mul_le_mul_right (c.X ^ i * v) c.large, Nat.zero_le (T.steps * T.j * (c.X ^ i * v)), (c.X ^ i * v).zero_le]

theorem selects (i : ℕ) {s v : ℕ} (short : s < 3 * (c.X ^ i * v)) : Selects s (576 * (c.X ^ (i + i) * v)) (v + 2) := by
  have := Nat.le_mul_of_pos_left v (Nat.one_le_pow i c.X (by have := c.small; omega))
  exact Pads.selects _ short (Nat.pos_of_ne_zero fun h => by simp [h] at short) (by omega) (le_of_eq (by ring))

/-- The factorization of matrices on `l` bits, after `i` stages of the second phase. -/
def Stage (i l : ℕ) : Prop :=
  Factored (fun U : Square l => U) (W := l + 2 * (c.X * c.u) + series c.u i + i * (c.δ + 10))
    (a := 256 * (i * (c.X ^ 6 * c.u)) + 600 * c.u) (s := c.X ^ 3 * c.u) (h := c.X ^ 33)
    (r := 2 ^ (l - 2 * c.u + i * (c.δ + 10))) (loss T.κ ((i + 1) * (c.X ^ 33 * T.N)))

/-- The first phase, with `X ^ 32` stages, provides the start. -/
theorem stage_zero (fits : 2 * (c.X ^ 16 * c.u) ≤ T.N) : c.Stage 0 (c.X ^ 16 * c.u) := by
  have small := c.small
  have := c.root
  have size : c.X ^ 32 * (c.X ^ 16 * c.b) = c.X ^ 16 * c.u := by rw [c.unit]; ring
  have width : c.X ^ 33 * c.b + c.X ^ 32 * (c.X ^ 16 * c.b + c.X * c.b) = c.X ^ 16 * c.u + 2 * (c.X * c.u) := by rw [c.unit]; ring
  have factors : c.X ^ 32 * (T.steps * T.j) ≤ c.X ^ 33 := pow_succ c.X 32 ▸ Nat.mul_le_mul_left _ (by have := c.large; omega)
  have lost : c.X ^ 32 * (6 * T.N + T.steps * (9 * T.N)) ≤ c.X ^ 33 * T.N := by
    have : 6 + 9 * T.steps ≤ c.X := by have := c.large; have := Nat.le_mul_of_pos_right T.steps T.pos; omega
    linarith [Nat.mul_le_mul_right (c.X ^ 32 * T.N) this]
  have room : _ ≤ c.X ^ 33 * c.b := c.room 32 c.b
  have := c.unit
  have : 1000 * c.b ≤ c.X ^ 16 * c.b := by simpa using c.gap (i := 0) (j := 16) c.b
  have := c.gap (i := 16) (j := 32) c.b
  have := c.gap (i := 3) (j := 16) c.u
  have := c.wider (v := c.b) (by omega)
  have first := first_phase T (H := c.X ^ 16 * c.b) (D := c.D) (δ := c.δ) (ω := 576 * (c.X ^ 32 * c.b)) (f := c.b + 2)
    (E := c.X * c.b) (W := c.X ^ 33 * c.b) (c.selects 16 (by omega)) (by omega) (by omega) (by omega) (by omega) (c.X ^ 32)
    ((Nat.mul_le_mul_right _ (by omega)).trans c.packing) (by omega)
  rw [size] at first
  exact first.mono (Nat.zero_le _) (by omega)

/-- One stage of the second phase: a larger matrix, and then a shorter secret with the same number of factors. -/
theorem stage_succ {i l H : ℕ} (before : c.Stage i l) (reached : c.X ^ 16 * c.u + i * (c.X ^ 7 * c.u) ≤ l)
    (step : H ≤ c.X ^ 7 * c.u) (fits : l + c.X ^ 16 * c.u ≤ T.N) (count : i ≤ c.R) : c.Stage (i + 1) (l + H) := by
  have small := c.small
  have := c.root
  have := c.cost
  have gaps : 1000 * (c.X ^ 3 * c.u) ≤ c.X ^ 6 * c.u ∧ 1000 * (c.X ^ 6 * c.u) ≤ c.X ^ 7 * c.u ∧
    1000 * (c.X ^ 7 * c.u) ≤ c.X ^ 14 * c.u ∧ 1000 * (c.X ^ 15 * c.u) ≤ c.X ^ 16 * c.u := ⟨c.gap _, c.gap _, c.gap _, c.gap _⟩
  have : 1000 * (i * (c.X ^ 6 * c.u)) ≤ i * (c.X ^ 7 * c.u) := by linarith [Nat.mul_le_mul_left i gaps.2.1]
  have room : _ ≤ c.X ^ 15 * c.u := c.room 14 c.u
  have := c.wider (v := c.u) (by omega)
  -- All stages together add little to the width and the rank.
  have := series_le c.u (by omega) ((Nat.le_succ_of_le count).trans_lt c.log)
  have packing := (Nat.mul_le_mul_right (c.δ + 10) (Nat.le_succ_of_le count)).trans c.overhead
  have := Nat.div_le_self c.u (i + 1)
  have merging : c.X * T.σ ≤ c.X ^ 6 * c.u := by
    have := c.gap (i := 4) (j := 6) c.u
    have : c.X * T.σ ≤ c.X ^ 4 * c.u := (Nat.mul_le_mul_left _ c.cost).trans_eq (by ring)
    omega
  have lost : c.X * (21 * T.N) + 15 * T.N ≤ c.X ^ 33 * T.N :=
    le_of_eq_of_le (by ring) (Nat.mul_le_mul_right T.N (show 21 * c.X + 15 ≤ c.X ^ 33 by omega))
  -- With `i + 1` times as many index bits, the selector adds `i + 1` times fewer.
  have selects : Selects (c.X ^ 3 * c.u) (256 * (i * (c.X ^ 6 * c.u) + c.X ^ 6 * c.u)) (c.u / (i + 1) + 1 + 2) :=
    Pads.selects (2 * (c.X ^ 3 * c.u)) (by omega) (Nat.succ_pos _) (by omega) ((le_of_eq_of_le (by ring)
      (Nat.mul_le_mul_left (256 * (c.X ^ 6 * c.u)) (Nat.lt_mul_div_succ c.u (show 0 < i + 1 by omega)).le)).trans_eq (by ring))
  rw [Stage, show series c.u (i + 1) = series c.u i + c.u / (i + 1) from Finset.sum_range_succ _ _,
    Nat.succ_mul i, Nat.succ_mul i, Nat.succ_mul (i + 1)]
  generalize c.u / (i + 1) = term at *
  refine ((Factored.larger (H := H) before (by omega) c.packing).refresh T (ω := 576 * (c.X ^ 14 * c.u)) (f := c.u + 2)
    (c.selects 7 (by omega)) (selects.mono c.cost) (c.X ^ 15 * c.u) (c.X * c.u) c.X (l + H - 2 * c.u + i * (c.δ + 10) + c.δ)
    (by omega) (by omega) (by omega) (by have := c.large; omega) (by omega) (by omega)).mono ?_ (by omega)
  rw [← pow_add, show H + c.δ + (l - 2 * c.u + i * (c.δ + 10)) = l + H - 2 * c.u + i * (c.δ + 10) + c.δ by omega,
    ← mul_two, ← pow_succ]
  exact two_pow_le (by omega)

/-- **The second phase** reaches every size. -/
theorem exists_stage {l : ℕ} (large : c.X ^ 16 * c.u ≤ l) (fits : l + c.X ^ 16 * c.u ≤ T.N) :
    ∃ i ≤ c.R + 1, 500 * (i * (c.X ^ 6 * c.u)) ≤ l ∧ c.Stage i l := by
  have small := c.small
  have := c.gap (i := 3) (j := 7) c.u
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le large
  have count {i} (h : i * (c.X ^ 7 * c.u) ≤ k) : i ≤ c.R :=
    Nat.le_of_mul_le_mul_right (c := c.b) (((Nat.mul_le_mul_left i (by omega)).trans h).trans
      (le_trans (by omega) c.stages)) (by omega)
  have full (i) (h : i * (c.X ^ 7 * c.u) ≤ k) : c.Stage i (c.X ^ 16 * c.u + i * (c.X ^ 7 * c.u)) := by
    induction i with
    | zero => simpa using c.stage_zero (by omega)
    | succ i ih =>
      rw [Nat.succ_mul] at h ⊢
      rw [← add_assoc]
      exact c.stage_succ (ih (by omega)) le_rfl le_rfl (by omega) (count (by omega))
  have whole := Nat.div_mul_le_self k (c.X ^ 7 * c.u)
  have last := c.stage_succ (full _ whole) le_rfl (Nat.mod_lt k (by omega)).le (by omega) (count whole)
  rw [add_assoc, Nat.div_add_mod'] at last
  refine ⟨k / (c.X ^ 7 * c.u) + 1, Nat.succ_le_succ (count whole), ?_, last⟩
  have := c.gap (i := 7) (j := 16) c.u
  have := Nat.mul_le_mul_left (k / (c.X ^ 7 * c.u) + 1) (c.gap (i := 6) (j := 7) c.u)
  rw [mul_left_comm, Nat.succ_mul _ (c.X ^ 7 * c.u)] at this
  omega

/-- **Pads on copies.** For relative rank `2 ^ (-b)`, the numbers of copies and of public matrices have `X ^ 69 * b` bits. -/
theorem spanned {l : ℕ} (large : c.X ^ 69 * c.b ≤ l) (fits : l + 2 * (c.X ^ 69 * c.b) ≤ T.N) :
    Spanned (fun U : Square l => U ⊗ₖ (1 : Square (c.X ^ 69 * c.b))) (c.X ^ 69 * c.b) (2 ^ (l + c.X ^ 69 * c.b - c.b))
      (loss T.κ ((c.R + 44) * (c.X ^ 33 * T.N))) := by
  have small := c.small
  have : 1000 * (c.X ^ 3 * c.u) ≤ c.X ^ 6 * c.u ∧ 1000 * (c.X ^ 7 * c.u) ≤ c.X ^ 16 * c.u := ⟨c.gap _, c.gap _⟩
  have top : c.X ^ 37 * c.u = c.X ^ 69 * c.b := by rw [c.unit]; ring
  have := c.gap (i := 16) (j := 37) c.u
  have := c.gap (i := 36) (j := 37) c.u
  have : 2 * c.X ^ 33 * T.σ ≤ 2 * (c.X ^ 36 * c.u) := (Nat.mul_le_mul_left _ c.cost).trans_eq (by ring)
  obtain ⟨i, count, acts, factored⟩ := c.exists_stage (l := l) (by omega) (by omega)
  have room : _ ≤ c.X ^ 7 * c.u := c.room 6 c.u
  have := c.wider (v := c.u) (by omega)
  have := series_le c.u (by omega) (count.trans_lt c.log)
  have := (Nat.mul_le_mul_right (c.δ + 10) count).trans c.overhead
  refine (Factored.spanned T factored (ω := 576 * (c.X ^ 6 * c.u)) (f := c.u + 2) (c.selects 3 (by omega)) (c.X * c.u)
    (2 * c.X ^ 33) (l - 2 * c.u) (c.X ^ 69 * c.b)
    (by omega) (by omega) (by have := c.large; omega) (by omega) (by omega) (by omega)).mono
    (c.cost.trans (by omega)) ?_ (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show i + 43 ≤ c.R + 44 by omega)))
  refine (mul_le_two_pow (x := l - c.u + 1) ?_ le_rfl).trans (two_pow_le (by omega))
  rw [pow_succ 2 (l - c.u), mul_two]
  exact Nat.add_le_add (two_pow_le (by omega)) (two_pow_le (by omega))

end Scale
end OneHardCode.Pads
