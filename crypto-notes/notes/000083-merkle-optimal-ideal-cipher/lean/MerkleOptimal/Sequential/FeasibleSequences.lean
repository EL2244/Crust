import Mathlib

/-!
# Feasible sequences

Eve raises her threshold after every heavy query. A *feasible sequence* (Section 9) lists her thresholds, each with the
three reserves of the potential. Lemma 9.2 builds four of them. The theorems use the last, and the second shows the idea
best.

The paper also asks for `ε < 1 / 2`. Lemma 9.1 does not need that, so we drop it, and our last two sequences end with
`ε = 1 / 2`. The sequences (i) and (iv) also differ a little from the paper's, with the same bounds.
-/

noncomputable section
namespace MerkleOptimal

/-- One term `(ε_j, c_j, d_j, λ_j)` of a sequence. It lasts until the next heavy query. -/
structure Stage where
  /-- Eve's threshold is `ε / β`. -/
  ε : ℝ
  /-- This reserve is released as the parties ask their queries, and covers the chance of a failure. -/
  c : ℝ
  /-- This reserve is released as Eve finds the parties' entries, and covers the growth of all three. -/
  d : ℝ
  /-- The reserve `λ` covers the final guess, and has grown to 1 by the time Eve gives up. -/
  lam : ℝ

namespace Stage

/-- The three reserves together. -/
def W (s : Stage) : ℝ := s.lam + 2 * s.c + 2 * s.d

/-- The conditions on one stage. `V` bounds `2 c + 2 d` throughout the sequence. -/
structure Valid (V : ℝ) (s : Stage) : Prop where
  ε_pos : 0 < s.ε
  c_nonneg : 0 ≤ s.c
  d_nonneg : 0 ≤ s.d
  le_V : 2 * s.c + 2 * s.d ≤ V
  covers_guess : 2 * s.ε ≤ s.lam
  covers_failure : s.ε * (1 + V - s.W) ≤ s.c * (1 - 2 * s.ε)

/-- The conditions on two stages in a row. -/
structure Next (μ : ℝ) (s s' : Stage) : Prop where
  c_le : s.c ≤ s'.c
  d_le : s.d ≤ s'.d
  covers_growth : s'.W - s.W ≤ s'.d * s.ε / μ

end Stage

/-- The stage `s`, followed by the stages `later`, is a feasible sequence for `μ`. Its *length* is that of `later`. -/
inductive Feasible (μ V : ℝ) : (s : Stage) → (later : List Stage) → Prop
  | last {s} : s.Valid V → 1 ≤ s.lam → Feasible μ V s []
  | cons {s s' later} : s.Valid V → s.Next μ s' → Feasible μ V s' later → Feasible μ V s (s' :: later)

/-- The stage `s` begins a feasible sequence of length `N`. -/
def Stage.Begins (s : Stage) (μ V : ℝ) (N : ℕ) : Prop := ∃ later, Feasible μ V s later ∧ later.length = N

variable {μ V γ c : ℝ} {s s' : Stage} {N : ℕ}

theorem Feasible.valid {later : List Stage} (h : Feasible μ V s later) : s.Valid V := by cases h <;> assumption

theorem Stage.Valid.W_nonneg (valid : s.Valid V) : 0 ≤ s.W := by
  unfold Stage.W
  linarith [valid.ε_pos, valid.covers_guess, valid.c_nonneg, valid.d_nonneg]

theorem Stage.Valid.begins (valid : s.Valid V) (last : 1 ≤ s.lam) : s.Begins μ V 0 := ⟨[], .last valid last, rfl⟩

theorem Stage.Begins.cons (h : s'.Begins μ V N) (valid : s.Valid V) (next : s.Next μ s') : s.Begins μ V (N + 1) := by
  obtain ⟨later, feasible, rfl⟩ := h
  exact ⟨s' :: later, .cons valid next feasible, rfl⟩

/-- Sequences are built backwards: `stage k` comes `k` queries before `stage 0`. -/
theorem Stage.begins_add (stage : ℕ → Stage) (start : (stage 0).Begins μ V N) (n : ℕ)
    (h : ∀ k < n, (stage (k + 1)).Valid V ∧ (stage (k + 1)).Next μ (stage k)) : (stage n).Begins μ V (N + n) := by
  induction n with
  | zero => exact start
  | succ n ih => exact (ih fun k lt => h k (by omega)).cons (h n n.lt_succ_self).1 (h n n.lt_succ_self).2

/-! ## Two simple sequences -/

/-- **Lemma 9.2(i).** With a fixed threshold, a length of order `μ / γ²` is enough. This is the order of Barak and
Mahmoody's bound. -/
theorem fixed_threshold (hμ : 0 < μ) (pos : 0 < γ) (le_one : γ ≤ 1) (long : 37 * μ / γ ^ 2 ≤ N) :
    ∃ (s : Stage) (V : ℝ), s.Begins μ V N ∧ s.W ≤ γ := by
  let δ := γ ^ 2 / (37 * μ)
  let stage (k : ℕ) : Stage := ⟨γ / 10, γ / 8, 10 * γ / 37, γ / 5 + (N - k) * δ⟩
  have valid k (le : k ≤ N) : (stage k).Valid (2 * (γ / 8) + 2 * (10 * γ / 37)) := by
    have spent : 0 ≤ (N - k) * δ := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 le)) (by positivity)
    constructor <;> simp only [stage, Stage.W] <;>
      linarith [mul_nonneg pos.le spent, mul_nonneg pos.le (sub_nonneg.2 le_one)]
  have next k : (stage (k + 1)).Next μ (stage k) :=
    ⟨le_rfl, le_rfl, le_of_eq (by simp only [stage, Stage.W, δ]; push_cast; field_simp; ring)⟩
  have grown : 1 ≤ N * δ :=
    le_of_eq_of_le (by simp only [δ]; field_simp) (mul_le_mul_of_nonneg_right long (by positivity))
  have last : 1 ≤ (stage 0).lam := by simp only [stage]; push_cast; linarith
  have begins := Stage.begins_add stage ((valid 0 N.zero_le).begins last) N fun k lt => ⟨valid _ lt, next k⟩
  exact ⟨stage N, _, by rwa [zero_add] at begins, by simp only [stage, Stage.W]; linarith⟩

/-- **Lemma 9.2(ii).** With a threshold that is about inversely proportional to the remaining budget, order `μ / γ` is
enough. -/
theorem rising_threshold (hμ : 0 < μ) (pos : 0 < γ) (long : 108 * μ / γ ≤ N) :
    ∃ s : Stage, s.Begins μ 2 N ∧ s.W ≤ γ := by
  let ε (k : ℕ) : ℝ := 6 * μ / (36 * μ + k)
  let stage (k : ℕ) : Stage := ⟨ε k, 3 * ε k, 3 * ε k, 6 * ε k⟩
  have ε_anti : Antitone ε := fun k l le => by unfold ε; gcongr
  have ε_zero : ε 0 = 1 / 6 := by simp only [ε, Nat.cast_zero, add_zero]; field_simp; ring
  have valid k : (stage k).Valid 2 := by
    have : 0 < ε k := by positivity
    constructor <;> simp only [stage, Stage.W] <;> linarith [ε_anti k.zero_le, sq_nonneg (ε k)]
  have next k : (stage (k + 1)).Next μ (stage k) := by
    have le : 3 * ε (k + 1) ≤ 3 * ε k := by linarith [ε_anti (k.le_add_right 1)]
    exact ⟨le, le, le_of_eq (by simp only [stage, Stage.W, ε]; push_cast; field_simp; ring)⟩
  have last : 1 ≤ (stage 0).lam := by simp only [stage]; linarith
  have begins := Stage.begins_add stage ((valid 0).begins last) N fun k _ => ⟨valid _, next k⟩
  have small : ε N ≤ γ / 18 := (div_le_iff₀ (by positivity)).2 (by linarith [(div_le_iff₀ pos).1 long, mul_pos pos hμ])
  exact ⟨stage N, by rwa [zero_add] at begins, by simp only [stage, Stage.W]; linarith⟩

/-! ## Better constants -/

/-- The late stages. Here `c` and `d` are fixed, and `λ` grows from `2 c` to 1 as `y` falls from 1 to `2 c`. -/
def lateStage (c y : ℝ) : Stage := ⟨c / y, c, 2 * c, 1 + 2 * c - y⟩

theorem lateStage_valid {y : ℝ} (pos : 0 < c) (low : 2 * c ≤ y) (high : y ≤ 1) : (lateStage c y).Valid (6 * c) := by
  have hy : 0 < y := by linarith
  have guess : 2 * (c / y) ≤ 1 + 2 * c - y := by
    rw [← mul_div_assoc, div_le_iff₀ hy]
    linarith [mul_nonneg (sub_nonneg.2 low) (sub_nonneg.2 high)]
  constructor <;> simp only [lateStage, Stage.W] <;> linarith [div_pos pos hy, div_mul_cancel₀ c hy.ne']

/-- The bound of inequality (9.1) on the number of late stages that follow `y`, if each lowers `y` by `θ / y`. -/
def lateLength (θ c y : ℝ) : ℝ := (y ^ 2 - (2 * c) ^ 2) / (2 * θ) + (Real.log y - Real.log (2 * c)) / 2

theorem lateLength_step {θ y : ℝ} (hθ : 0 < θ) (hy : 0 < y) (pos : 0 < y - θ / y) :
    lateLength θ c (y - θ / y) + 1 ≤ lateLength θ c y := by
  have log := Real.log_le_sub_one_of_pos (div_pos pos hy)
  rw [Real.log_div pos.ne' hy.ne'] at log
  have square : ((y - θ / y) ^ 2 - (2 * c) ^ 2) / (2 * θ) + 1 =
      (y ^ 2 - (2 * c) ^ 2) / (2 * θ) + (1 - (y - θ / y) / y) / 2 := by
    field_simp
    ring
  unfold lateLength
  linarith

theorem lateStage_begins (hμ : 0 < μ) (pos : 0 < c) (N : ℕ) {y : ℝ} (low : 2 * c ≤ y) (high : y ≤ 1)
    (long : lateLength (2 * c ^ 2 / μ) c y ≤ N) : (lateStage c y).Begins μ (6 * c) N := by
  have hθ : 0 < 2 * c ^ 2 / μ := by positivity
  generalize defθ : 2 * c ^ 2 / μ = θ at hθ long
  induction N generalizing y with
  | zero =>
    refine (lateStage_valid pos low high).begins (le_sub_iff_add_le.2 (add_le_add le_rfl (not_lt.1 fun lt => ?_)))
    have log := Real.log_le_log (by positivity) low
    have square : 0 < (y ^ 2 - (2 * c) ^ 2) / (2 * θ) := div_pos (sub_pos.2 (by gcongr)) (by positivity)
    rw [lateLength, Nat.cast_zero] at long
    linarith
  | succ N ih =>
    have hy : 0 < y := by linarith
    have shorter : lateLength θ c (max (2 * c) (y - θ / y)) ≤ N := by
      obtain le | le := le_total (y - θ / y) (2 * c)
      · simp [max_eq_left le, lateLength]
      · rw [max_eq_right le]
        linarith [lateLength_step (c := c) hθ hy (by linarith), Nat.cast_succ (R := ℝ) N]
    refine (ih (le_max_left _ _) (max_le (by linarith) (by linarith [div_pos hθ hy])) shorter).cons
      (lateStage_valid pos low high) ⟨le_rfl, le_rfl, ?_⟩
    have allowed : 2 * c * (c / y) / μ = θ / y := by rw [← defθ]; ring
    simp only [lateStage, Stage.W]
    linarith [le_max_right (2 * c) (y - θ / y)]

/-- The late stages by themselves, from `W = γ`. -/
theorem late_stages (hμ : 0 < μ) (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∃ N : ℕ, (lateStage (γ / 8) 1).Begins μ (6 * (γ / 8)) N ∧ N ≤ μ * (16 / γ ^ 2 - 1) + (γ⁻¹ + 3) / 2 := by
  have log : Real.log 1 - Real.log (2 * (γ / 8)) ≤ γ⁻¹ + 1 := by
    rw [← Real.log_div one_ne_zero (by positivity), show 1 / (2 * (γ / 8)) = 2 * 2 * γ⁻¹ by field_simp; ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_mul two_ne_zero two_ne_zero]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.2 pos), Real.log_le_sub_one_of_pos two_pos]
  have square : (1 ^ 2 - (2 * (γ / 8)) ^ 2) / (2 * (2 * (γ / 8) ^ 2 / μ)) = μ * (16 / γ ^ 2 - 1) := by
    field_simp
    ring
  have : 0 ≤ 16 / γ ^ 2 - 1 :=
    sub_nonneg.2 ((one_le_div (by positivity)).2 ((pow_le_one₀ pos.le le_one).trans (by norm_num)))
  have nonneg : 0 ≤ μ * (16 / γ ^ 2 - 1) + (γ⁻¹ + 1) / 2 := by positivity
  refine ⟨_, lateStage_begins hμ (by positivity) _ (by linarith) le_rfl (le_trans ?_ (Nat.le_ceil _)),
    (Nat.ceil_lt_add_one nonneg).le.trans (by linarith)⟩
  unfold lateLength
  linarith

/-- **Lemma 9.2(iii).** -/
theorem short_for_large_loss (hμ : 1 ≤ μ) (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∃ (s : Stage) (V : ℝ) (N : ℕ), s.Begins μ V N ∧ s.W ≤ γ ∧ N ≤ 17 * μ / γ ^ 2 := by
  obtain ⟨N, begins, short⟩ := late_stages (one_pos.trans_le hμ) pos le_one
  refine ⟨_, _, N, begins, by simp only [lateStage, Stage.W]; linarith, short.trans ?_⟩
  simp only [div_eq_mul_inv _ (γ ^ 2), ← inv_pow]
  linarith [(one_le_inv₀ pos).2 le_one, sq_nonneg (γ⁻¹ - 1), mul_le_mul_of_nonneg_right hμ (sq_nonneg γ⁻¹)]

/-- The early stages, for a small loss. All the reserves grow in proportion, until `c = 1 / 20`. -/
def earlyStage (c : ℝ) : Stage := ⟨c / (13 / 10 - 6 * c), c, 2 * c, 2 * c⟩

theorem earlyStage_valid (pos : 0 < c) (small : c ≤ 1 / 20) : (earlyStage c).Valid (3 / 10) := by
  have one : 1 ≤ 13 / 10 - 6 * c := by linarith
  have hy := one_pos.trans_le one
  constructor <;> simp only [earlyStage, Stage.W] <;>
    linarith [div_pos pos hy, div_le_self pos.le one, div_mul_cancel₀ c hy.ne']

/-- In the early stages, `1 / c` falls by `1 / (5.2 μ)` with each query. -/
theorem early_stages (hμ : 0 < μ) (start : (earlyStage (1 / 20)).Begins μ (3 / 10) N) (n : ℕ) :
    (earlyStage (1 / (20 + n / (26 / 5 * μ)))).Begins μ (3 / 10) (N + n) := by
  let c (k : ℕ) : ℝ := 1 / (20 + k / (26 / 5 * μ))
  have pos k : 0 < c k := by positivity
  have anti : Antitone c := fun k l le => one_div_le_one_div_of_le (by positivity) (by gcongr)
  have zero : c 0 = 1 / 20 := by simp [c]
  refine Stage.begins_add (fun k => earlyStage (c k)) (by rwa [zero]) n fun k _ => ?_
  have small : c (k + 1) ≤ 1 / 20 := zero ▸ anti (Nat.zero_le _)
  have le := anti (k.le_add_right 1)
  refine ⟨earlyStage_valid (pos _) small, le, mul_le_mul_of_nonneg_left le zero_le_two, ?_⟩
  calc _ = 2 * c k * (c (k + 1) / (13 / 10)) / μ := by simp only [earlyStage, Stage.W, c]; push_cast; field_simp; ring
    _ ≤ 2 * c k * (c (k + 1) / (13 / 10 - 6 * c (k + 1))) / μ := by
      have := pos k
      have := pos (k + 1)
      gcongr <;> linarith

/-- **Lemma 9.2(iv).** For every loss `γ` there is a feasible sequence of length at most `42 μ / γ`. -/
theorem feasible_sequence (hμ : 1 ≤ μ) (pos : 0 < γ) (le_one : γ ≤ 1) :
    ∃ (s : Stage) (V : ℝ) (N : ℕ), s.Begins μ V N ∧ s.W ≤ γ ∧ N ≤ 42 * μ / γ ∧ V ≤ 6 * max (1 / 20) (γ / 8) := by
  have μpos := one_pos.trans_le hμ
  obtain large | small := le_total (2 / 5) γ
  · obtain ⟨N, begins, short⟩ := late_stages μpos pos le_one
    refine ⟨_, _, N, begins, by simp only [lateStage, Stage.W]; linarith, short.trans ?_,
      by linarith [le_max_right (1 / 20) (γ / 8)]⟩
    have le : γ⁻¹ ≤ (2 / 5)⁻¹ := inv_anti₀ (by norm_num) large
    simp only [div_eq_mul_inv _ (γ ^ 2), div_eq_mul_inv _ γ, ← inv_pow]
    linarith [mul_le_mul_of_nonneg_left le (mul_pos μpos (inv_pos.2 pos)).le,
      mul_le_mul_of_nonneg_right hμ (inv_pos.2 pos).le, (one_le_inv₀ pos).2 le_one]
  · obtain ⟨N, late, short⟩ := late_stages (γ := 2 / 5) μpos (by norm_num) (by norm_num)
    have start : (earlyStage (1 / 20)).Begins μ (3 / 10) N := by
      convert late using 1 <;> norm_num [earlyStage, lateStage]
    have far : 0 ≤ (8 / γ - 20) * (26 / 5 * μ) :=
      mul_nonneg (sub_nonneg.2 ((le_div_iff₀ pos).2 (by linarith))) (by positivity)
    obtain ⟨n, enough, few⟩ : ∃ n : ℕ, (8 / γ - 20) * (26 / 5 * μ) ≤ n ∧ n < (8 / γ - 20) * (26 / 5 * μ) + 1 :=
      ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one far⟩
    refine ⟨_, _, _, early_stages μpos start n, ?_, ?_, by linarith [le_max_left (1 / 20) (γ / 8)]⟩
    · have first : 1 / (20 + n / (26 / 5 * μ)) ≤ 1 / (8 / γ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [(le_div_iff₀ (by positivity)).2 enough])
      rw [one_div_div] at first
      simp only [earlyStage, Stage.W]
      linarith
    · norm_num at short
      simp only [div_eq_mul_inv _ γ, Nat.cast_add] at few ⊢
      linarith [mul_pos μpos (inv_pos.2 pos)]

end MerkleOptimal
