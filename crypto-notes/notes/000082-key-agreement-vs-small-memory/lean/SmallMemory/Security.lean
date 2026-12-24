import SmallMemory.Seed.Removal
import SmallMemory.Ideal.Root
import SmallMemory.Climbing.Tree
import Shared.LinearAlgebra.GrowthTactic

/-!
# The costs multiply (Theorem 4.3 and Corollary 4.4)

The proof has three parts. Eve cannot find Bob's seed, so his secrets may be taken to be truly random (`Seed/`). Her advantage is
then bounded by the amplitude with which she touches the row of the key (`Ideal/`). And that amplitude is tiny, by induction up the tree
(`Climbing/`).
-/

noncomputable section
namespace SmallMemory
open Filter

theorem Secure.mono {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {P : KeyAgreement X Y T} {q q' S S' δ : ℝ} (h : Secure P q S δ) (hq : q' ≤ q) (hS : S' ≤ S) : Secure P q' S' δ :=
  fun E queries memory => h E (queries.trans hq) (memory.trans hS)

theorem N_rpow_le (n : ℕ) {x y : ℝ} (h : x ≤ y) : N n ^ x ≤ N n ^ y :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) h

/-- Theorem 4.3 in terms of `g = ε n`. The first `h₁` levels lengthen the intervals, and the last `h₀` reduce the number of rows. -/
theorem secure_of_regime {n h h₀ h₁ : ℕ} {g : ℝ} (regime : Regime n h g) (split : h₁ + h₀ = h) (enough : 0.7 * n ≤ 1.2 ^ h₀ * g)
    (least : ∀ i < h₀, 1.2 ^ i * g ≤ 0.7 * n) :
    Secure (construction n h) (2 ^ (g / 16 * h₁)) (2 ^ (n - g)) (2 ^ (-n ^ 2 / 6 : ℝ)) := fun E queries memory => by
  have hn : (689 : ℝ) ≤ n := by exact_mod_cast regime.le_n
  have square := mul_le_mul_of_nonneg_left hn n.cast_nonneg
  have hh : 20 * h ≤ n := by exact_mod_cast (by linarith [regime.height, regime.le] : (20 * h : ℝ) ≤ n)
  have short : LogLE E.queries (n ^ 2 / 650) := (LogLE.nat queries).mono <| by
    have : (h₁ : ℝ) ≤ h := by exact_mod_cast (by omega)
    linarith [mul_le_mul regime.le (show (h₁ : ℝ) ≤ 0.035 * n by linarith [regime.height, regime.le]) h₁.cast_nonneg (by linarith)]
  have states := (Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast Fintype.card_pos_iff.2 ⟨E.start⟩)).1 memory
  -- Lemma 6.1 removes the seed.
  have seed := le_of_abs_le (abs_advantage_sub_ideal_le regime.le_n hh E)
  -- Lemma 6.4 and the climb bound the advantage against the ideal protocol.
  have root := advantage_ideal_le (by have := regime.le_n; omega) hh E (two_rpow_pos (-0.2 * n ^ 2)).le fun P tower J f =>
    (ex_weight_root_le regime short split enough least (P.remembers_memory · states) queries J f P.start).trans_eq
      (by rw [sq (_ ^ _), ← Real.rpow_add two_pos]; congr 1; ring)
  -- The three errors are small.
  have e₁ := ((LogLE.two_pow 4).mul (.rpow (-0.2 * n ^ 2))).mono (y := -n ^ 2 / 6 - 2 + 1) (by push_cast; linarith)
  have e₂ := ((LogLE.four.mul short).mul (.rpow (-n ^ 2 / 2))).mono (y := -n ^ 2 / 6 - 2) (by linarith)
  have e₃ := ((LogLE.two_pow n).div (Real.rpow_natCast 2 (n ^ 2)).le).mono (y := -n ^ 2 / 6 - 2) (by push_cast; linarith)
  rw [N] at seed
  linarith [((e₁.add (e₂.add e₃)).mono (y := -n ^ 2 / 6) (by linarith)).le, e₁.nonneg]

theorem costsMultiply : CostsMultiply := by
  intro ε n h h₀ _ ε1 enough large le_h height
  -- The least `h₀` gives the strongest claim.
  have ex : ∃ i : ℕ, 0.7 ≤ 1.2 ^ i * ε := ⟨h₀, enough⟩
  have first : Nat.find ex ≤ h₀ := Nat.find_min' ex enough
  have scale {x y : ℝ} (h : x ≤ y) := mul_le_mul_of_nonneg_right h n.cast_nonneg
  have main := secure_of_regime (g := ε * n) (h := h) (h₀ := Nat.find ex) (h₁ := h - Nat.find ex) ⟨large, scale ε1, by linarith⟩
    (by omega) (by linarith [scale (Nat.find_spec ex)]) fun i hi => by linarith [scale (not_le.1 (Nat.find_min ex hi)).le]
  simp only [N_rpow, show (n * (-n / 6) : ℝ) = -n ^ 2 / 6 by ring]
  refine main.mono (two_rpow_le ?_) (two_rpow_le (by linarith))
  rw [Nat.cast_sub (by omega)]
  linarith [mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 first) (show 0 ≤ ε * n by positivity)]

/-- At height `⌈log log N⌉`, the construction withstands every polynomial number of queries. -/
theorem secure_logLog {c ε : ℝ} {n h₀ : ℕ} (c1 : 1 ≤ c) (ε0 : 0 < ε) (ε1 : ε ≤ 0.7) (enough : 0.7 ≤ 1.2 ^ h₀ * ε)
    (large : 16 * c / ε + h₀ ≤ Real.logb 2 n) :
    Secure (construction n (Nat.clog 2 n)) (N n ^ c) (N n ^ (1 - ε)) (N n ^ (-n / 6 : ℝ)) := by
  have log_le := Real.logb_le_clog_two n
  have below (m : ℕ) (h : m < Nat.clog 2 n) : 2 ^ m < n := (Nat.lt_clog_iff_pow_lt one_lt_two).1 h
  generalize Nat.clog 2 n = h at log_le below
  have levels : 16 * c ≤ (h - h₀) * ε := (div_le_iff₀ ε0).1 (by linarith)
  have εh : 16 ≤ ε * h := by linarith [mul_nonneg h₀.cast_nonneg ε0.le]
  have tall : (22 : ℝ) ≤ h := by linarith [mul_le_mul_of_nonneg_right ε1 h.cast_nonneg]
  have grows (m : ℕ) (hm : 21 ≤ m) : 2 * (m + 1) ^ 2 ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ 2 m]; linarith [Nat.mul_le_mul_left m hm]
  have square : (2 * h ^ 2 : ℝ) ≤ n := by
    have : 22 ≤ h := by exact_mod_cast tall
    have := (grows (h - 1) (by omega)).trans (below _ (by omega)).le
    rw [Nat.sub_add_cancel (by omega)] at this
    exact_mod_cast this
  have wide : 32 * h ≤ ε * n := by
    linarith [mul_le_mul_of_nonneg_left square ε0.le, mul_le_mul_of_nonneg_right εh h.cast_nonneg]
  have le_h : h₀ ≤ h := Nat.cast_le (α := ℝ).1 (by linarith [show 0 ≤ 16 * c / ε by positivity])
  exact (costsMultiply ε n h h₀ ε0 ε1 enough (by linarith) le_h (by linarith)).mono (N_rpow_le n (by linarith)) le_rfl

theorem threeHeights : ThreeHeights := by
  intro c ε h₀ c1 ε0 ε1 enough
  refine ⟨fun n h hh large => ?_, fun n => secure_logLog c1 ε0 ε1 enough, ?_⟩
  · rw [max_le_iff] at large
    refine (costsMultiply ε n h h₀ ε0 ε1 enough large.2 (by omega) (by linarith [large.1])).mono (N_rpow_le n ?_) le_rfl
    rw [hh, Nat.cast_add]
    linarith [(div_le_iff₀ ε0).1 (Nat.le_ceil (16 * c / ε))]
  · have eventually : ∀ᶠ n : ℕ in atTop, 350 + 14 * Real.logb 2 n ≤ ε * n ∧ h₀ ≤ ε * n / 20 := by growth
    filter_upwards [eventually] with n large
    refine (costsMultiply ε n _ h₀ ε0 ε1 enough large.1 (Nat.le_floor large.2) (Nat.floor_le (by positivity))).mono
      (N_rpow_le n ?_) le_rfl
    linarith [mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (ε * n / 20)).le ε0.le]

theorem sizes : Sizes := by
  have passes (n h : ℕ) (x : ℝ) : (4 ^ h * N n) ^ 2 < N n ^ x ↔ 4 * h + 2 * n < n * x := by
    rw [N_rpow, show (4 ^ h * N n) ^ 2 = (2 : ℝ) ^ (4 * h + 2 * n) by
      rw [N, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring, ← Real.rpow_natCast, Real.rpow_lt_rpow_left_iff one_lt_two]
    norm_num
  refine ⟨⟨0.7, 49, 0, by norm_num, le_rfl, by norm_num, by numerical, by norm_num, by norm_num, (passes ..).2 (by norm_num)⟩, ?_⟩
  rintro n ⟨ε, h, h₀, ε0, ε1, -, -, -, height, beyond⟩
  by_contra! small
  have hn : (n : ℝ) < 1400 := by exact_mod_cast small
  have g_le := mul_le_mul_of_nonneg_right ε1 n.cast_nonneg
  have h48 : (h : ℝ) ≤ 48 := by exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (h : ℝ) < 49))
  linarith [(passes ..).1 beyond, mul_le_mul_of_nonneg_right g_le h.cast_nonneg, mul_le_mul_of_nonneg_right h48 n.cast_nonneg,
    mul_le_mul_of_nonneg_right hn.le h.cast_nonneg, show 0 ≤ ε * n * h₀ by positivity, h.cast_nonneg (α := ℝ)]

end SmallMemory
