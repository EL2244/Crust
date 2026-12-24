import AddingPhases.Reduction.Construction
import AddingPhases.Reduction.FirstDecoder
import AddingPhases.Reduction.SecondDecoder
import AddingPhases.Statements
import Shared.LinearAlgebra.Logb

/-!
# Theorem 3.1 and Example 3.2

The steps are in the folder `Reduction`.

* `Decoders` says what the two decoders do. Read it first.
* `Gap` (Lemma 4.1) and `Copies` show that the one instance at hand stands for all.
* `FirstDecoder` and `SecondDecoder`, with `ReadOut`, show that one of the two finds the error vector.
* `Vote` and `Phase` build the decoders from copies of the distinguisher, and `Construction` adds the coins and totals the gates and
  layers.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Real

variable {K : Set OracleKind} {n r t g d L G T h : ℕ} {ε : ℝ}

/-- The trees over the copies have height at most `2L`. -/
theorem Scale.copies_le (scale : Scale ε L) : ⌈2 * L / ε⌉₊ ≤ 2 ^ (2 * L) := by
  have few := scale.total_noise_le.trans (by norm_num : _ ≤ (1 : ℝ))
  rw [mul_one_div, div_le_one (by positivity)] at few
  exact_mod_cast few

/-- **One of the two decoders works.** If the advantage varies little from copy to copy, add phases. Otherwise repeat single
passes. Either way size times depth is below `150 L / ε` times ĝ d̂, and the depth is at most `7L` times d̂. -/
theorem exists_decoder [NeZero r] (scale : Scale ε L) (hats : Hats n r L g d G T h) (ht : 1 ≤ t) (htn : t ≤ n)
    (D : Circuit K (Instance n r) F2) (within : D.Within g d) (adv : ε ≤ advantage t (D.prob · 1)) :
    ∃ (R : Circuit K (Instance n (r + 2 * L)) (Str n)) (wider deeper : ℕ), R.Within (wider * G) (deeper * T) ∧
      1 / 2 < success t R.prob ∧ wider * deeper * ε < 150 * L ∧ deeper ≤ 7 * L := by
  have nineteen := scale.nineteen_le
  have large : (19 : ℝ) ≤ L := by exact_mod_cast nineteen
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * L) := ⟨by omega⟩
  simp only [← D.ex_accepts] at adv
  rcases le_or_gt (spread t D.tests) (ε / (2 * L)) with narrow | wide
  · obtain ⟨m, pos, few, finds⟩ := first_decoder scale ht htn D.tests adv narrow
    have : NeZero m := ⟨pos.ne'⟩
    have height : m ≤ 2 ^ (2 * L) := scale.copies_le.trans' <| Nat.cast_le.1 <|
      few.trans ((div_le_div_of_nonneg_right (by linarith) scale.pos.le).trans (Nat.le_ceil _))
    obtain ⟨R, bounds, outputs⟩ := realizable_addPhases within hats height
    exact ⟨R, _, _, bounds, outputs ▸ finds, by push_cast; linarith [(le_div_iff₀ scale.pos).1 few], by omega⟩
  · have finds := second_decoder scale ht htn D.tests wide
    have pos : 0 < 2 * L / ε := div_pos (by linarith) scale.pos
    have : NeZero ⌈2 * L / ε⌉₊ := ⟨(Nat.ceil_pos.2 pos).ne'⟩
    have few := (lt_div_iff₀ scale.pos).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one pos.le))
    obtain ⟨R, bounds, outputs⟩ := realizable_singlePasses within hats scale.copies_le
    exact ⟨R, _, _, bounds, outputs ▸ finds, by push_cast; linarith [scale.small], by omega⟩

/-! ## The paper's parameters -/

theorem scale_of_small (pos : 0 < ε) (small : ε ≤ 1 / 2 ^ 10) : Scale ε (⌈logb 2 (1 / ε)⌉₊ + 9) := by
  have inverse : 1 ≤ 2 ^ ⌈logb 2 (1 / ε)⌉₊ * ε :=
    (div_le_iff₀ pos).1 ((logb_le_iff_le_pow one_lt_two (by positivity)).1 (Nat.le_ceil _))
  generalize ⌈logb 2 (1 / ε)⌉₊ = l at inverse ⊢
  have ten : (2 : ℝ) ^ 10 ≤ 2 ^ l := by linarith [mul_le_mul_of_nonneg_left small (pow_nonneg zero_le_two l)]
  refine ⟨pos, small, Nat.add_le_add_right ((pow_le_pow_iff_right₀ one_lt_two).1 ten) 9, ?_⟩
  rw [div_le_iff₀ (by positivity), pow_add]
  linarith

theorem exists_hats (large : 19 ≤ L) (size : g + 13 * (L * (r * (n + 1))) ≤ G) (pos : 0 < G) :
    ∃ T h, Hats n r L g d G T h ∧ T ≤ d + 3 * L + 2 * logb 2 G := by
  have rounded := Nat.ceil_lt_add_one (logb_nonneg one_lt_two (Nat.one_le_cast.2 pos))
  have height := (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 pos)).1 (Nat.le_ceil (logb 2 G))
  generalize ⌈logb 2 G⌉₊ = h at rounded height
  refine ⟨d + 3 * L + 2 * h - 2, h, ⟨large, size, by exact_mod_cast height, by omega⟩, ?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast; linarith

/-- Without checks there is nothing to distinguish. -/
theorem advantage_without_checks (accepts : Instance n 0 → ℝ) : advantage t accepts = 0 := by
  rw [show accepts = fun _ => accepts 0 from funext fun I => congrArg _ (Subsingleton.elim I 0)]
  simp [advantage]

/-- **Theorem 3.1.** -/
theorem search_to_decision : SearchToDecision := by
  intro K n r t g d ε ht htn pos small D within adv L g' d'
  have scale : Scale ε L := scale_of_small pos small
  have large : (19 : ℝ) ≤ L := by exact_mod_cast scale.nineteen_le
  have : NeZero r := ⟨by rintro rfl; linarith [adv.trans_eq (advantage_without_checks _)]⟩
  let G := g + 13 * (L * (r * (n + 1)))
  have G_pos : 0 < G := by have := NeZero.pos r; have : 0 < L := Nat.succ_pos _; positivity
  have G_eq : (G : ℝ) = g' := by simp only [G, g']; push_cast; ring
  obtain ⟨T, h, hats, T_le⟩ := exists_hats (d := d) scale.nineteen_le le_rfl G_pos
  replace T_le : T ≤ d' := T_le.trans_eq (by rw [G_eq])
  have g'_pos : 0 < g' := G_eq ▸ Nat.cast_pos.2 G_pos
  have d'_pos : 0 < d' := T_le.trans_lt' (Nat.cast_pos.2 (by have := hats.depth; have := hats.nineteen_le; omega))
  obtain ⟨R, wider, deeper, bounds, finds, factor, shallow⟩ := exists_decoder scale hats ht htn D within adv
  refine ⟨R, _, _, bounds, finds, ?_, ?_⟩ <;> simp only [Nat.cast_mul]
  · calc (wider * G * (deeper * T) : ℝ) = wider * deeper * (g' * T) := by rw [G_eq]; ring
      _ ≤ wider * deeper * (g' * d') := by gcongr
      _ < 150 * L / ε * (g' * d') := mul_lt_mul_of_pos_right ((lt_div_iff₀ pos).2 factor) (mul_pos g'_pos d'_pos)
  · exact mul_le_mul (by exact_mod_cast shallow) T_le T.cast_nonneg (by linarith)

/-- **Example 3.2.** -/
theorem worked_example : WorkedExample := by
  intro K hard D within
  by_contra! adv
  obtain ⟨R, size, depth, bounds, finds, cost, -⟩ :=
    search_to_decision K _ _ 250 _ _ (1 / 2 ^ 145) (by norm_num) (by norm_num) (by positivity) (by norm_num) D within adv
  have L : ⌈logb 2 (1 / (1 / 2 ^ 145))⌉₊ + 9 = 154 := by rw [one_div_one_div, logb_two_two_pow, Nat.ceil_natCast]
  have cheap : (size * depth : ℝ) ≤ 2 ^ 240 := cost.le.trans (by rw [L]; push_cast; numerical)
  have fails {c : ℕ} (spare : c = 308) (R : Circuit K (Instance 128000 (64000 + c)) (Str 128000)) (bounds : R.Within size depth) :
      success 250 R.prob < 1 / 2 := by
    subst spare
    exact hard R size depth bounds (by exact_mod_cast cheap)
  exact (fails (congrArg (2 * ·) L) R bounds).not_gt finds

end AddingPhases
