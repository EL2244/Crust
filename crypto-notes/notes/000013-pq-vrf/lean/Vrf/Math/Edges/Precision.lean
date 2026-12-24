import Vrf.Math.Edges.Statement
import Common.Tools.StatDist
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # Precision of a step

The cut sums, and rules that decide by rounded numbers. -/
noncomputable section
namespace Vrf.Math.Edges
open Classical Finset Common

theorem cut_tail {S N J : ℝ} (hS : 0 < S) (hN : 0 < N) (hJ : -N ≤ J) :
    |∑' k : ℕ, (-1) ^ k * wt S N J (k + 1) - ∑ k ∈ range 24, (-1) ^ k * wt S N J (k + 1)|
      ≤ Real.exp (-(575 * N) / (2 * S)) := by
  have anti : Antitone fun k : ℕ => wt S N J (k + 1) := by
    refine antitone_nat_of_succ_le fun k => ?_
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    push_cast
    have : (0 : ℝ) ≤ k * N := by positivity
    nlinarith
  have summ : Summable fun k : ℕ => wt S N J (k + 1) := by
    have r : Real.exp (-N / (2 * S)) < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) (by positivity))
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le r).mul_left (Real.exp (N / (2 * S)))).of_nonneg_of_le
      (fun k => (Real.exp_pos _).le) fun k => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← mul_div_assoc, ← add_div]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
    push_cast
    have k2 : (k : ℝ) ≤ k ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have : (0 : ℝ) ≤ (k + 1) * (J + N) := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right k2 hN.le]
  refine (alternating_series_error_bound _ anti summ 24).trans ?_
  refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
  push_cast
  nlinarith

theorem exp_le_inv_pow {x : ℝ} (n : ℕ) (h : n * 0.6931471808 ≤ x) : Real.exp (-x) ≤ 1 / 2 ^ n := by
  have : (1 : ℝ) / 2 ^ n = Real.exp (-(n * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
  rw [this]
  refine Real.exp_le_exp.2 (neg_le_neg (le_trans ?_ h))
  exact mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg _)

theorem cut : Cut := by
  intro S N I hS hN
  have a : |away S N I - awayCut S N I| ≤ Real.exp (-(575 * N) / (2 * S)) :=
    cut_tail hS hN (by linarith [abs_nonneg I])
  refine ⟨a, ?_, fun h => ?_, fun h => ?_⟩
  · unfold back backCut
    split_ifs with c
    · have e (k : ℕ) : g S N I (-(k + 1)) = wt S N (-|I|) (k + 1) := by
        unfold g wt; congr 1; push_cast; ring
      simp only [e]
      exact cut_tail hS hN (neg_le_neg (abs_le.2 ⟨c.1, c.2.le⟩))
    · rw [abs_sub_comm] at a
      convert a using 2
      ring
  · rw [neg_div]
    exact exp_le_inv_pow _ (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
  · rw [neg_div]
    exact exp_le_inv_pow _ (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)

theorem card_lt_le {M : ℕ} {y : ℝ} (hy : 0 ≤ y) : (#{k : Fin M | (k : ℝ) < y} : ℝ) ≤ y + 1 := by
  have : #{k : Fin M | (k : ℝ) < y} ≤ #(range ⌈y⌉₊) :=
    card_le_card_of_injOn (fun k => k.val) (fun k hk => by simpa [Nat.lt_ceil] using hk) Fin.val_injective.injOn
  rw [card_range] at this
  exact (Nat.cast_le.2 this).trans (Nat.ceil_lt_add_one hy).le

theorem le_card_lt {M : ℕ} {y : ℝ} (hy : y ≤ M) : y ≤ (#{k : Fin M | (k : ℝ) < y} : ℝ) := by
  have : #(range ⌈y⌉₊) ≤ #{k : Fin M | (k : ℝ) < y} := by
    refine card_le_card_of_surjOn (fun k => k.val) fun n hn => ?_
    have hn : n < ⌈y⌉₊ := by simpa using hn
    exact ⟨⟨n, hn.trans_le (Nat.ceil_le.2 hy)⟩, by simpa [Nat.lt_ceil] using hn, rfl⟩
  rw [card_range] at this
  exact (Nat.le_ceil y).trans (Nat.cast_le.2 this)

/-- A set of grid points that holds those below `x - t` and none from `x + t` on has about the share `x/μ`. -/
theorem share {M : ℕ} [NeZero M] {μ x t : ℝ} (hμ : 1 ≤ μ) (h0 : 0 ≤ x) (h1 : x ≤ μ) (ht : 0 ≤ t) (P : Fin M → Prop)
    [DecidablePred P]
    (lo : ∀ k : Fin M, k * μ / M < x - t → P k) (hi : ∀ k, P k → k * μ / M < x + t) :
    |(#{k | P k} : ℝ) / M - x / μ| ≤ t + 1 / M := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have m0 : 0 < μ := by linarith
  have conv (k : Fin M) (z : ℝ) : k * μ / M < z ↔ (k : ℝ) < z / μ * M := by
    rw [div_lt_iff₀ hM, div_mul_eq_mul_div, lt_div_iff₀ m0]
  have tt : t / μ ≤ t := div_le_self ht hμ
  have up : (#{k | P k} : ℝ) ≤ (x + t) / μ * M + 1 :=
    (Nat.cast_le.2 (card_le_card fun k hk => by simpa [← conv] using hi k (by simpa using hk))).trans
      (card_lt_le (M := M) (by positivity))
  have dn : (x - t) / μ * M ≤ (#{k | P k} : ℝ) :=
    (le_card_lt (M := M) (mul_le_of_le_one_left hM.le ((div_le_one m0).2 (by linarith)))).trans
      (Nat.cast_le.2 (card_le_card fun k hk => by simpa using lo k (by simpa [conv] using hk)))
  rw [← le_div_iff₀ hM, sub_div] at dn
  have up := div_le_div_of_nonneg_right up hM.le
  rw [add_div, mul_div_cancel_right₀ _ hM.ne', add_div] at up
  have : (0 : ℝ) < 1 / M := by positivity
  rw [abs_le]; constructor <;> linarith

theorem unif_map_toReal {M : ℕ} [NeZero M] (r : Fin M → SignType) (γ : SignType) :
    (((unif (Fin M)).map r) γ).toReal = #{k | r k = γ} / M := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, @eq_comm _ γ]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp [div_eq_mul_inv]

theorem statDist_three (p q : PMF SignType) {e e' : ℝ} (γ : SignType) (hγ : γ = 1 ∨ γ = -1)
    (h : |(p γ).toReal - (q γ).toReal| ≤ e)
    (h' : |(p 1).toReal + (p (-1)).toReal - ((q 1).toReal + (q (-1)).toReal)| ≤ e') : statDist p q ≤ e + e' := by
  have u : (univ : Finset SignType) = {1, -1, 0} := by decide
  have one (p : PMF SignType) : (p 1).toReal + ((p (-1)).toReal + (p 0).toReal) = 1 := by
    have := congrArg ENNReal.toReal p.tsum_coe
    rw [tsum_fintype, ENNReal.toReal_sum fun _ _ => p.apply_ne_top _, u] at this
    simpa using this
  rw [statDist_eq_half_sum, u, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have := one p; have := one q
  rw [abs_le] at h h'
  rcases hγ with rfl | rfl <;>
    rcases abs_cases ((p 1).toReal - (q 1).toReal) with a | a <;>
    rcases abs_cases ((p (-1)).toReal - (q (-1)).toReal) with b | b <;>
    rcases abs_cases ((p 0).toReal - (q 0).toReal) with c | c <;> linarith [a.1, b.1, c.1, a.2, b.2, c.2]

theorem three_toReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ 1) :
    (three a b 1).toReal = a ∧ (three a b (-1)).toReal = b := by
  rw [three, dif_pos ⟨ha, hb, h⟩]
  exact ⟨ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb⟩

theorem precision_of (hL : Line) : Precision := by
  intro S N μ I η M _ r hS hN hμ room pre
  obtain ⟨a0, b0, -⟩ := hL S N I hS hN
  obtain ⟨ca, cb, -⟩ := cut S N I hS hN
  set δ := Real.exp (-(575 * N) / (2 * S))
  have d0 : 0 ≤ δ := (Real.exp_pos _).le
  have e0 : 0 ≤ η := by obtain ⟨_, _, _, h, -⟩ := pre 0; exact (abs_nonneg _).trans h
  have m0 : 0 < μ := by linarith
  rw [abs_le] at ca cb
  have first := share hμ a0 (by linarith) (t := 2 * η + δ) (by linarith) (fun k => r k = if 0 ≤ I then 1 else -1)
    (fun k hk => by
      obtain ⟨u, a, b, hu, ha, hb, e⟩ := pre k
      rw [abs_le] at hu ha hb
      rw [e, decision, if_pos (by linarith)])
    (fun k hk => by
      obtain ⟨u, a, b, hu, ha, hb, e⟩ := pre k
      rw [abs_le] at hu ha hb
      have : u < a := by
        by_contra c
        rw [e, decision, if_neg c] at hk
        split_ifs at hk <;> exact absurd hk (by decide)
      linarith)
  have both := share hμ (add_nonneg a0 b0) room (t := 3 * η + 2 * δ) (by linarith) (fun k => r k = 1 ∨ r k = -1)
    (fun k hk => by
      obtain ⟨u, a, b, hu, ha, hb, e⟩ := pre k
      rw [abs_le] at hu ha hb
      have : u < a + b := by linarith
      rw [e, decision, if_pos this]
      split_ifs <;> simp)
    (fun k hk => by
      obtain ⟨u, a, b, hu, ha, hb, e⟩ := pre k
      rw [abs_le] at hu ha hb
      by_cases c : u < a
      · linarith
      by_cases c' : u < a + b
      · linarith
      rw [e, decision, if_neg c, if_neg c'] at hk
      exact absurd hk (by decide))
  rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun k _ h h' => absurd (h.symm.trans h') (by decide)),
    Nat.cast_add, add_div, add_div] at both
  have sum : up S N I / μ + down S N I / μ = away S N I / μ + back S N I / μ := by
    unfold up down; split_ifs <;> ring
  have u0 : 0 ≤ up S N I / μ := div_nonneg (by unfold up; split_ifs <;> assumption) m0.le
  have v0 : 0 ≤ down S N I / μ := div_nonneg (by unfold down; split_ifs <;> assumption) m0.le
  obtain ⟨tu, td⟩ := three_toReal u0 v0 (by rw [sum, ← add_div]; exact (div_le_one m0).2 room)
  refine (statDist_three _ _ (if 0 ≤ I then 1 else -1) (by split_ifs <;> simp) (e := 2 * η + δ + 1 / M)
    (e' := 3 * η + 2 * δ + 1 / M) ?_ ?_).trans_eq (by ring)
  · rw [unif_map_toReal]
    convert first using 3
    unfold exact
    split_ifs with c
    · rw [tu, up, if_pos c]
    · rw [td, down, if_neg c]
  · rw [unif_map_toReal, unif_map_toReal, exact, tu, td, sum]
    convert both

/-- The rule of SPEC.md on exact numbers is precise for every bound. -/
theorem precise_exact (S N μ I : ℝ) {η : ℝ} (h : 0 ≤ η) (M : ℕ) :
    Precise S N μ I η M fun k => decision I (k * μ / M) (awayCut S N I) (backCut S N I) :=
  fun _ => ⟨_, _, _, by simpa using h, by simpa using h, by simpa using h, rfl⟩

/-- Coins of 16 bytes and numbers right to 2^-114 (categories 1, 3 and 5): a step errs by at most 5.001·2^-114. -/
theorem precision_16 (hL : Line) {S N μ I : ℝ} {r : Fin (2 ^ 128) → SignType} (hS : 0 < S) (hN : S ≤ 5 / 2 * N) (hμ : 1 ≤ μ)
    (room : away S N I + back S N I ≤ μ) (pre : Precise S N μ I (1 / 2 ^ 114) _ r) :
    statDist ((unif _).map r) (exact S N μ I) ≤ 5.001 / 2 ^ 114 := by
  have n : 0 < N := by linarith
  have := (cut S N I hS n).2.2.2 hN
  refine (precision_of hL S N μ I _ _ r hS n hμ room pre).trans ?_
  push_cast
  linarith

/-- Coins of 20 bytes and numbers right to 2^-146 (the set of section 9): a step errs by at most 5.001·2^-146. -/
theorem precision_20 (hL : Line) {S N μ I : ℝ} {r : Fin (2 ^ 160) → SignType} (hS : 0 < S) (hN : S ≤ 5 / 2 * N) (hμ : 1 ≤ μ)
    (room : away S N I + back S N I ≤ μ) (pre : Precise S N μ I (1 / 2 ^ 146) _ r) :
    statDist ((unif _).map r) (exact S N μ I) ≤ 5.001 / 2 ^ 146 := by
  have n : 0 < N := by linarith
  have := (cut S N I hS n).2.2.2 hN
  refine (precision_of hL S N μ I _ _ r hS n hμ room pre).trans ?_
  push_cast
  linarith
end Vrf.Math.Edges
