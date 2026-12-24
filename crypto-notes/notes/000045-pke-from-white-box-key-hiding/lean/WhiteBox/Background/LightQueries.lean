import Shared.Cryptography.Ideal.Simulation
import WhiteBox.Background.Product

/-!
# Heavy and light queries

A point of an oracle is heavy for a randomized algorithm if the algorithm often reads it. Sampling finds all the heavy
points. If no point is heavy, then the algorithm's mean result with the actual oracle is close to its mean over all oracles.
-/

noncomputable section
namespace WhiteBox
open Cryptography QueryAlg

variable {Q R Ω : Type} {n K : ℕ}

private theorem two_pow_le_one_add_pow (pos : 0 < K) (j : ℕ) : (2 : ℝ) ^ j ≤ (1 + 1 / K) ^ (K * j) := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 pos
  have bernoulli := one_add_mul_le_pow (a := (1 / K : ℝ)) (by linarith [one_div_pos.2 hK]) K
  rw [mul_one_div_cancel hK.ne'] at bernoulli
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) j

/-- **Sampling finds all the heavy points,** since there are at most `n K` of them. -/
theorem pr_heavy_missed_le (ν : Law Ω) {reads : Ω → List Q} (few : ∀ ω, (reads ω).length ≤ n) (pos : 0 < K) (j : ℕ) :
    ((ν.iid (Fin (K * j))).pr fun ω => ∃ q, 1 / K < ν.pr (q ∈ reads ·) ∧ ∀ i, q ∉ reads (ω i)) ≤ n * K / 2 ^ j := by
  classical
  have hK : (0 : ℝ) < K := Nat.cast_pos.2 pos
  have small := one_div_pos.2 hK
  let heavy := (ν.support.biUnion fun ω => (reads ω).toFinset).filter fun q => 1 / K < ν.pr (q ∈ reads ·)
  have count : heavy.card * (1 / K : ℝ) ≤ n := calc
    _ = ∑ _q ∈ heavy, (1 / K : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ heavy, ν.pr (q ∈ reads ·) := Finset.sum_le_sum fun q hq => (Finset.mem_filter.1 hq).2.le
    _ = ν.ex fun ω => ((heavy.filter (· ∈ reads ω)).card : ℝ) := (ν.ex_card_filter heavy fun q ω => q ∈ reads ω).symm
    _ ≤ n := ν.ex_le_const fun ω => Nat.cast_le.2 <|
      (Finset.card_le_card fun q hq => List.mem_toFinset.2 (Finset.mem_filter.1 hq).2).trans
        ((List.toFinset_card_le _).trans (few ω))
  have missed (q) (hq : q ∈ heavy) : ((ν.iid (Fin (K * j))).pr fun ω => ∀ i, q ∉ reads (ω i)) ≤ 1 / 2 ^ j := by
    have once : ν.pr (q ∉ reads ·) * (1 + 1 / K) ≤ 1 := by
      linarith [ν.pr_not (q ∈ reads ·), (Finset.mem_filter.1 hq).2,
        mul_le_mul_of_nonneg_right (ν.pr_le_one (q ∉ reads ·)) small.le]
    rw [ν.pr_iid_forall (q ∉ reads ·), Fintype.card_fin, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (two_pow_le_one_add_pow pos j) (pow_nonneg (ν.pr_nonneg _) _)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (ν.pr_nonneg _) (by positivity)) once
  refine le_trans (Law.pr_mono _ ?_) ((Law.pr_exists_mem_le_card_mul _ heavy missed).trans ?_)
  · rintro ω ⟨q, often, never⟩
    obtain ⟨ω', mem, read⟩ := Law.pr_pos_iff.1 (small.trans often)
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨ω', mem, List.mem_toFinset.2 read⟩, often⟩, never⟩
  · rw [mul_one_div] at count ⊢
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hK).1 count) (by positivity)

/-! ## Betting on independent tests

A gambler stakes everything on each of `m` runs of a test with results in `[-1, 1]`, and loses it all if a run reads a point
that was read before. The bets are unfavourable on average over the oracle. But they pay well for an oracle that has no
heavy point and makes the mean result positive. So such oracles are rare. -/

namespace Gambler
variable (ν : Law Ω) (T : Ω → QueryAlg Q R ℝ)

open Classical in
/-- The gambler's expected wealth after `m` more runs, if the points in `used` have been read. -/
def wealth (H : Q → R) : ℕ → List Q → ℝ
  | 0, _ => 1
  | m + 1, used => ν.ex fun ω =>
    if ∃ q ∈ (T ω).asked H, q ∈ used then 0 else (1 + (T ω).run H) * wealth H m ((T ω).asked H ++ used)

theorem wealth_congr {H H' : Q → R} (m : ℕ) {used : List Q} (same : ∀ q, q ∉ used → H' q = H q) :
    wealth ν T H' m used = wealth ν T H m used := by
  induction m generalizing used with
  | zero => rfl
  | succ m ih =>
    refine ν.ex_congr fun ω => ?_
    have repeats := exists_asked_congr (A := T ω) same
    by_cases again : ∃ q ∈ (T ω).asked H, q ∈ used
    · rw [ite_eq_left again, ite_eq_left (repeats.2 again)]
    · have agree (q) (hq : q ∈ (T ω).asked H) : H' q = H q := same q fun old => again ⟨q, hq, old⟩
      rw [ite_eq_right again, ite_eq_right (mt repeats.1 again), run_congr agree, asked_congr agree,
        ih fun q hq => same q fun old => hq (List.mem_append_right _ old)]

variable {ν T} {μ : Law (Q → R)} (bounded : ∀ ω H, |(T ω).run H| ≤ 1)
include bounded

theorem stake_nonneg (ω : Ω) (H : Q → R) : 0 ≤ 1 + (T ω).run H := by linarith [(abs_le.1 (bounded ω H)).1]

theorem wealth_nonneg (H : Q → R) (m : ℕ) (used : List Q) : 0 ≤ wealth ν T H m used := by
  induction m generalizing used with
  | zero => exact zero_le_one
  | succ m ih =>
    refine ν.ex_nonneg _ fun ω => ?_
    split_ifs
    exacts [le_rfl, mul_nonneg (stake_nonneg bounded ω H) (ih _)]

/-- Each run sees only fresh points, so the gambler does not gain on average. -/
theorem ex_wealth_le (product : IsProduct μ) (mean : (μ.ex fun H => ν.ex fun ω => (T ω).run H) ≤ 0) (m : ℕ) (used : List Q) :
    (μ.ex fun H => wealth ν T H m used) ≤ 1 := by
  classical
  induction m generalizing used with
  | zero => exact (μ.ex_const 1).le
  | succ m ih =>
    have oneRun (ω : Ω) :
        (μ.ex fun H => (1 + (T ω).run H) * wealth ν T H m ((T ω).asked H ++ used)) ≤ μ.ex fun H => 1 + (T ω).run H := by
      have fresh := product.ex_resample (T ω) fun r τ H => (1 + r) * wealth ν T H m (τ.map Prod.fst ++ used)
      simp only [map_fst_trace, Law.ex_const_mul] at fresh
      refine fresh.trans_le (μ.ex_mono fun H => mul_le_of_le_one_right (stake_nonneg bounded ω H) ?_)
      refine (μ.ex_congr fun H' => wealth_congr ν T m fun q hq => ?_).trans_le (ih _)
      rw [patch_trace, ite_eq_right fun h => hq (List.mem_append_left _ h)]
    have total := ν.ex_mono oneRun
    rw [← μ.ex_comm ν, ← μ.ex_comm ν] at total
    simp only [Law.ex_add, Law.ex_const] at total
    refine le_trans (μ.ex_mono fun H => ν.ex_mono fun ω => ?_) (total.trans (by linarith))
    split_ifs
    exacts [mul_nonneg (stake_nonneg bounded ω H) (wealth_nonneg bounded ..), le_rfl]

/-- Without heavy points, a run seldom reads a used point, so a positive mean makes the wealth grow exponentially. -/
theorem pow_le_wealth (few : ∀ ω, (T ω).AtMost n) {H : Q → R} {θ δ : ℝ} {B : ℕ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (light : ∀ q, (ν.pr fun ω => q ∈ (T ω).asked H) ≤ θ) (large : δ + 2 * (B * θ) ≤ ν.ex fun ω => (T ω).run H) (m : ℕ)
    (used : List Q) (room : used.length + m * n ≤ B) : (1 + δ) ^ m ≤ wealth ν T H m used := by
  classical
  induction m generalizing used with
  | zero => exact (pow_zero _).le
  | succ m ih =>
    rw [Nat.succ_mul] at room
    have growth : 0 ≤ (1 + δ) ^ m := by positivity
    have seldom : (ν.pr fun ω => ∃ q ∈ (T ω).asked H, q ∈ used) ≤ B * θ :=
      ((ν.pr_mono fun ω ⟨q, asked, old⟩ => ⟨q, List.mem_toFinset.2 old, asked⟩).trans
        (ν.pr_exists_mem_le_card_mul used.toFinset fun q _ => light q)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (used.toFinset_card_le.trans (by omega))) hθ)
    calc (1 + δ) ^ (m + 1)
        ≤ ν.ex fun ω => (1 + (T ω).run H - 2 * if ∃ q ∈ (T ω).asked H, q ∈ used then 1 else 0) * (1 + δ) ^ m := by
          rw [pow_succ', ν.ex_mul_const, ν.ex_sub, ν.ex_add, ν.ex_const, ν.ex_const_mul, ← ν.pr_eq]
          exact mul_le_mul_of_nonneg_right (by linarith) growth
      _ ≤ _ := ν.ex_mono fun ω => by
          have := (few ω).length_le H
          split_ifs
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.1 (bounded ω H)).2]) growth
          · rw [mul_zero, sub_zero]
            exact mul_le_mul_of_nonneg_left (ih _ (by rw [List.length_append]; omega)) (stake_nonneg bounded ω H)

end Gambler

open Gambler in
/-- **Concentration without heavy points.** The points of `Y` have fixed values, so they may be heavy. -/
theorem pr_light_and_large_le {ν : Law Ω} {T : Ω → QueryAlg Q R ℝ} {μ : Law (Q → R)} (bounded : ∀ ω H, |(T ω).run H| ≤ 1)
    (product : IsProduct μ) (few : ∀ ω, (T ω).AtMost n) (Y : List (Q × R))
    (mean : ((μ.map (patch Y)).ex fun H => ν.ex fun ω => (T ω).run H) ≤ 0) (pos : 0 < K) (j : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ((μ.map (patch Y)).pr fun H => (∀ q ∉ Y.map Prod.fst, (ν.pr fun ω => q ∈ (T ω).asked H) ≤ θ) ∧
      1 / K + 2 * ((K * j * n : ℕ) * θ) ≤ ν.ex fun ω => (T ω).run H) ≤ 1 / 2 ^ j := by
  classical
  obtain ⟨H₀⟩ := μ.nonempty
  -- The tests look the points of `Y` up, and do not ask for them.
  let C (q : Q) : QueryAlg Q R R := if q ∈ Y.map Prod.fst then ret (patch Y H₀ q) else query q
  have answers (H : Q → R) : (fun q => (C q).run H) = patch Y H := funext fun q => by
    simp only [C]
    split_ifs with known
    exacts [patch_of_mem known, (patch_of_notMem known).symm]
  have bounded' (ω H) : |((T ω).subst C).run H| ≤ 1 := by rw [run_subst]; exact bounded ..
  have few' (ω) : ((T ω).subst C).AtMost n :=
    ((few ω).subst (c := 1) fun q => by simp only [C]; split_ifs <;> simp).mono (mul_one n).le
  have fair := ex_wealth_le (ν := ν) bounded' product (by simp only [run_subst, answers]; exact mean) (K * j) []
  refine le_trans (μ.pr_mono ?_) ((μ.pr_ge_le (fun H => wealth_nonneg bounded' H _ _) (pow_pos two_pos j)).trans
    (div_le_div_of_nonneg_right fair (by positivity)))
  rintro H ⟨light, large⟩
  refine (two_pow_le_one_add_pow pos j).trans (pow_le_wealth bounded' few' hθ (by positivity) (fun q => ?_)
    (by simp only [run_subst, answers]; exact large) _ _ (by simp))
  have asks (ω) (h : q ∈ ((T ω).subst C).asked H) : q ∈ (T ω).asked (patch Y H) ∧ q ∉ Y.map Prod.fst := by
    rw [asked_subst, answers, List.mem_flatMap] at h
    obtain ⟨q', asked, h⟩ := h
    simp only [C] at h
    split_ifs at h with known
    · nomatch h
    · exact List.mem_singleton.1 h ▸ ⟨asked, known⟩
  by_cases known : q ∈ Y.map Prod.fst
  · exact (ν.pr_eq_zero fun ω h => (asks ω h).2 known).trans_le hθ
  · exact (ν.pr_mono fun ω h => (asks ω h).1).trans (light q known)

end WhiteBox
