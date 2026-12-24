import SixRounds.Birthday.Comparison
import SixRounds.Birthday.Instances
import SixRounds.Statements
import Shared.LinearAlgebra.Binomial

/-!
# The constants

By `Setting.convinces`, the advantage is at most the risk of the game's first state plus the loss at its end. Both are explicit
expressions in `q` and `t`. Here they are evaluated for the two constructions, and found to be within the paper's bounds.
-/

noncomputable section
namespace SixRounds.Birthday
open Cryptography Network

/-- Weakening the bounds. There is nothing to prove unless the advantage is below 1. -/
theorem convinces_of_lt_one {Q R X Y : Type} {S : Simulator Q R X Y} {C primitive ideal} {q qS qS' : ℕ} {ε ε' : ℝ} (le : qS ≤ qS')
    (h : ε' < 1 → Convinces S C primitive ideal q qS ε ∧ ε ≤ ε') : Convinces S C primitive ideal q qS' ε' := fun D hD b => by
  rcases lt_or_ge ε' 1 with small | large
  · exact ((sub_le_sub_left (h small).2 _).trans ((h small).1 D hD b)).trans
      (Law.ex_mono _ fun _ => Law.pr_mono _ fun _ k => ⟨k.1, k.2.trans le⟩)
  · exact (sub_nonpos.2 ((Law.pr_le_one ..).trans large)).trans (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)

/-- The bound for any network, given a constant `c` that absorbs the terms of order `t² q² / |W|`. -/
theorem Network.Describes.convinces {r : ℕ} {K Tag W X : Type} [Finite K] [Finite Tag] [Finite W] [Finite X] [Nonempty W]
    [Nonempty X] {net : Network r K Tag W X} {C primitive} (h : net.Describes C primitive) (c q t : ℕ)
    (absorbs : net.budget q t + 2 * (8 * r * (4 - net.w) * net.size q ^ 2 + net.loss q t) ≤ 2 * (c * t ^ 2 * q ^ 2) ∧
      1000 * net.size q ^ 2 ≤ c * t ^ 2 * q ^ 2) :
    Convinces (net.simulator (net.size q)) C primitive (idealCipher K X) q (6 * t * net.size q)
      (c * t ^ 2 * q ^ 2 / Nat.card W +
        (innerSlots r).card * Nat.card W / (t + 1).factorial * ((net.size q ^ 2 : ℕ) / Nat.card W) ^ (t + 1)) := by
  have := Fintype.ofFinite K
  have := Fintype.ofFinite W
  have := Fintype.ofFinite X
  have pos : (0 : ℝ) < Nat.card W := Nat.cast_pos.2 Nat.card_pos
  refine convinces_of_lt_one (ε := ({} : State net).risk q t + net.loss q t / Nat.card W) le_rfl fun small => ⟨?_, ?_⟩
  · -- A bound below 1 leaves many more words than pairs of entries.
    generalize (innerSlots r).card = slots at small
    have : (c * t ^ 2 * q ^ 2 : ℝ) ≤ Nat.card W := (div_le_one pos).1 ((le_add_of_nonneg_right (by positivity)).trans small.le)
    exact Setting.convinces ⟨C, primitive, h, q, t, absorbs.2.trans (by exact_mod_cast this)⟩
  · have initial := State.risk_initial (net := net) (q := q) (t := t)
    generalize 8 * r * (4 - net.w) * net.size q ^ 2 = accidents at absorbs initial
    have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 absorbs.1) (chance_nonneg (W := W))
    push_cast at this
    rw [div_eq_mul_one_div (net.loss q t : ℝ), div_eq_mul_one_div (c * t ^ 2 * q ^ 2 : ℝ), ← chance]
    linarith

variable {K W : Type} [Finite K] [Finite W] {t : ℕ}

/-- For ten rounds on blocks of two words the constant 750 will do. -/
theorem Network.Describes.convinces_ten {Tag X : Type} [Finite Tag] [Finite X] [Nonempty W] [Nonempty X]
    {net : Network 10 K Tag W X} {C primitive} (h : net.Describes C primitive) (w : net.w = 2) (three : 3 ≤ t) (q : ℕ) :
    Convinces (net.simulator (2 * q)) C primitive (idealCipher K X) q ((12 * t + 1) * q) (tenRoundBound (Nat.card W) q t) := by
  rw [show 2 * q = net.size q by rw [size, w]]
  refine convinces_of_lt_one (qS := 6 * t * net.size q) (by rw [size, w]; ring_nf; omega) fun _ =>
    ⟨h.convinces 750 q t ?_, le_of_eq ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le three
    simp [budget, loss, tally, randomBound, missBound, occupiedBound, longBound, size, w, Fin.sum_univ_succ, before, clashes]
    ring_nf
    omega
  · rw [show (innerSlots 10).card = 16 by decide, tenRoundBound, size, w]
    norm_num [mul_pow]

variable [AddGroup W]

theorem feistel_convinces (three : 3 ≤ t) (q : ℕ) :
    Convinces ((feistelNetwork K W).simulator (2 * q)) feistel (randomOracle _ _) (idealCipher K (W × W))
      q ((12 * t + 1) * q) (tenRoundBound (Nat.card W) q t) := feistelNetwork_describes.convinces_ten rfl three q

/-- For eight Even–Mansour rounds the constant 1000 will do. -/
theorem evenMansour_convinces (γ : Fin 9 → K → W) (δ inverse) (three : 3 ≤ t) (q : ℕ) :
    Convinces ((evenMansourNetwork γ δ inverse).simulator (3 * q)) (evenMansour γ) (idealCipher (Fin 8) W) (idealCipher K W)
      q ((18 * t + 2) * q) (evenMansourBound (Nat.card W) q t) := by
  have w : (evenMansourNetwork γ δ inverse).w = 1 := rfl
  refine convinces_of_lt_one (qS := 6 * t * (3 * q)) (by ring_nf; omega) fun _ =>
    ⟨(evenMansourNetwork_describes γ δ inverse).convinces 1000 q t ?_, le_of_eq ?_⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le three
    simp [budget, loss, tally, randomBound, missBound, occupiedBound, longBound, size, w, Fin.sum_univ_succ, before, clashes]
    ring_nf
    omega
  · rw [show (innerSlots 8).card = 12 by decide, evenMansourBound, size, w]
    norm_num [mul_pow]

/-! ## The choice of `t` -/

theorem card_str (n : ℕ) : Nat.card (Str n) = 2 ^ n := by simp

/-- With `t = n + 2`, the factorial cancels the number of words, and a bound that says anything is `O(n² q² / 2ⁿ)`. -/
theorem bound_le {a b c : ℝ} {n : ℕ} (q : ℕ) (hn : 1 ≤ n) (ha : a ≤ 1000) (hb : 0 ≤ b ∧ b ≤ 16) (hc : 0 ≤ c ∧ c ≤ 9)
    (small : (10000 * n ^ 2 * q ^ 2 / 2 ^ n : ℝ) < 1) :
    a * (n + 2 : ℕ) ^ 2 * q ^ 2 / (2 ^ n : ℕ) +
      b * (2 ^ n : ℕ) / (n + 2 + 1).factorial * (c * q ^ 2 / (2 ^ n : ℕ)) ^ (n + 2 + 1) ≤
        (10000 * n ^ 2 * q ^ 2 / 2 ^ n : ℝ) := by
  have factorial : 2 ^ n ≤ (n + 2 + 1).factorial := n.two_pow_le_factorial_succ.trans (Nat.factorial_le (by omega))
  have cancel : (2 ^ n / (n + 2 + 1).factorial : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast factorial) (by positivity)
  have nonneg : (0 : ℝ) ≤ q ^ 2 / 2 ^ n := by positivity
  replace hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  simp only [mul_div_assoc] at small ⊢
  generalize (q ^ 2 / 2 ^ n : ℝ) = x at *
  have grow : x ≤ n ^ 2 * x := le_mul_of_one_le_left nonneg (by nlinarith)
  have ratio : c * x ≤ 9 * x := mul_le_mul_of_nonneg_right hc.2 nonneg
  have first : a * (n + 2) ^ 2 * x ≤ 1000 * (3 * n) ^ 2 * x := by gcongr; linarith
  have second : b * (2 ^ n / (n + 2 + 1).factorial) * (c * x) ^ (n + 2 + 1) ≤ 16 * (c * x) :=
    mul_le_mul ((mul_le_of_le_one_right hb.1 cancel).trans hb.2)
      (pow_le_of_le_one (mul_nonneg hc.1 nonneg) (by linarith) (by omega)) (pow_nonneg (mul_nonneg hc.1 nonneg) _) (by norm_num)
  linarith

/-- The same for any number `N` of words, with `t = max(3, ⌈log₂ N⌉)`. -/
theorem logarithmic_t {a b c : ℝ} (ha : a ≤ 1000) (hb : 0 ≤ b ∧ b ≤ 16) (hc : 0 ≤ c ∧ c ≤ 9) {N : ℕ} (q : ℕ) (hN : 2 ≤ N) :
    letI n := Real.logb 2 N
    letI t := max 3 ⌈n⌉₊
    min 1 (a * t ^ 2 * q ^ 2 / N + b * N / (t + 1).factorial * (c * q ^ 2 / N) ^ (t + 1)) ≤ 10000 * n ^ 2 * q ^ 2 / N := by
  have two : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have power : (2 : ℝ) ^ Real.logb 2 N = N := Real.rpow_logb two_pos (by norm_num) (by linarith)
  have hn : 1 ≤ Real.logb 2 N := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; exact two
  generalize Real.logb 2 N = n at *
  have upper : ((max 3 ⌈n⌉₊ : ℕ) : ℝ) ≤ 3 * n := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hn)
    push_cast
    exact max_le (by linarith) (by linarith)
  have lower : n ≤ (max 3 ⌈n⌉₊ : ℕ) := (Nat.le_ceil n).trans (by exact_mod_cast le_max_right _ _)
  generalize max 3 ⌈n⌉₊ = t at *
  have cancel : (N / (t + 1).factorial : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← power]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two lower).trans ?_
    rw [Real.rpow_natCast]
    exact_mod_cast t.two_pow_le_factorial_succ
  have nonneg : (0 : ℝ) ≤ q ^ 2 / N := by positivity
  simp only [mul_div_assoc]
  generalize (q ^ 2 / N : ℝ) = x at *
  rcases le_or_gt 1 (10000 * n ^ 2 * x) with large | small
  · exact (min_le_left ..).trans large
  refine (min_le_right ..).trans ?_
  have grow : x ≤ n ^ 2 * x := le_mul_of_one_le_left nonneg (by nlinarith)
  have ratio : c * x ≤ 9 * x := mul_le_mul_of_nonneg_right hc.2 nonneg
  have first : a * t ^ 2 * x ≤ 1000 * (3 * n) ^ 2 * x := by gcongr
  have second : b * (N / (t + 1).factorial) * (c * x) ^ (t + 1) ≤ 16 * (c * x) :=
    mul_le_mul ((mul_le_of_le_one_right hb.1 cancel).trans hb.2)
      (pow_le_of_le_one (mul_nonneg hc.1 nonneg) (by linarith) (by omega)) (pow_nonneg (mul_nonneg hc.1 nonneg) _) (by norm_num)
  linarith

/-- For `q ≤ N^(1/2 - δ)` and `t ≥ 1 / 2δ`, the powers of `q² / N` cancel the number of words. -/
theorem constant_t {a b c δ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hδ : 0 < δ) {t N q : ℕ} (ht : 1 / (2 * δ) ≤ t) (hN : 1 ≤ N)
    (hq : q ≤ (N : ℝ) ^ (1 / 2 - δ)) :
    a * t ^ 2 * q ^ 2 / N + b * N / (t + 1).factorial * (c * q ^ 2 / N) ^ (t + 1) ≤ (a * t ^ 2 + b * c ^ (t + 1)) * q ^ 2 / N := by
  have one : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have pos : (0 : ℝ) < N := by linarith
  have ratio : (q ^ 2 / N : ℝ) ≤ N ^ (-(2 * δ)) := by
    rw [div_le_iff₀ pos, ← Real.rpow_add_one pos.ne', show -(2 * δ) + 1 = (1 / 2 - δ) * (2 : ℕ) by push_cast; ring,
      Real.rpow_mul_natCast pos.le]
    gcongr
  have cancel : (N * (q ^ 2 / N) ^ t : ℝ) ≤ 1 := by
    rw [← le_div_iff₀' pos, one_div, ← Real.rpow_neg_one]
    refine (pow_le_pow_left₀ (by positivity) ratio t).trans ?_
    rw [← Real.rpow_mul_natCast pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one ?_
    rw [div_le_iff₀ (by positivity)] at ht
    linarith
  have factorial : (1 : ℝ) ≤ (t + 1).factorial := by exact_mod_cast (t + 1).factorial_pos
  have nonneg : (0 : ℝ) ≤ q ^ 2 / N := by positivity
  simp only [mul_div_assoc]
  generalize (q ^ 2 / N : ℝ) = x at *
  have : b * (N / (t + 1).factorial) * (c * x) ^ (t + 1) ≤ b * c ^ (t + 1) * x :=
    calc _ ≤ b * N * (c * x) ^ (t + 1) := by gcongr; exact div_le_self pos.le factorial
      _ = b * c ^ (t + 1) * x * (N * x ^ t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) cancel
  linarith

/-! ## The paper's count -/

/-- The total of Table 4, from its second column, as a multiple of `q²`. The letters are those of Section 22, divided by `q`. -/
def tableFour (r w m ν ω Ω t : ℝ) : ℝ :=
  2 * ((r - 1) * ω + 2 * t * m * Ω) + 2 * t * m * ((r - 3) * m + Ω + 1) + ν * (ω + 2 * m + t * (ω + 3 * m + 1)) + (w - 1) + ω

/-- The terms for the crossings and from Proposition 19.8, where the simulator makes `s q` queries. -/
def otherTerms (r m ν s : ℝ) : ℝ := ν * m ^ 2 + (1.1 * s * m + 2 * r * (m + 2 + 1))

/-- The arithmetic of Section 22: the totals of Table 4 are as printed, and all terms together are within the constants. -/
theorem tableFour_adds_up {t : ℝ} (three : 3 ≤ t) :
    tableFour 10 2 2 4 (8 * t + 4) (32 * t + 24) t = 416 * t ^ 2 + 576 * t + 109 ∧
      tableFour 8 1 3 24 (6 * t + 4) (4 * (6 * t + 4)) t = 576 * t ^ 2 + 954 * t + 300 ∧
      otherTerms 10 2 4 (12 * t + 1) ≤ 16 + (27 * t + 103) ∧ otherTerms 8 3 24 (18 * t + 2) ≤ 216 + (60 * t + 103) ∧
      416 * t ^ 2 + 576 * t + 109 + 16 + (27 * t + 103) ≤ 750 * t ^ 2 ∧
      576 * t ^ 2 + 954 * t + 300 + 216 + (60 * t + 103) ≤ 1000 * t ^ 2 := by
  unfold tableFour otherTerms
  exact ⟨by ring, by ring, by linarith, by linarith, by nlinarith, by nlinarith⟩

end SixRounds.Birthday
