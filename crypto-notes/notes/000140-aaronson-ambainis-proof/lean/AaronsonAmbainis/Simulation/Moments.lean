import AaronsonAmbainis.Concentration.AllLevels
import AaronsonAmbainis.Simulation.Hybrid
import Shared.LinearAlgebra.Estimates
import Shared.Quantum.Queries.Influence

/-!
# Saving a factor of `T`

Section 7.3. A function whose degree and spectral sensitivity are both at most `d` has thin tails already at a larger
threshold `ξ`, in which one factor `L` is replaced by `d`. The proof bounds the influences of `(1 + f)^(2q)` from above and
from below, and this bounds a high moment of `1 + f`.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset

variable {Ω : ProductSpace} {f : Ω → ℝ} {W : Ω → Ω.Coord → ℝ} {L m ε : ℝ} {d q k : ℕ}

/-- All that the argument uses about an acceptance probability, with `d = 2 T`. -/
structure IsSmooth (f : Ω → ℝ) (d : ℕ) : Prop where
  bounded : ∀ x, f x ∈ Set.Icc 0 1
  degree : DegreeAtMost d f
  sensitivity : SpectralSensitivityAtMost f d

theorem IsSmooth.one_sub (h : IsSmooth f d) : IsSmooth (fun x => 1 - f x) d where
  bounded x := ⟨by linarith [(h.bounded x).2], by linarith [(h.bounded x).1]⟩
  degree := h.degree.const_sub 1
  sensitivity G hG := by
    simpa only [sub_sub_sub_cancel_left, ← neg_sub (f _) 1, neg_sub_neg, sub_sub_sub_cancel_right, abs_sub_comm]
      using h.sensitivity G hG

/-- The change of `a^(2q)` splits into a square, which the degree controls, and a term that the hybrid argument controls. -/
theorem abs_pow_sub_pow_le_sq_add {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (q : ℕ) :
    |a ^ (2 * q) - b ^ (2 * q)| ≤ (a ^ q - b ^ q) ^ 2 + 2 * q * (a ^ q * b ^ q * |a - b|) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    linarith [this hb ha (le_of_not_ge hab)]
  have b0 : 0 ≤ b := zero_le_one.trans hb
  have slope : a ^ q - b ^ q ≤ q * a ^ q * (a - b) := by
    grw [Real.pow_sub_pow_le_mul b0 hab q, pow_le_pow_right₀ ha (q.sub_le 1)]
    exact sub_nonneg.2 hab
  rw [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ b0 hab _)), abs_of_nonneg (sub_nonneg.2 hab), pow_mul', pow_mul']
  linarith [mul_le_mul_of_nonneg_right slope (pow_nonneg b0 q)]

/-- **The upper bound on the influences.** -/
theorem IsSmooth.changes_le (h : IsSmooth f d) (q : ℕ) :
    ∑ i, meanChange (fun x => (1 + f x) ^ (2 * q)) i ≤ 4 * q * d * Ω.law.ex fun x => (1 + f x) ^ (2 * q) := by
  have one_le (x) : 1 ≤ 1 + f x := le_add_of_nonneg_right (h.bounded x).1
  have squares : ∑ i, exRedraw i (fun x x' => ((1 + f x) ^ q - (1 + f x') ^ q) ^ 2) ≤ _ * Ω.law.ex _ :=
    (DegreeAtMost.pow (.add (.const 1) h.degree) q).sum_ex_sq_sub_le Ω.marginal
  have products := h.sensitivity (fun x => (1 + f x) ^ q) fun x => pow_nonneg (zero_le_one.trans (one_le x)) q
  refine (sum_le_sum fun i _ => exRedraw_mono i
    (ψ := fun x x' => ((1 + f x) ^ q - (1 + f x') ^ q) ^ 2 + 2 * q * ((1 + f x) ^ q * (1 + f x') ^ q * |f x - f x'|))
    (φ := fun x x' => |(1 + f x) ^ (2 * q) - (1 + f x') ^ (2 * q)|) fun x v => ?_).trans ?_
  · simpa only [add_sub_add_left_eq_sub] using abs_pow_sub_pow_le_sq_add (one_le x) (one_le _) q
  · simp only [exRedraw_add, exRedraw_const_mul, sum_add_distrib, ← mul_sum, pow_mul']
    push_cast at squares
    linarith [mul_le_mul_of_nonneg_left products q.cast_nonneg]

/-- **The lower bound on the influences**, from Lemma 6.2 with `τ = 1 / (4 q)`. -/
theorem IsCertificate.le_changes {ξ θ : ℝ} (h : IsCertificate f W L) (hL : 0 < L) (nonneg : ∀ x, 0 ≤ f x) (hq : 1 ≤ q)
    (hξ : 0 ≤ ξ) (light : ∀ i, expectedWeight W i ≤ ξ) (median : IsMedian f m) (hm : 0 ≤ m) (hθ : m ≤ θ) :
    (θ - m) * (Ω.law.ex (fun x => (1 + f x) ^ (2 * q)) / 2 - (1 + θ) ^ (2 * q)) ≤
      32 * q * L * ξ * ∑ i, meanChange (fun x => (1 + f x) ^ (2 * q)) i := by
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.2 hq
  have increasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : (1 + a) ^ (2 * q) ≤ (1 + b) ^ (2 * q) := by gcongr
  obtain ⟨τ, hτ, τ_eq⟩ : ∃ τ : ℝ, 0 < τ ∧ 4 * q * τ = 1 := ⟨1 / (4 * q), by positivity, by field_simp⟩
  have integral := (h.fallsAndRises hL median).levels_above hθ hτ light (φ := fun v => (1 + v) ^ (2 * q))
    fun a b ha => increasing (by linarith)
  -- Lowering `f` by `τ` costs the moment at most a half.
  have shift (x) : (1 + f x) ^ (2 * q) / 2 ≤ (1 + max (f x - τ) θ) ^ (2 * q) := by
    have hx := nonneg x
    have τ_le : 0 ≤ 1 - τ := by nlinarith
    have half : 1 / 2 ≤ (1 - τ) ^ (2 * q) :=
      le_trans (by push_cast; linarith) (one_add_mul_le_pow (a := -τ) (by linarith) (2 * q))
    calc (1 + f x) ^ (2 * q) / 2 ≤ ((1 + f x) * (1 - τ)) ^ (2 * q) := by
          rw [mul_pow, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left half (by positivity)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by nlinarith [le_max_left (f x - τ) θ]) _
  -- Cutting off below `θ` makes every change smaller.
  have cut (x) : (1 + max (f x) θ) ^ (2 * q) = max ((1 + f x) ^ (2 * q)) ((1 + θ) ^ (2 * q)) := by
    obtain le | le := le_total (f x) θ
    · rw [max_eq_right le, max_eq_right (increasing (nonneg x) le)]
    · rw [max_eq_left le, max_eq_left (increasing (hm.trans hθ) le)]
  rw [show 8 * L / τ = 32 * q * L from (div_eq_iff hτ.ne').2 (by linear_combination -8 * L * τ_eq)] at integral
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hθ))
    (integral.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)))
  · rw [Law.ex_sub, Law.ex_const, ← Law.ex_div_const]
    exact sub_le_sub_right (Law.ex_mono _ shift) _
  · simp only [cut, meanChange_eq]
    exact exRedraw_mono i fun x v => abs_max_sub_max_le_abs _ _ _

/-- Markov's inequality for the moment gains this much between `m + ε / 2` and `m + ε`. -/
theorem moment_ratio (hm : 0 ≤ m) (hε : 0 < ε) (range : m + ε ≤ 1) (hk : 1 ≤ k) (hq : 5 * k ≤ q * ε) :
    4 * (1 + (m + ε / 2)) ^ (2 * q) / (1 + (m + ε)) ^ (2 * q) ≤ 1 / 2 ^ k := by
  have eight : 8 ≤ Real.exp (5 / 2) := calc
    (8 : ℝ) ≤ (1 / 4 + 1) ^ 10 := by norm_num
    _ ≤ Real.exp (1 / 4) ^ 10 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have ratio : (1 + (m + ε / 2)) / (1 + (m + ε)) ≤ Real.exp (-(ε / 4)) :=
    le_trans ((div_le_iff₀ (by positivity)).2 (by nlinarith)) (Real.add_one_le_exp _)
  calc 4 * (1 + (m + ε / 2)) ^ (2 * q) / (1 + (m + ε)) ^ (2 * q)
      ≤ 4 * Real.exp (-(ε / 4)) ^ (2 * q) := by rw [mul_div_assoc, ← div_pow]; gcongr
    _ ≤ 4 / Real.exp (5 / 2) ^ k := by
        rw [div_eq_mul_inv 4, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by push_cast; linarith)) (by norm_num)
    _ ≤ 4 ^ k / (4 * 2) ^ k := by gcongr; exacts [le_self_pow₀ (by norm_num) (by omega), by linarith]
    _ = 1 / 2 ^ k := by rw [mul_pow]; field_simp

/-- The two bounds on the influences bound the moment, and the moment bounds the tail. -/
theorem IsSmooth.upper_tail (h : IsSmooth f d) (certificate : IsCertificate f W L) (hL : 0 < L) (hd : 1 ≤ d) (hε : 0 < ε)
    (hk : 1 ≤ k) (hq : 5 * k ≤ q * ε) (light : ∀ i, expectedWeight W i ≤ ε / (1024 * q ^ 2 * L * d))
    (median : IsMedian f m) : Ω.law.pr (fun x => m + ε < f x) ≤ 1 / 2 ^ k := by
  obtain beyond | range := le_total 1 (m + ε)
  · exact (Law.pr_eq_zero _ fun x => ((h.bounded x).2.trans beyond).not_gt).trans_le (by positivity)
  have nonneg (x) := (h.bounded x).1
  obtain ⟨x, hx⟩ := Law.exists_of_pr_pos _ (one_half_pos.trans_le median.below)
  have hm : 0 ≤ m := (nonneg x).trans hx
  have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have q_pos : (0 : ℝ) < q := by nlinarith [Nat.one_le_cast (α := ℝ).2 hk]
  set M := Ω.law.ex fun x => (1 + f x) ^ (2 * q)
  have squeeze := calc
    (m + ε / 2 - m) * (M / 2 - (1 + (m + ε / 2)) ^ (2 * q))
      ≤ 32 * q * L * (ε / (1024 * q ^ 2 * L * d)) * ∑ i, meanChange (fun x => (1 + f x) ^ (2 * q)) i :=
        certificate.le_changes hL nonneg (Nat.cast_pos.1 q_pos) (by positivity) light median hm (by linarith)
    _ ≤ 32 * q * L * (ε / (1024 * q ^ 2 * L * d)) * (4 * q * d * M) :=
        mul_le_mul_of_nonneg_left (h.changes_le q) (by positivity)
    _ = ε / 8 * M := by field_simp; ring
  have moment : M ≤ 4 * (1 + (m + ε / 2)) ^ (2 * q) := le_of_mul_le_mul_left (by linarith) hε
  calc Ω.law.pr (fun x => m + ε < f x)
      ≤ Ω.law.pr fun x => (1 + (m + ε)) ^ (2 * q) ≤ (1 + f x) ^ (2 * q) := Law.pr_mono _ fun x hx => by gcongr
    _ ≤ M / (1 + (m + ε)) ^ (2 * q) := Law.pr_ge_le _ (fun x => by have := nonneg x; positivity) (by positivity)
    _ ≤ 4 * (1 + (m + ε / 2)) ^ (2 * q) / (1 + (m + ε)) ^ (2 * q) := div_le_div_of_nonneg_right moment (by positivity)
    _ ≤ 1 / 2 ^ k := moment_ratio hm hε range hk hq

theorem IsSmooth.thin_tails (h : IsSmooth f d) (certificate : IsCertificate f W L) (hL : 0 < L) (hd : 1 ≤ d) (hε : 0 < ε)
    (hk : 1 ≤ k) (hq : 5 * k ≤ q * ε) (light : ∀ i, expectedWeight W i ≤ ε / (1024 * q ^ 2 * L * d))
    (median : IsMedian f m) : Ω.law.pr (fun x => ε < |f x - m|) ≤ 2 / 2 ^ k :=
  two_tails 1 (h.upper_tail certificate hL hd hε hk hq light median)
    (h.one_sub.upper_tail (certificate.const_sub 1) hL hd hε hk hq light (median.const_sub 1))

end AaronsonAmbainis
