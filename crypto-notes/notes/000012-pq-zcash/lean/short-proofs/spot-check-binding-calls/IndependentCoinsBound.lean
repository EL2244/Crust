import Mathlib
/-! A lower bound for N independent coins, and a Lagrange-form cost bound with the deficiency sum and product bounds (Lemma 2(a, e)) taken as hypotheses. -/
open Finset Real
namespace SpotCheckBinding.IndependentCoinFloor

lemma m_inc {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1) : s * exp (-s) ≤ t * exp (-t) := by
  have a := add_one_le_exp (s - t)
  have e : exp (-t) = exp (s - t) * exp (-s) := by rw [← exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left a (h0.trans h)]

lemma m_dec {s t : ℝ} (h1 : 1 ≤ s) (h : s ≤ t) : t * exp (-t) ≤ s * exp (-s) := by
  have a := add_one_le_exp (t - s)
  have e : exp (-s) = exp (t - s) * exp (-t) := by rw [← exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left a (zero_le_one.trans h1)]

lemma mvt (c : ℝ) {a b : ℝ} (ha : 0 < a) (h : a < b) : ∃ t, a < t ∧ t < b ∧
    (-exp (-b) - c * log b) - (-exp (-a) - c * log a) = (t * exp (-t) - c) * ((b - a) / t) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun s => -exp (-s) - c * log s)
      (-(exp (-x) * (-1)) - c * x⁻¹) x := fun x hx =>
    (((hasDerivAt_id x).neg.exp).neg).sub ((hasDerivAt_log hx.ne').const_mul c)
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := exists_hasDerivAt_eq_slope _ _ h
    (fun x hx => (hd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hd x (ha.trans hx.1))
  refine ⟨t, h1, h2, ?_⟩
  rw [eq_div_iff (by linarith)] at h3
  have : 0 < t := ha.trans h1
  rw [← h3]; field_simp

/-- with c = x e^-x and x(1 + log N - log x) ≤ 1 - e^-N, the function s ↦ -e^-s - c log s is least at s = x among 0 < s ≤ N. -/
lemma tangent {N x s : ℝ} (hx : 0 < x) (hxN : x ≤ N) (hs : 0 < s) (hsN : s ≤ N)
    (h : x * (1 + (log N - log x)) ≤ 1 - exp (-N)) :
    -exp (-x) - x * exp (-x) * log x ≤ -exp (-s) - x * exp (-x) * log s := by
  have ha : 0 ≤ log N - log x := sub_nonneg.2 (log_le_log hx hxN)
  have hx1 : x ≤ 1 := by nlinarith [exp_pos (-N), mul_nonneg hx.le ha]
  rcases lt_trichotomy s x with h1 | rfl | h1
  · obtain ⟨t, t1, t2, e⟩ := mvt (x * exp (-x)) hs h1
    have := mul_nonneg (sub_nonneg.2 (m_inc (hs.trans t1).le t2.le hx1))
      (div_nonneg (sub_nonneg.2 h1.le) (hs.trans t1).le)
    linarith
  · exact le_rfl
  · by_cases hc : x * exp (-x) ≤ s * exp (-s)
    · obtain ⟨t, t1, t2, e⟩ := mvt (x * exp (-x)) hx h1
      have h2 : x * exp (-x) ≤ t * exp (-t) := by
        rcases le_total t 1 with h3 | h3
        · exact m_inc hx.le t1.le h3
        · exact hc.trans (m_dec h3 t2.le)
      have := mul_nonneg (sub_nonneg.2 h2) (div_nonneg (sub_nonneg.2 h1.le) (hx.trans t1).le)
      linarith
    · have hs1 : 1 ≤ s := by
        by_contra h3; exact hc (m_inc hx.le h1.le (not_le.1 h3).le)
      have hN : -exp (-x) - x * exp (-x) * log x ≤ -exp (-N) - x * exp (-x) * log N := by
        have a := add_one_le_exp (-x)
        have b : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left b (mul_nonneg hx.le ha)]
      rcases hsN.eq_or_lt with rfl | h4
      · exact hN
      obtain ⟨t, t1, t2, e⟩ := mvt (x * exp (-x)) hs h4
      have := mul_nonneg (sub_nonneg.2 ((m_dec hs1 t1.le).trans (not_le.1 hc).le))
        (div_nonneg (sub_nonneg.2 h4.le) (hs.trans t1).le)
      linarith

/-- pp ∈ (0,1] on a finite probability space, E[-log2 pp] ≤ A,
x = N 2^-A ≤ (1-e^-N)/(1+A ln 2). Then E[1-(1-pp)^N] (N independent coins accept) ≥ 1-e^-x. -/
theorem coin_accept_bound {Ω : Type} [Fintype Ω] (P pp : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (h1 : ∑ ω, P ω = 1)
    (hp0 : ∀ ω, 0 < pp ω) (hp1 : ∀ ω, pp ω ≤ 1) (N : ℕ) (A : ℝ)
    (hA : ∑ ω, P ω * (-logb 2 (pp ω)) ≤ A)
    (hx : N * (2:ℝ) ^ (-A) ≤ (1 - exp (-(N:ℝ))) / (1 + A * log 2)) :
    1 - exp (-(N * (2:ℝ) ^ (-A))) ≤ ∑ ω, P ω * (1 - (1 - pp ω) ^ N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have hA0 : 0 ≤ A := le_trans (sum_nonneg fun ω _ => mul_nonneg (hP ω)
    (neg_nonneg.2 (logb_nonpos (by norm_num) (hp0 ω).le (hp1 ω)))) hA
  set x := N * (2:ℝ) ^ (-A) with hxd
  have hx0 : 0 < x := by positivity
  have hl : log x = log N - A * log 2 := by
    rw [hxd, log_mul hN'.ne' (by positivity), log_rpow (by norm_num)]; ring
  have hxN : x ≤ N := mul_le_of_le_one_right hN'.le
    (rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  rw [le_div_iff₀ (by positivity)] at hx
  have key : ∀ ω, 1 - exp (-x) + x * exp (-x) * log 2 * (A - (-logb 2 (pp ω)))
      ≤ 1 - (1 - pp ω) ^ N := by
    intro ω
    have t := tangent hx0 hxN (mul_pos hN' (hp0 ω)) (mul_le_of_le_one_right hN'.le (hp1 ω))
      (by rw [hl]; linarith)
    have b : (1 - pp ω) ^ N ≤ exp (-(N * pp ω)) := by
      rw [← mul_neg, exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith [hp1 ω]) (by linarith [add_one_le_exp (-pp ω)]) _
    rw [log_mul hN'.ne' (hp0 ω).ne', hl] at t
    have e : log 2 * logb 2 (pp ω) = log (pp ω) := by rw [logb]; field_simp
    have : x * exp (-x) * log 2 * (A - (-logb 2 (pp ω)))
      = x * exp (-x) * (A * log 2 + log (pp ω)) := by rw [← e]; ring
    linarith
  refine le_trans ?_ (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (key ω) (hP ω))
  have : ∑ ω, P ω * (1 - exp (-x) + x * exp (-x) * log 2 * (A - (-logb 2 (pp ω))))
      = (∑ ω, P ω) * (1 - exp (-x) + x * exp (-x) * log 2 * A)
        - x * exp (-x) * log 2 * ∑ ω, P ω * (-logb 2 (pp ω)) := by
    rw [sum_mul, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [this, h1]
  have : 0 ≤ x * exp (-x) * log 2 := by positivity
  nlinarith

/-- non-vacuity: N = 1, A = 3 meets the side condition. -/
example : ((1:ℕ):ℝ) * (2:ℝ) ^ (-(3:ℝ)) ≤ (1 - exp (-((1:ℕ):ℝ))) / (1 + 3 * log 2) := by
  have a := log_two_lt_d9
  have b := exp_neg_one_lt_d9
  have l2 : 0 < log 2 := log_pos (by norm_num)
  rw [le_div_iff₀ (by positivity), rpow_neg (by norm_num)]
  norm_num at *; linarith

/-- The side condition holds where the page uses the lemma: N = 2^(λ' - 8), A = λ' - 1.049, for 12 ≤ λ' ≤ 170. -/
theorem side_condition (lam : ℕ) (h1 : 12 ≤ lam) (h2 : lam ≤ 170) :
    ((2 ^ (lam - 8) : ℕ) : ℝ) * (2:ℝ) ^ (-(lam - 1.049 : ℝ))
      ≤ (1 - exp (-((2 ^ (lam - 8) : ℕ) : ℝ))) / (1 + (lam - 1.049) * log 2) := by
  have l1 := log_two_lt_d9
  have l2 := log_two_gt_d9
  have a1 : (12 : ℝ) ≤ lam := by exact_mod_cast h1
  have a2 : (lam : ℝ) ≤ 170 := by exact_mod_cast h2
  have x : ((2 ^ (lam - 8) : ℕ) : ℝ) * (2:ℝ) ^ (-(lam - 1.049 : ℝ)) ≤ 1.049 / 128 := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (p := 0.049) (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast, ← rpow_add two_pos, Nat.cast_sub (by omega),
      show ((lam : ℝ) - (8 : ℕ) + -(lam - 1.049)) = 0.049 - (7 : ℕ) by push_cast; ring,
      rpow_sub two_pos, rpow_natCast]
    norm_num at this ⊢; linarith
  have e : exp (-((2 ^ (lam - 8) : ℕ) : ℝ)) ≤ 1 / 100 := by
    have : (16 : ℝ) ≤ (2 ^ (lam - 8) : ℕ) := by
      exact_mod_cast (Nat.pow_le_pow_right two_pos (by omega) : 2 ^ 4 ≤ 2 ^ (lam - 8))
    have q := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 16 by norm_num)
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith : (100 : ℝ) ≤ exp 16).trans (exp_le_exp.2 this))
  refine x.trans ?_
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith

/-- **Cost bound, Lagrange form.** Strata S, stratum s has calls ι s (n_s of them),
kept set K s (k_s), J = one uniform call per stratum; f convex, positive on [0,∞); d ≥ 0;
the deficiency sum Σ_{i∉K} d_i ≤ D (= B'(1+Σk_s) when calls outside the strata are dropped);
the product bound E_J Π_{J minus K} f(d_i) ≤ ε; Mx s any upper bound of cost_s(x) - μ(n_s-k_s)x over x ≥ 0.
Natural logs (rescale μ, Mx for bits). -/
theorem cost_bound {S : Type} [Fintype S] [DecidableEq S] {ι : S → Type} [∀ s, Fintype (ι s)]
    [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)] (K : ∀ s, Finset (ι s)) (d : ∀ s, ι s → ℝ)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f) (hf0 : ∀ x, 0 ≤ x → 0 < f x)
    (hd : ∀ s i, 0 ≤ d s i) (B' μ ε : ℝ) (hμ : 0 ≤ μ) (Mx : S → ℝ)
    (ha : ∑ s, ∑ i ∈ (K s)ᶜ, d s i ≤ B' * (1 + ∑ s, (#(K s) : ℝ)))
    (hc : (∑ J : (∀ s, ι s), ∏ s, if J s ∈ K s then 1 else f (d s (J s)))
      / Fintype.card (∀ s, ι s) ≤ ε)
    (hM : ∀ s x, 0 ≤ x → -log ((#(K s) : ℝ) / Fintype.card (ι s)
        + (1 - (#(K s) : ℝ) / Fintype.card (ι s)) * f x)
        - μ * ((Fintype.card (ι s) : ℝ) - #(K s)) * x ≤ Mx s) :
    -log ε ≤ μ * B' + ∑ s, (μ * B' * #(K s) + Mx s) := by
  have hn : ∀ s, (0:ℝ) < Fintype.card (ι s) := fun s => by exact_mod_cast Fintype.card_pos
  rw [← Fintype.prod_sum (fun s i => if i ∈ K s then (1:ℝ) else f (d s i)), Fintype.card_pi,
    Nat.cast_prod, ← prod_div_distrib] at hc
  set a : S → ℝ := fun s => (∑ i, if i ∈ K s then (1:ℝ) else f (d s i)) / Fintype.card (ι s)
  have ha0 : ∀ s, 0 < a s := fun s => div_pos (sum_pos (fun i _ => by
    split_ifs; exacts [one_pos, hf0 _ (hd s i)]) univ_nonempty) (hn s)
  have key : ∀ s, -log (a s) ≤ Mx s + μ * ∑ i ∈ (K s)ᶜ, d s i := by
    intro s
    have hs : a s = (#(K s) + ∑ i ∈ (K s)ᶜ, f (d s i)) / Fintype.card (ι s) := by
      simp only [a]
      rw [← sum_add_sum_compl (K s), sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by simp [hi]),
        sum_congr rfl (s₁ := (K s)ᶜ) (g := fun i => f (d s i))
          (fun i hi => by simp [mem_compl.1 hi])]
      simp
    have hcard : (#((K s)ᶜ) : ℝ) = Fintype.card (ι s) - #(K s) := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
    rcases ((K s)ᶜ).eq_empty_or_nonempty with h0 | h0
    · have := hM s 0 le_rfl
      rw [h0] at hcard hs ⊢
      have e : (#(K s) : ℝ) = Fintype.card (ι s) := by simp at hcard; linarith
      rw [hs]
      rw [e, div_self (hn s).ne'] at this
      simp [e, (hn s).ne'] at this ⊢; exact this
    · have hr : (0:ℝ) < #((K s)ᶜ) := by exact_mod_cast h0.card_pos
      have j := hf.map_sum_le (t := (K s)ᶜ) (w := fun _ => (#((K s)ᶜ) : ℝ)⁻¹) (p := d s)
        (fun _ _ => by positivity) (by simp [hr.ne']) (fun i _ => hd s i)
      simp only [smul_eq_mul, ← mul_sum] at j
      have hD : 0 ≤ ∑ i ∈ (K s)ᶜ, d s i := sum_nonneg fun i _ => hd s i
      set x := (#((K s)ᶜ) : ℝ)⁻¹ * ∑ i ∈ (K s)ᶜ, d s i with hx
      have hx0 : 0 ≤ x := by positivity
      have m := hM s x hx0
      have e1 : μ * ((Fintype.card (ι s) : ℝ) - #(K s)) * x = μ * ∑ i ∈ (K s)ᶜ, d s i := by
        rw [← hcard, hx]; field_simp
      have e2 : (#(K s) : ℝ) / Fintype.card (ι s) + (1 - (#(K s) : ℝ) / Fintype.card (ι s)) * f x
          = (#(K s) + #((K s)ᶜ) * f x) / Fintype.card (ι s) := by
        rw [hcard]; have := hn s; field_simp
      rw [e1, e2] at m
      have j' : #((K s)ᶜ) * f x ≤ ∑ i ∈ (K s)ᶜ, f (d s i) := by
        rwa [le_inv_mul_iff₀ hr] at j
      have fx := hf0 x hx0
      have := log_le_log (x := (#(K s) + #((K s)ᶜ) * f x) / Fintype.card (ι s)) (y := a s)
        (div_pos (by positivity) (hn s)) (by rw [hs]; have := hn s; gcongr)
      linarith
  have h2 := log_le_log (prod_pos fun s _ => ha0 s) hc
  rw [log_prod (fun s _ => (ha0 s).ne')] at h2
  have h3 := sum_le_sum fun s (_ : s ∈ univ) => key s
  rw [sum_neg_distrib, sum_add_distrib, ← mul_sum] at h3
  rw [sum_add_distrib, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left ha hμ]

/-- non-vacuity: one stratum, one unkept call, f = e^-x, d = 1, μ = 1: -log ε ≤ 1, tight. -/
example : -log (exp (-1)) ≤ 1 * 1 + ∑ _s : Unit, (1 * 1 * (#(∅ : Finset Unit) : ℝ) + 0) :=
  cost_bound (ι := fun _ : Unit => Unit) (fun _ => ∅) (fun _ _ => 1) (fun x => exp (-x))
    ((convexOn_exp.comp_linearMap (-LinearMap.id)).subset (by simp) (convex_Ici 0))
    (fun _ _ => exp_pos _) (by simp) 1 1 _ zero_le_one (fun _ => 0) (by simp) (by simp) (by simp)

#print axioms coin_accept_bound
#print axioms cost_bound
end SpotCheckBinding.IndependentCoinFloor
