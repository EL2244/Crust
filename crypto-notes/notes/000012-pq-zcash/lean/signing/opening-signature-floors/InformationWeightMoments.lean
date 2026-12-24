import Mathlib
/-! Moment / tail bound for the weights w_a, finite form. log = log2. -/
open Finset Real
namespace WeightMoments

noncomputable def g (a i : ℝ) : ℝ := (1/a) * logb 2 (a + (1-a) * 2^i) - ((1-a)/a) * i
/-- the weight w_a -/
noncomputable def w (a i : ℝ) : ℝ := if 0 < i then g a i else 0

variable {a : ℝ}

lemma arg_pos (h0 : 0 < a) (h1 : a < 1) (i : ℝ) : 0 < a + (1-a) * (2:ℝ)^i := by
  have : 0 < (2:ℝ)^i := rpow_pos_of_pos two_pos i
  have : 0 < 1 - a := by linarith
  positivity

lemma bern {p x : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hx : 0 ≤ x) : x ^ p ≤ 1 + p * (x - 1) := by
  have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) h0 h1
  simpa using this

lemma two_pow_ag (h0 : 0 < a) (h1 : a < 1) (i : ℝ) :
    (2:ℝ) ^ ((1-a) * i + a * g a i) = a + (1-a) * 2^i := by
  have : (1-a) * i + a * g a i = logb 2 (a + (1-a) * 2^i) := by unfold g; field_simp; ring
  rw [this, rpow_logb two_pos (by norm_num) (arg_pos h0 h1 i)]

lemma bern2 (h0 : 0 < a) (h1 : a < 1) (i : ℝ) : (2:ℝ) ^ ((1-a) * i) ≤ a + (1-a) * 2^i := by
  rw [mul_comm, rpow_mul two_pos.le]
  have := bern (p := 1-a) (x := (2:ℝ)^i) (by linarith) (by linarith) (rpow_pos_of_pos two_pos i).le
  linarith

lemma g_zero : g a 0 = 0 := by simp [g]

lemma g_nonneg (h0 : 0 < a) (h1 : a < 1) (i : ℝ) : 0 ≤ g a i := by
  have h := bern2 h0 h1 i
  rw [← two_pow_ag h0 h1, rpow_le_rpow_left_iff one_lt_two] at h
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a * g a i) h0

lemma w_eq (i : ℝ) : w a i = g a (max i 0) := by
  unfold w; split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.1 h), g_zero]

theorem w_nonneg (h0 : 0 < a) (h1 : a < 1) (i : ℝ) : 0 ≤ w a i := by
  rw [w_eq]; exact g_nonneg h0 h1 _

/-- pointwise step: x^(1-a) 2^(a w) <= 1+(1-a)(x-1), written with x = 2^i -/
theorem pointwise (h0 : 0 < a) (h1 : a < 1) (i : ℝ) :
    (2:ℝ) ^ ((1-a) * i + a * w a i) ≤ 1 + (1-a) * (2^i - 1) := by
  unfold w; split_ifs
  · rw [two_pow_ag h0 h1]; linarith
  · have := bern2 h0 h1 i; simp only [mul_zero, add_zero]; linarith

/-- information iota = log2 (p/u) -/
noncomputable def iota (p u : ℝ) : ℝ := logb 2 (p / u)

lemma term_le (h0 : 0 < a) (h1 : a < 1) {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) :
    p * (2:ℝ) ^ (a * (w a (iota p u) - iota p u)) ≤ a * u + (1-a) * p := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp only [zero_mul, mul_zero, add_zero]; positivity
  · have hx : (2:ℝ) ^ iota p u = p / u := rpow_logb two_pos (by norm_num) (div_pos h hu)
    have hp' : p = u * 2 ^ iota p u := by rw [hx]; field_simp
    have := pointwise h0 h1 (iota p u)
    calc p * (2:ℝ) ^ (a * (w a (iota p u) - iota p u))
        = u * (2 ^ iota p u * 2 ^ (a * (w a (iota p u) - iota p u))) := by
          rw [← mul_assoc, ← hp']
      _ = u * 2 ^ ((1-a) * iota p u + a * w a (iota p u)) := by
          rw [← rpow_add two_pos]; congr 2; ring
      _ ≤ u * (1 + (1-a) * (2 ^ iota p u - 1)) := mul_le_mul_of_nonneg_left this hu.le
      _ = a * u + (1-a) * (u * 2 ^ iota p u) := by ring
      _ = _ := by rw [← hp']

/-- **one-step moment inequality**: E_P 2^(a(w(iota)-iota)) <= 1 -/
theorem one_step {Ω : Type*} [Fintype Ω] (h0 : 0 < a) (h1 : a < 1) (P u : Ω → ℝ)
    (hP : ∀ y, 0 ≤ P y) (hu : ∀ y, 0 < u y) (sP : ∑ y, P y ≤ 1) (su : ∑ y, u y ≤ 1) :
    ∑ y, P y * (2:ℝ) ^ (a * (w a (iota (P y) (u y)) - iota (P y) (u y))) ≤ 1 := by
  refine (sum_le_sum fun y _ => term_le h0 h1 (hP y) (hu y)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]; nlinarith

/-- E 2^(-a iota_0) <= 1 -/
theorem zero_step {Ω : Type*} [Fintype Ω] (h0 : 0 < a) (h1 : a < 1) (P u : Ω → ℝ)
    (hP : ∀ y, 0 ≤ P y) (hu : ∀ y, 0 < u y) (sP : ∑ y, P y ≤ 1) (su : ∑ y, u y ≤ 1) :
    ∑ y, P y * (2:ℝ) ^ (-(a * iota (P y) (u y))) ≤ 1 := by
  refine le_trans (sum_le_sum fun y _ => ?_) (one_step h0 h1 P u hP hu sP su)
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two ?_) (hP y)
  have := mul_nonneg h0.le (w_nonneg h0 h1 (iota (P y) (u y)))
  linarith

/-- the history before step i -/
def hist {α : Type*} {n : ℕ} (y : Fin n → α) (i : Fin n) : Fin i → α :=
  fun j => y ⟨j, j.2.trans i.2⟩

lemma adapted_sum_le {α : Type*} [Fintype α] : ∀ {n : ℕ} (F : (i : Fin n) → (Fin i → α) → α → ℝ)
    (_ : ∀ i h a, 0 ≤ F i h a) (_ : ∀ i h, ∑ a, F i h a ≤ 1),
    ∑ y : Fin n → α, ∏ i, F i (hist y i) (y i) ≤ 1
  | 0, F, _, _ => by simp
  | n+1, F, h0, hF => by
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type, sum_comm]
    have ih := adapted_sum_le (n := n) (fun i h a => F i.castSucc h a) (fun i h a => h0 _ _ _)
      (fun i h => hF _ _)
    refine le_trans (sum_le_sum fun y _ => ?_) ih
    have e1 : ∀ (a : α) (i : Fin n), hist (Fin.snoc y a : Fin (n+1) → α) i.castSucc = hist y i := by
      intro a i; funext j
      have : (⟨j, j.2.trans i.castSucc.2⟩ : Fin (n+1)) = Fin.castSucc ⟨j, j.2.trans i.2⟩ := rfl
      simp only [hist]; rw [this, Fin.snoc_castSucc]
    have e2 : ∀ (a : α), hist (Fin.snoc y a : Fin (n+1) → α) (Fin.last n) = y := by
      intro a; funext j
      have : (⟨j, j.2.trans (Fin.last n).2⟩ : Fin (n+1)) = Fin.castSucc ⟨j, j.2⟩ := rfl
      simp only [hist]; rw [this, Fin.snoc_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have : ∀ a : α, (∏ i : Fin n, F i.castSucc (hist (fun i => (Fin.snoc y a : Fin (n+1) → α) i) i.castSucc) (y i)) *
        F (Fin.last n) (hist (fun i => (Fin.snoc y a : Fin (n+1) → α) i) (Fin.last n)) a
        = (∏ i : Fin n, F i.castSucc (hist y i) (y i)) * F (Fin.last n) y a := by
      intro a
      congr 1
      · exact prod_congr rfl fun i _ => congrArg (fun h => F i.castSucc h (y i)) (e1 a i)
      · exact congrArg (fun h => F (Fin.last n) h a) (e2 a)
    refine (sum_congr rfl fun a _ => this a).trans_le ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (prod_nonneg fun i _ => h0 _ _ _) (hF _ _)

/-- multiply along the run -/
theorem run_moment {Ω : Type*} [Fintype Ω] {n : ℕ} (h0 : 0 < a) (h1 : a < 1) (u : Ω → ℝ)
    (hu : ∀ y, 0 < u y) (su : ∑ y, u y ≤ 1) (P : (i : Fin n) → (Fin i → Ω) → Ω → ℝ)
    (hP : ∀ i h y, 0 ≤ P i h y) (sP : ∀ i h, ∑ y, P i h y ≤ 1) :
    ∑ y : Fin n → Ω, (∏ i, P i (hist y i) (y i)) *
      (2:ℝ) ^ (∑ i, a * (w a (iota (P i (hist y i) (y i)) (u (y i)))
                          - iota (P i (hist y i) (y i)) (u (y i)))) ≤ 1 := by
  have := adapted_sum_le
    (fun i h v => P i h v * (2:ℝ) ^ (a * (w a (iota (P i h v) (u v)) - iota (P i h v) (u v))))
    (fun i h v => mul_nonneg (hP _ _ _) (rpow_pos_of_pos two_pos _).le)
    (fun i h => one_step h0 h1 _ u (hP i h) hu (sP i h) su)
  simpa only [prod_mul_distrib, rpow_sum_of_pos two_pos] using this

/-- **Moment / tail bound.** Views c ~ mu, (S,coins) s ~ Q c with prior pr, answers y_i ~ P c s i (y_<i), run length
n c s. Bayes form P(W|c) = P_ref(W) Lik(W)/Z(c) and the budget bound E[Pi/Z] <= 1 (budget_bound) are hypotheses. -/
theorem moment_tail_bound {Ω C S : Type*} [Fintype Ω] [Fintype C] [Fintype S] (h0 : 0 < a) (h1 : a < 1) (f : ℝ)
    (u : Ω → ℝ) (hu : ∀ y, 0 < u y) (su : ∑ y, u y ≤ 1)
    (mu : C → ℝ) (hmu : ∀ c, 0 ≤ mu c) (smu : ∑ c, mu c ≤ 1)
    (pr : C → S → ℝ) (hpr : ∀ c s, 0 < pr c s) (spr : ∀ c, ∑ s, pr c s ≤ 1)
    (Q : C → S → ℝ) (hQ : ∀ c s, 0 ≤ Q c s) (sQ : ∀ c, ∑ s, Q c s ≤ 1)
    (n : C → S → ℕ) (P : (c : C) → (s : S) → (i : Fin (n c s)) → (Fin i → Ω) → Ω → ℝ)
    (hP : ∀ c s i h y, 0 ≤ P c s i h y) (sP : ∀ c s i h, ∑ y, P c s i h y ≤ 1)
    (Lik : (c : C) → (s : S) → (Fin (n c s) → Ω) → ℝ) (Z Pi : C → ℝ)
    (hZ : ∀ c, 0 < Z c) (hPi : ∀ c, 0 < Pi c)
    (bayes : ∀ c s y, Q c s * ∏ i, P c s i (hist y i) (y i)
      = (pr c s * ∏ i, u (y i)) * Lik c s y / Z c)
    (L2 : ∑ c, mu c * (Pi c / Z c) ≤ 1) :
    ∑ c, ∑ s, ∑ y : Fin (n c s) → Ω,
      (if logb 2 (Lik c s y / Pi c) + f / a
            < ∑ i, w a (iota (P c s i (hist y i) (y i)) (u (y i)))
        then mu c * (Q c s * ∏ i, P c s i (hist y i) (y i)) else 0) ≤ (2:ℝ) ^ (-f) := by
  have p2 : ∀ t : ℝ, 0 < (2:ℝ) ^ t := fun t => rpow_pos_of_pos two_pos t
  have key : ∀ c s (y : Fin (n c s) → Ω),
      (if logb 2 (Lik c s y / Pi c) + f / a
            < ∑ i, w a (iota (P c s i (hist y i) (y i)) (u (y i)))
        then mu c * (Q c s * ∏ i, P c s i (hist y i) (y i)) else 0) ≤
      ((2:ℝ) ^ (-f) * (mu c * (Pi c / Z c) ^ a) * (Q c s * (2:ℝ) ^ (-(a * iota (Q c s) (pr c s))))) *
       ((∏ i, P c s i (hist y i) (y i)) *
        (2:ℝ) ^ (∑ i, a * (w a (iota (P c s i (hist y i) (y i)) (u (y i)))
                          - iota (P c s i (hist y i) (y i)) (u (y i))))) := by
    intro c s y
    have hr : 0 < Pi c / Z c := div_pos (hPi c) (hZ c)
    have hPP : 0 ≤ ∏ i, P c s i (hist y i) (y i) := prod_nonneg fun i _ => hP _ _ _ _ _
    have := hmu c; have := hQ c s
    split_ifs with hev
    swap
    · positivity
    rcases (hQ c s).eq_or_lt with hq | hq
    · rw [← hq]; simp
    rcases hPP.eq_or_lt with hp | hp
    · rw [← hp]; simp
    have hPi' : ∀ i, P c s i (hist y i) (y i) ≠ 0 := fun i => prod_ne_zero_iff.1 hp.ne' i (mem_univ i)
    have hU : 0 < ∏ i, u (y i) := prod_pos fun i _ => hu _
    have hL : Lik c s y / Pi c = (Q c s / pr c s) * (∏ i, P c s i (hist y i) (y i) / u (y i))
        / (Pi c / Z c) := by
      rw [prod_div_distrib, div_mul_div_comm, bayes]
      have := (hZ c).ne'; have := (hPi c).ne'; have := (hpr c s).ne'; have := hU.ne'
      field_simp
    have hne : ∀ i, P c s i (hist y i) (y i) / u (y i) ≠ 0 := fun i => div_ne_zero (hPi' i) (hu _).ne'
    have hq' : Q c s / pr c s ≠ 0 := (div_pos hq (hpr c s)).ne'
    have hpn : (∏ i, P c s i (hist y i) (y i) / u (y i)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => hne i
    rw [hL, logb_div (mul_ne_zero hq' hpn) hr.ne', logb_mul hq' hpn,
      logb_prod _ _ (fun i _ => hne i)] at hev
    have hra : (Pi c / Z c) ^ a = (2:ℝ) ^ (logb 2 (Pi c / Z c) * a) := by
      rw [rpow_mul two_pos.le, rpow_logb two_pos (by norm_num) hr]
    rw [hra, ← mul_sum, sum_sub_distrib]
    set W := ∑ i, w a (iota (P c s i (hist y i) (y i)) (u (y i)))
    have hI : ∑ i, logb 2 (P c s i (hist y i) (y i) / u (y i))
      = ∑ i, iota (P c s i (hist y i) (y i)) (u (y i)) := rfl
    have hI0 : logb 2 (Q c s / pr c s) = iota (Q c s) (pr c s) := rfl
    rw [hI, hI0] at hev
    set I := ∑ i, iota (P c s i (hist y i) (y i)) (u (y i))
    set I0 := iota (Q c s) (pr c s)
    set R := logb 2 (Pi c / Z c)
    have he : 0 ≤ -f + R * a + -(a * I0) + a * (W - I) := by
      have h3 := mul_lt_mul_of_pos_left hev h0
      have : a * (f / a) = f := mul_div_cancel₀ _ h0.ne'
      nlinarith
    have h4 : (1:ℝ) ≤ 2 ^ (-f + R * a + -(a * I0) + a * (W - I)) := one_le_rpow one_le_two he
    rw [rpow_add two_pos, rpow_add two_pos, rpow_add two_pos] at h4
    calc _ = (mu c * (Q c s * ∏ i, P c s i (hist y i) (y i))) * 1 := (mul_one _).symm
      _ ≤ (mu c * (Q c s * ∏ i, P c s i (hist y i) (y i))) * _ :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hc : ∀ c, 0 ≤ (2:ℝ) ^ (-f) * (mu c * (Pi c / Z c) ^ a) := fun c =>
    mul_nonneg (p2 _).le (mul_nonneg (hmu c) (rpow_pos_of_pos (div_pos (hPi c) (hZ c)) a).le)
  calc _ ≤ ∑ c, (2:ℝ) ^ (-f) * (mu c * (Pi c / Z c) ^ a) := by
        refine sum_le_sum fun c _ => ?_
        calc _ ≤ ∑ s, (2:ℝ) ^ (-f) * (mu c * (Pi c / Z c) ^ a) *
                (Q c s * (2:ℝ) ^ (-(a * iota (Q c s) (pr c s)))) := by
              refine sum_le_sum fun s _ => (sum_le_sum fun y _ => key c s y).trans ?_
              rw [← mul_sum]
              exact mul_le_of_le_one_right (mul_nonneg (hc c) (mul_nonneg (hQ c s) (p2 _).le))
                (run_moment h0 h1 u hu su (P c s) (hP c s) (sP c s))
          _ ≤ _ := by
              rw [← mul_sum]
              exact mul_le_of_le_one_right (hc c)
                (zero_step h0 h1 _ _ (hQ c) (hpr c) (sQ c) (spr c))
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_of_le_one_right (p2 _).le ?_
        calc _ ≤ ∑ c, ((1 - a) * mu c + a * (mu c * (Pi c / Z c))) := by
              refine sum_le_sum fun c _ => ?_
              have := mul_le_mul_of_nonneg_left
                (bern h0.le h1.le (div_pos (hPi c) (hZ c)).le) (hmu c)
              linarith
          _ ≤ 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; nlinarith

/-! ### Shape of w_a -/

lemma holder2 (h0 : 0 < a) (h1 : a < 1) {s t p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    a + (1-a) * (2:ℝ) ^ (p * s + q * t) ≤ (a + (1-a) * 2^s) ^ p * (a + (1-a) * 2^t) ^ q := by
  have hA := arg_pos h0 h1 s
  have hB := arg_pos h0 h1 t
  set A := a + (1-a) * (2:ℝ)^s with eA
  set B := a + (1-a) * (2:ℝ)^t with eB
  have hs : 0 < (2:ℝ)^s := rpow_pos_of_pos two_pos s
  have ht : 0 < (2:ℝ)^t := rpow_pos_of_pos two_pos t
  have i1 := geom_mean_le_arith_mean2_weighted hp hq (div_pos one_pos hA).le (div_pos one_pos hB).le hpq
  have i2 := geom_mean_le_arith_mean2_weighted hp hq (div_pos hs hA).le (div_pos ht hB).le hpq
  rw [div_rpow one_pos.le hA.le, div_rpow one_pos.le hB.le, one_rpow, one_rpow, div_mul_div_comm,
    one_mul] at i1
  rw [div_rpow hs.le hA.le, div_rpow ht.le hB.le, div_mul_div_comm, ← rpow_mul two_pos.le,
    ← rpow_mul two_pos.le, ← rpow_add two_pos, mul_comm s, mul_comm t] at i2
  have hD : 0 < A ^ p * B ^ q := mul_pos (rpow_pos_of_pos hA _) (rpow_pos_of_pos hB _)
  rw [← div_le_one hD]
  have e : a * (p * (1 / A) + q * (1 / B)) + (1-a) * (p * (2^s / A) + q * (2^t / B)) = 1 := by
    have : a * (p * (1 / A) + q * (1 / B)) + (1-a) * (p * (2^s / A) + q * (2^t / B))
      = p * ((a + (1-a) * 2^s) / A) + q * ((a + (1-a) * 2^t) / B) := by ring
    rw [this, ← eA, ← eB, div_self hA.ne', div_self hB.ne']; linarith
  have j1 := mul_le_mul_of_nonneg_left i1 h0.le
  have j2 := mul_le_mul_of_nonneg_left i2 (by linarith : 0 ≤ 1 - a)
  calc _ = a * (1 / (A ^ p * B ^ q)) + (1-a) * (2 ^ (p * s + q * t) / (A ^ p * B ^ q)) := by ring
    _ ≤ _ := by linarith

lemma g_convex (h0 : 0 < a) (h1 : a < 1) {s t p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    g a (p * s + q * t) ≤ p * g a s + q * g a t := by
  have h := holder2 h0 h1 (s := s) (t := t) hp hq hpq
  rw [← two_pow_ag h0 h1, ← two_pow_ag h0 h1 s, ← two_pow_ag h0 h1 t, ← rpow_mul two_pos.le,
    ← rpow_mul two_pos.le, ← rpow_add two_pos, rpow_le_rpow_left_iff one_lt_two] at h
  exact le_of_mul_le_mul_left (by linarith) h0

lemma g_mono (h0 : 0 < a) (h1 : a < 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : g a s ≤ g a t := by
  rcases (hs.trans hst).eq_or_lt with h | h
  · have : s = t := by linarith
    rw [this]
  · have hp : 0 ≤ s / t := div_nonneg hs h.le
    have hp1 : s / t ≤ 1 := (div_le_one h).2 hst
    have := g_convex h0 h1 (s := t) (t := 0) (q := 1 - s / t) hp (by linarith) (by ring)
    rw [g_zero, div_mul_cancel₀ _ h.ne'] at this
    simp only [mul_zero, add_zero] at this
    exact this.trans (mul_le_of_le_one_left (g_nonneg h0 h1 t) hp1)

theorem w_convex (h0 : 0 < a) (h1 : a < 1) : ConvexOn ℝ Set.univ (w a) := by
  refine ⟨convex_univ, fun s _ t _ p q hp hq hpq => ?_⟩
  simp only [smul_eq_mul, w_eq]
  refine le_trans (g_mono h0 h1 (le_max_right _ _) ?_) (g_convex h0 h1 hp hq hpq)
  have := mul_le_mul_of_nonneg_left (le_max_left s 0) hp
  have := mul_le_mul_of_nonneg_left (le_max_left t 0) hq
  have := mul_nonneg hp (le_max_right s 0)
  have := mul_nonneg hq (le_max_right t 0)
  exact max_le (by linarith) (by linarith)

/-- convexity step: at most j points with total information I = sum iota+ carry weight
at least j w_a(I/j) -/
theorem catch_jensen {ι : Type*} (h0 : 0 < a) (h1 : a < 1) (R : Finset ι) (x : ι → ℝ) (j : ℕ)
    (hj : 0 < j) (hR : R.card ≤ j) :
    j * w a ((∑ i ∈ R, max (x i) 0) / j) ≤ ∑ i ∈ R, w a (x i) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hR' : (R.card : ℝ) ≤ j := by exact_mod_cast hR
  have h := (w_convex h0 h1).map_add_sum_le (t := R) (w := fun _ => (1:ℝ) / j)
    (p := fun i => max (x i) 0) (v := 1 - R.card / j) (q := 0)
    (fun _ _ => by positivity) (by simp; ring) (fun _ _ => trivial)
    (by rw [sub_nonneg, div_le_one hj']; exact hR') trivial
  have w0 : w a 0 = 0 := by simp [w]
  have wm : ∀ i, w a (max (x i) 0) = w a (x i) := fun i => by rw [w_eq, w_eq]; simp
  simp only [smul_eq_mul, mul_zero, zero_add, w0, wm, ← mul_sum] at h
  rw [one_div, inv_mul_eq_div, inv_mul_eq_div, le_div_iff₀ hj'] at h
  linarith

/-! ### Budget and guessing bounds -/

/-- Budget bound: P(c) = u(answers) Z(c) and u x Pi a sub-law give E[Pi/Z] <= 1 -/
theorem budget_bound {C : Type*} [Fintype C] (mu ua Z Pi : C → ℝ) (hZ : ∀ c, 0 < Z c)
    (hmu : ∀ c, mu c = ua c * Z c) (h : ∑ c, ua c * Pi c ≤ 1) : ∑ c, mu c * (Pi c / Z c) ≤ 1 := by
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) h
  rw [hmu]; have := (hZ c).ne'; field_simp

/-- Guessing bound: on an event where P(S,o) <= B prior(S) nu(o), a guess reading o only hits S
with probability <= B m, m = max prior (B = 2^K, m = 2^-k) -/
theorem guess_bound {S O : Type*} [Fintype S] [Fintype O] [DecidableEq S] (P : S → O → ℝ)
    (pr : S → ℝ) (nu : O → ℝ) (ev : S → O → Prop) [∀ s o, Decidable (ev s o)] (guess : O → S)
    (B m : ℝ) (hB : 0 ≤ B) (hm0 : 0 ≤ m) (hm : ∀ s, pr s ≤ m) (hnu : ∀ o, 0 ≤ nu o)
    (snu : ∑ o, nu o ≤ 1) (h : ∀ s o, ev s o → P s o ≤ B * pr s * nu o) :
    ∑ o, ∑ s, (if ev s o ∧ guess o = s then P s o else 0) ≤ B * m := by
  calc _ ≤ ∑ o, B * m * nu o := by
        refine sum_le_sum fun o _ => ?_
        rw [sum_eq_single (guess o) (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
        have := hnu o
        split_ifs with he
        · exact (h _ _ he.1).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm _) hB) this)
        · positivity
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (mul_nonneg hB hm0) snu
end WeightMoments
#print axioms WeightMoments.w_nonneg
#print axioms WeightMoments.pointwise
#print axioms WeightMoments.one_step
#print axioms WeightMoments.zero_step
#print axioms WeightMoments.run_moment
#print axioms WeightMoments.moment_tail_bound
#print axioms WeightMoments.w_convex
#print axioms WeightMoments.catch_jensen
#print axioms WeightMoments.budget_bound
#print axioms WeightMoments.guess_bound
