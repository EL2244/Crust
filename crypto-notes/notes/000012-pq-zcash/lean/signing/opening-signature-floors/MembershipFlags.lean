import Mathlib
open Finset Real
namespace OracleFloors.VilleFlags

/-! ## Flags. Worlds W with posterior P; the asked point v is a member in W (mem W, answer ans W) or
not (answer drawn from u). -/
section Facts
variable {W Y : Type*} [Fintype W] [Fintype Y] [DecidableEq Y]
variable (P : W → ℝ) (mem : W → Bool) (ans : W → Y) (u : Y → ℝ) (x0 : ℝ)

/-- likelihood ratio of answer y in world W against u -/
noncomputable def L (o : W) (y : Y) : ℝ := if mem o then (if ans o = y then 1 / u y else 0) else 1
/-- x = P(H(v)=y|c)/u -/
noncomputable def x (y : Y) : ℝ := ∑ o, P o * L mem ans u o y
/-- w = P(member|c) -/
noncomputable def w : ℝ := ∑ o, if mem o then P o else 0
/-- flag chance -/
noncomputable def phi (o : W) (y : Y) : ℝ :=
  if mem o ∧ x0 < x P mem ans u y then (x P mem ans u y - x0) / (x P mem ans u y - 1 + w P mem) else 0
/-- joint mass of (world, answer, flag) -/
noncomputable def joint (o : W) (y : Y) (b : Bool) : ℝ :=
  P o * (u y * L mem ans u o y) * (if b then phi P mem ans u x0 o y else 1 - phi P mem ans u x0 o y)
/-- 2^(-step) -/
noncomputable def den (y : Y) (b : Bool) : ℝ :=
  if b then x P mem ans u y - 1 + w P mem else min (x P mem ans u y) x0

variable {P mem ans u x0}
omit [Fintype W] [Fintype Y] in
lemma L_nonneg (hu : ∀ y, 0 < u y) (o y) : 0 ≤ L mem ans u o y := by
  have := hu y
  unfold L; split_ifs <;> positivity
omit [Fintype Y] in
lemma x_nonneg (hP : ∀ o, 0 ≤ P o) (hu : ∀ y, 0 < u y) (y) : 0 ≤ x P mem ans u y :=
  sum_nonneg fun o _ => mul_nonneg (hP o) (L_nonneg hu o y)
lemma w_nonneg (hP : ∀ o, 0 ≤ P o) : 0 ≤ w P mem :=
  sum_nonneg fun o _ => by split_ifs; exacts [hP o, le_rfl]

omit [Fintype Y] in
/-- member part of x is x-1+w (= w rho) -/
lemma member_mass (sP : ∑ o, P o = 1) (y) :
    ∑ o, (if mem o then P o * L mem ans u o y else 0) = x P mem ans u y - 1 + w P mem := by
  rw [← sP]; unfold x w
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun o _ => ?_
  unfold L; split_ifs <;> ring

/-- E_u x = 1 -/
theorem mean_x (sP : ∑ o, P o = 1) (hu : ∀ y, 0 < u y) (su : ∑ y, u y = 1) :
    ∑ y, u y * x P mem ans u y = 1 := by
  unfold x
  simp only [mul_sum]
  rw [sum_comm, ← sP]
  refine sum_congr rfl fun o _ => ?_
  have : ∑ y, u y * L mem ans u o y = 1 := by
    unfold L
    by_cases h : mem o
    · simp only [h, ite_true, mul_ite, mul_zero, sum_ite_eq, mem_univ]
      exact mul_one_div_cancel (hu _).ne'
    · simp [h, su]
  calc _ = P o * ∑ y, u y * L mem ans u o y := by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ = _ := by rw [this, mul_one]

omit [Fintype Y] in
theorem phi_prob (hP : ∀ o, 0 ≤ P o) (h1 : 1 ≤ x0) (o y) :
    0 ≤ phi P mem ans u x0 o y ∧ phi P mem ans u x0 o y ≤ 1 := by
  have := w_nonneg (mem := mem) hP
  unfold phi; split_ifs with h
  · have h2 := h.2
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  · simp

omit [Fintype Y] in
theorem flagged_mass (hP : ∀ o, 0 ≤ P o) (sP : ∑ o, P o = 1) (h1 : 1 ≤ x0) (y) :
    ∑ o, joint P mem ans u x0 o y true = u y * max (x P mem ans u y - x0) 0 := by
  have hw := w_nonneg (mem := mem) hP
  unfold joint phi
  by_cases h : x0 < x P mem ans u y
  · have hm := member_mass (mem := mem) (ans := ans) (u := u) sP y
    rw [max_eq_left (by linarith)]
    calc _ = ∑ o, u y * ((x P mem ans u y - x0) / (x P mem ans u y - 1 + w P mem)) *
          (if mem o then P o * L mem ans u o y else 0) := sum_congr rfl fun o _ => by
            by_cases hm : mem o <;> simp [hm, h]; ring
      _ = _ := by
        rw [← mul_sum, hm, mul_assoc, div_mul_cancel₀ _ (by linarith)]
  · simp [h, max_eq_right (by linarith [not_lt.1 h] : x P mem ans u y - x0 ≤ 0)]

omit [Fintype Y] in
/-- P(y, no flag | c) = u min(x,x0) -/
theorem silent_answer_mass (hP : ∀ o, 0 ≤ P o) (sP : ∑ o, P o = 1) (h1 : 1 ≤ x0) (y) :
    ∑ o, joint P mem ans u x0 o y false = u y * min (x P mem ans u y) x0 := by
  have h := flagged_mass (mem := mem) (ans := ans) (u := u) hP sP h1 y
  have : ∑ o, joint P mem ans u x0 o y false + ∑ o, joint P mem ans u x0 o y true = u y * x P mem ans u y := by
    rw [← sum_add_distrib]; unfold x; rw [mul_sum]
    exact sum_congr rfl fun o _ => by simp [joint]; ring
  rw [h] at this
  rcases le_total (x P mem ans u y) x0 with g | g
  · rw [max_eq_right (by linarith)] at this; rw [min_eq_left g]; linarith
  · rw [max_eq_left (by linarith)] at this; rw [min_eq_right g]; linarith

omit [Fintype Y] in
/-- **Bayes step**: posterior(W | y, flag) * den <= P(W) L(W,y), cross-multiplied
(posterior = joint / total): the ratio to the reference grows by at most 1/den = 2^step. -/
theorem flag_bayes_step (hP : ∀ o, 0 ≤ P o) (sP : ∑ o, P o = 1) (hu : ∀ y, 0 < u y) (h1 : 1 ≤ x0) (o y b) :
    joint P mem ans u x0 o y b * den P mem ans u x0 y b
      ≤ P o * L mem ans u o y * ∑ o', joint P mem ans u x0 o' y b := by
  have hw := w_nonneg (mem := mem) hP
  have hx := x_nonneg (mem := mem) (ans := ans) hP hu y
  have hc : 0 ≤ P o * (u y * L mem ans u o y) := mul_nonneg (hP o) (mul_nonneg (hu y).le (L_nonneg hu o y))
  cases b
  · rw [silent_answer_mass hP sP h1]
    have hp := (phi_prob (mem := mem) (ans := ans) (u := u) hP h1 o y).1
    have hm : 0 ≤ min (x P mem ans u y) x0 := le_min hx (by linarith)
    simp only [joint, den, Bool.false_eq_true, ite_false]
    nlinarith [mul_nonneg (mul_nonneg hc hp) hm]
  · rw [flagged_mass hP sP h1]
    simp only [joint, den, ite_true]
    have : phi P mem ans u x0 o y * (x P mem ans u y - 1 + w P mem) ≤ max (x P mem ans u y - x0) 0 := by
      unfold phi; split_ifs with h
      · rw [div_mul_cancel₀ _ (by linarith [h.2])]; exact le_max_left _ _
      · simp
    nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- the condition on (x0, al) -/
def Cond (x0 al : ℝ) : Prop := ∀ t, x0 ≤ t → (t - x0) * (t - 1) ^ (-al) + x0 ^ (1 - al) ≤ 1 + (1 - al) * (t - 1)

lemma g_le {al x0 t w : ℝ} (a0 : 0 < al) (a1 : al < 1) (h1 : 1 ≤ x0) (hc : Cond x0 al) (ht : 0 ≤ t) (hw : 0 ≤ w) :
    max (t - x0) 0 * (t - 1 + w) ^ (-al) + min t x0 * (min t x0) ^ (-al) ≤ 1 + (1 - al) * (t - 1) := by
  have e : ∀ m : ℝ, 0 ≤ m → m * m ^ (-al) = m ^ (1 - al) := fun m hm => by
    rw [sub_eq_add_neg, rpow_add' hm (by linarith), rpow_one]
  rcases le_or_gt t x0 with g | g
  · rw [max_eq_right (by linarith), min_eq_left g, e t ht, zero_mul, zero_add]
    have := rpow_one_add_le_one_add_mul_self (s := t - 1) (p := 1 - al) (by linarith) (by linarith) (by linarith)
    simpa using this
  · rw [max_eq_left (by linarith), min_eq_right g.le, e x0 (by linarith)]
    have : (t - 1 + w) ^ (-al) ≤ (t - 1) ^ (-al) :=
      rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ t - x0)
    linarith [hc t g.le]

/-- **Moment**: E 2^(al step) = E den^(-al) <= 1 -/
theorem flag_step_moment {al : ℝ} (hP : ∀ o, 0 ≤ P o) (sP : ∑ o, P o = 1) (hu : ∀ y, 0 < u y) (su : ∑ y, u y = 1)
    (a0 : 0 < al) (a1 : al < 1) (h1 : 1 ≤ x0) (hc : Cond x0 al) :
    ∑ z : Y × Bool, (∑ o, joint P mem ans u x0 o z.1 z.2) * den P mem ans u x0 z.1 z.2 ^ (-al) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  have hm := mean_x (mem := mem) (ans := ans) sP hu su
  calc _ ≤ ∑ y, u y * (1 + (1 - al) * (x P mem ans u y - 1)) := sum_le_sum fun y _ => by
        rw [Fintype.sum_bool, silent_answer_mass hP sP h1, flagged_mass hP sP h1]
        have := mul_le_mul_of_nonneg_left
          (g_le a0 a1 h1 hc (x_nonneg (mem := mem) (ans := ans) hP hu y) (w_nonneg (mem := mem) hP)) (hu y).le
        simp only [den, ite_true, Bool.false_eq_true, ite_false]
        linarith
    _ = ∑ y, (al * u y + (1 - al) * (u y * x P mem ans u y)) := sum_congr rfl fun y _ => by ring
    _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hm, su]; ring

theorem joint_total (hP : ∀ o, 0 ≤ P o) (sP : ∑ o, P o = 1) (hu : ∀ y, 0 < u y) (su : ∑ y, u y = 1) (h1 : 1 ≤ x0) :
    ∑ z : Y × Bool, (∑ o, joint P mem ans u x0 o z.1 z.2) = 1 := by
  rw [Fintype.sum_prod_type, ← mean_x (mem := mem) (ans := ans) sP hu su]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_bool, silent_answer_mass hP sP h1, flagged_mass hP sP h1]
  rcases le_total (x P mem ans u y) x0 with g | g
  · rw [max_eq_right (by linarith), min_eq_left g]; ring
  · rw [max_eq_left (by linarith), min_eq_right g]; ring
end Facts

/-- the case x0 = 3, al = 1/2 -/
theorem cond_three_half : Cond 3 (1/2) := by
  intro t ht
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ t = r ^ 2 + 1 :=
    ⟨√(t - 1), sqrt_pos.2 (by linarith), by rw [sq_sqrt (by linarith)]; ring⟩
  have e1 : (r ^ 2 + 1 - 1) ^ (-(1/2 : ℝ)) = r⁻¹ := by
    rw [add_sub_cancel_right, rpow_neg (by positivity), ← sqrt_eq_rpow, sqrt_sq hr.le]
  have e2 : (3:ℝ) ^ (1 - 1/2 : ℝ) ≤ 7/4 := by
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, ← sqrt_eq_rpow]
    exact sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [e1]
  have e3 : (r ^ 2 + 1 - 3) * r⁻¹ ≤ r ^ 2 / 2 - 3/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr]
    nlinarith [mul_nonneg hr.le (sq_nonneg (r - 5/3)), sq_nonneg (r - 5/3)]
  linarith

/-! ## Ville / Doob on finite adapted runs -/
section Ville
variable {S A : Type*} [Fintype A] (p : S → A → ℝ) (nx : S → A → S) (g : S → A → ℝ)
/-- path weight -/
def pw : (n : ℕ) → S → (Fin n → A) → ℝ
  | 0, _, _ => 1
  | n+1, s, y => p s (y 0) * pw n (nx s (y 0)) (Fin.tail y)
/-- the running product, started at m, exceeds lam at SOME time <= n -/
def ex (lam : ℝ) : (n : ℕ) → S → ℝ → (Fin n → A) → Prop
  | 0, _, m, _ => lam < m
  | n+1, s, m, y => lam < m ∨ ex lam n (nx s (y 0)) (m * g s (y 0)) (Fin.tail y)

variable {p nx g}
lemma sum_cons {n : ℕ} (f : (Fin (n+1) → A) → ℝ) : ∑ y, f y = ∑ a, ∑ y : Fin n → A, f (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type]; rfl

lemma pw_sum (p0 : ∀ s a, 0 ≤ p s a) (p1 : ∀ s, ∑ a, p s a ≤ 1) : ∀ n s, ∑ y, pw p nx n s y ≤ 1
  | 0, s => by simp [pw]
  | n+1, s => by
    rw [sum_cons]
    refine le_trans (sum_le_sum fun a _ => ?_) (p1 s)
    simp only [pw, Fin.cons_zero, Fin.tail_cons, ← mul_sum]
    exact mul_le_of_le_one_right (p0 s a) (pw_sum p0 p1 n _)

open Classical in
theorem ville (p0 : ∀ s a, 0 ≤ p s a) (p1 : ∀ s, ∑ a, p s a ≤ 1) (g0 : ∀ s a, 0 ≤ p s a * g s a)
    (g1 : ∀ s, ∑ a, p s a * g s a ≤ 1) (lam : ℝ) (hl : 0 < lam) :
    ∀ n s m, 0 ≤ m → lam * ∑ y, (if ex nx g lam n s m y then pw p nx n s y else 0) ≤ m
  | 0, s, m, hm => by
    by_cases h : lam < m <;> simp [ex, pw, h, hm]; exact h.le
  | n+1, s, m, hm => by
    by_cases h : lam < m
    · simp only [ex, h, true_or, ite_true]
      nlinarith [pw_sum (nx := nx) p0 p1 (n+1) s]
    · rw [sum_cons, mul_sum]
      refine le_trans (sum_le_sum (g := fun a => m * (p s a * g s a)) fun a _ => ?_) ?_
      · simp only [ex, h, false_or, pw, Fin.cons_zero, Fin.tail_cons]
        rcases (p0 s a).eq_or_lt with h0 | h0
        · simp [← h0]
        · have hg : 0 ≤ g s a := nonneg_of_mul_nonneg_right (g0 s a) h0
          have ih := ville p0 p1 g0 g1 lam hl n (nx s a) (m * g s a) (mul_nonneg hm hg)
          have := mul_le_mul_of_nonneg_left ih h0.le
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
          rw [mul_left_comm, mul_sum (a := p s a)]
          congr 1; refine sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
      · rw [← mul_sum]; exact mul_le_of_le_one_right hm (g1 s)
end Ville

open Classical in
/-- **Tail**: views S, each with its own posterior, asked point and successor; the running product of
den^(-al) = 2^(al * sum of steps) ever exceeds 2^f with chance <= 2^-f. -/
theorem flag_step_tail {S W Y : Type*} [Fintype W] [Fintype Y] [DecidableEq Y] (P : S → W → ℝ) (mem : S → W → Bool)
    (ans : S → W → Y) (u : Y → ℝ) (x0 al f : ℝ) (nx : S → Y × Bool → S)
    (hP : ∀ s o, 0 ≤ P s o) (sP : ∀ s, ∑ o, P s o = 1) (hu : ∀ y, 0 < u y) (su : ∑ y, u y = 1)
    (a0 : 0 < al) (a1 : al < 1) (h1 : 1 ≤ x0) (hc : Cond x0 al) (n : ℕ) (s : S) :
    ∑ y, (if ex nx (fun s z => den (P s) (mem s) (ans s) u x0 z.1 z.2 ^ (-al)) (2 ^ f) n s 1 y
      then pw (fun s z => ∑ o, joint (P s) (mem s) (ans s) u x0 o z.1 z.2) nx n s y else 0) ≤ 2 ^ (-f) := by
  have hf : (0:ℝ) < 2 ^ f := by positivity
  have d0 : ∀ s y b, 0 ≤ den (P s) (mem s) (ans s) u x0 y b := by
    intro s y b; cases b
    · exact le_min (x_nonneg (hP s) hu y) (by linarith)
    · simp only [den, ite_true]
      rw [← member_mass (sP s)]
      exact sum_nonneg fun o _ => by split_ifs; exacts [mul_nonneg (hP s o) (L_nonneg hu o y), le_rfl]
  have p0 : ∀ s (z : Y × Bool), 0 ≤ ∑ o, joint (P s) (mem s) (ans s) u x0 o z.1 z.2 := by
    rintro s ⟨y, b⟩; cases b
    · rw [silent_answer_mass (hP s) (sP s) h1]; exact mul_nonneg (hu y).le (d0 s y false)
    · rw [flagged_mass (hP s) (sP s) h1]; exact mul_nonneg (hu y).le (le_max_right _ _)
  have := ville (nx := nx) (g := fun s z => den (P s) (mem s) (ans s) u x0 z.1 z.2 ^ (-al)) p0
    (fun s => (joint_total (hP s) (sP s) hu su h1).le)
    (fun s z => mul_nonneg (p0 s z) (rpow_nonneg (d0 _ _ _) _))
    (fun s => flag_step_moment (hP s) (sP s) hu su a0 a1 h1 hc) _ hf n s 1 zero_le_one
  rw [rpow_neg (by norm_num), ← one_div, le_div_iff₀' hf]
  exact this

/-! ## Marked steps, union bound and block density -/
section Values
variable {S A : Type*} [Fintype A]
/-- number of marked steps (asks of a name-read non-member point); the mark is read from the state BEFORE the step -/
def cnt (mk : S → Bool) (nx : S → A → S) : (n : ℕ) → S → (Fin n → A) → ℕ
  | 0, _, _ => 0
  | n+1, s, y => (if mk s then 1 else 0) + cnt mk nx n (nx s (y 0)) (Fin.tail y)

/-- **Factor**: marked steps have total weight <= x0, others <= 1; paths with <= r marks weigh <= x0^r. -/
theorem marked_steps_factor {p : S → A → ℝ} {nx : S → A → S} {mk : S → Bool} {x0 : ℝ} (h1 : 1 ≤ x0) (p0 : ∀ s a, 0 ≤ p s a)
    (p1 : ∀ s, ∑ a, p s a ≤ if mk s then x0 else 1) :
    ∀ n s r, ∑ y, (if cnt mk nx n s y ≤ r then pw p nx n s y else 0) ≤ x0 ^ r
  | 0, s, r => by simpa [cnt, pw] using one_le_pow₀ h1
  | n+1, s, r => by
    rw [sum_cons]
    have hp := p1 s
    have st : ∀ r' a, ∑ y, (if cnt mk nx n (nx s a) y ≤ r' then p s a * pw p nx n (nx s a) y else 0) ≤ p s a * x0 ^ r' := by
      intro r' a
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (marked_steps_factor (nx := nx) h1 p0 p1 n (nx s a) r') (p0 s a))
      rw [mul_sum]; exact sum_congr rfl fun y _ => by split_ifs <;> simp
    simp only [cnt, pw, Fin.cons_zero, Fin.tail_cons]
    by_cases h : mk s
    · simp only [h, ite_true] at hp ⊢
      cases r with
      | zero => simp
      | succ r =>
        simp only [add_comm 1, Nat.add_le_add_iff_right]
        refine (sum_le_sum fun a _ => st r a).trans ?_
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right hp (by positivity)
    · simp only [h, Bool.false_eq_true, ite_false, zero_add] at hp ⊢
      refine (sum_le_sum fun a _ => st r a).trans ?_
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) hp
end Values

open Classical in
/-- **Union + Markov**: labels = (X, positions), |X| <= 2^mu, j-subsets of [q]; each label has moment <= 3^q';
every catch has s >= a. Under the parameter condition the mass of Bad (catches with j targets) is <= 1/8. -/
theorem naming_union_markov {O X : Type*} [Fintype O] [Fintype X] (Ps : O → ℝ) (hP : ∀ o, 0 ≤ Ps o) (Bad : O → Prop)
    (q j q' : ℕ) (hj : j ≤ q) (lab : O → X × Finset (Fin q)) (hl : ∀ o, Bad o → (lab o).2.card = j)
    (s : O → Fin j → ℝ) (a mu : ℝ) (hs : ∀ o r, Bad o → a ≤ s o r) (hX : (Fintype.card X : ℝ) ≤ 2 ^ mu)
    (mom : ∀ l, ∑ o with (Bad o ∧ lab o = l), Ps o * 2 ^ (∑ r, s o r) ≤ 3 ^ q')
    (c1 : mu + q' * logb 2 3 + logb 2 (q.choose j) + 3 ≤ j * a) :
    ∑ o with Bad o, Ps o ≤ 1 / 8 := by
  have hc : (0:ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos hj
  have m1 : ∑ o with Bad o, Ps o * 2 ^ (∑ r, s o r) ≤ 2 ^ mu * q.choose j * 3 ^ q' := by
    rw [← sum_fiberwise_of_maps_to (g := lab) (t := univ ×ˢ powersetCard j univ)
      (fun o ho => mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hl o (mem_filter.1 ho).2⟩⟩)]
    refine (sum_le_card_nsmul _ _ ((3:ℝ) ^ q') fun l _ => ?_).trans ?_
    · rw [filter_filter]; exact mom l
    · simp only [card_product, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      gcongr
  have m2 : (∑ o with Bad o, Ps o) * 2 ^ (j * a) ≤ ∑ o with Bad o, Ps o * 2 ^ (∑ r, s o r) := by
    rw [sum_mul]
    refine sum_le_sum fun o ho => mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one_le_two ?_) (hP o)
    have := sum_le_sum fun r (_ : r ∈ univ) => hs o r (mem_filter.1 ho).2
    simpa using this
  have m3 : (2:ℝ) ^ mu * q.choose j * 3 ^ q' * 8 ≤ 2 ^ (j * a) := by
    refine le_trans (le_of_eq ?_) (rpow_le_rpow_of_exponent_le one_le_two c1)
    rw [rpow_add two_pos, rpow_add two_pos, rpow_add two_pos, rpow_logb two_pos (by norm_num) hc, mul_comm (q':ℝ),
      rpow_mul (by norm_num), rpow_logb two_pos (by norm_num) (by norm_num), rpow_natCast]
    norm_num; ring
  have : (0:ℝ) < 2 ^ (j * a) := by positivity
  refine le_of_mul_le_mul_right ?_ this
  linarith

open Classical in
/-- **Block density**: one trajectory of a block of m = M/J steps; r t = nominal chance of its step t; the forced
time tau is uniform; a forced step outputs the live target (if any); Ev: no unforced step hits. -/
theorem block_density_ratio (m : ℕ) (hm : 0 < m) (N : ℝ) (hN : 0 ≤ N) (r : Fin m → ℝ) (r0 : ∀ t, 0 ≤ r t) (live hit : Fin m → Prop)
    (hh : ∀ t, hit t → live t ∧ 1 ≤ N * r t) :
    (∑ τ, if (∀ t, t ≠ τ → ¬ hit t) then
        (if live τ then (if hit τ then 1 else 0) else r τ) * ∏ t ∈ univ.erase τ, r t else 0) / m
      ≤ max 1 (N / m) * ∏ t, r t := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have pp : 0 ≤ ∏ t, r t := prod_nonneg fun t _ => r0 t
  by_cases h : ∃ t0, hit t0
  · obtain ⟨t0, h0⟩ := h
    rw [sum_eq_single t0 (fun b _ hb => ite_eq_right fun g => g t0 hb.symm h0) (by simp)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) pp)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hm'.le
    simp only [h0, (hh t0 h0).1, ite_true]
    split_ifs
    · rw [← mul_prod_erase univ r (mem_univ t0), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hh t0 h0).2 (prod_nonneg fun t _ => r0 t)
    · positivity
  · push Not at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) pp)
    rw [div_le_iff₀ hm', one_mul]
    refine (sum_le_card_nsmul _ _ (∏ t, r t) fun τ _ => ?_).trans (by simp [mul_comm])
    simp only [h, not_false_eq_true, implies_true, ite_true, ite_false]
    split_ifs
    · simpa using pp
    · rw [mul_prod_erase univ r (mem_univ τ)]

/-! ### Marks must be read from the state before the step: an example. Worlds 0: no member; 1: u1,u2 members, y=1,1; 2: u1 member, y1=0 -/
section late
noncomputable def uu : Bool → ℝ := fun _ => 1/2
noncomputable def P0 : Fin 3 → ℝ := fun _ => 1/3
def m2 : Fin 3 → Bool := ![false, true, false]
def m1 : Fin 3 → Bool := ![false, true, true]
def an : Fin 3 → Bool := ![false, true, false]
noncomputable def x2 (y2 : Bool) : ℝ := x P0 m2 an uu y2
noncomputable def P1 (y2 : Bool) (o : Fin 3) : ℝ := P0 o * L m2 an uu o y2 / x2 y2
noncomputable def x1 (y2 y1 : Bool) : ℝ := x (P1 y2) m1 an uu y1
/-- late mark (u2 counts iff y1 = 1): moment 17/16 > 1; early mark: exactly 1 -/
theorem late_marks :
    (∑ y2, ∑ y1, uu y2 * uu y1 * (x1 y2 y1 * if y1 then x2 y2 else 1) = 17/16) ∧
    (∑ y2, ∑ y1, uu y2 * uu y1 * (x1 y2 y1 * x2 y2) = 1) := by
  simp [x1, x2, P1, x, L, P0, uu, m1, m2, an, Fin.sum_univ_three]
  norm_num
end late

/-- Step (a) of Theorem 7: with M name steps and h = m/M, the sets F of unforced catches sum to (1+h/N)^M <= e^(m/N). -/
theorem unforced_sets_sum (M : ℕ) (hM : 0 < M) (m N : ℝ) (m0 : 0 ≤ m) (hN : 0 < N) :
    ∑ F : Finset (Fin M), (m / M / N) ^ F.card ≤ exp (m / N) := by
  have e : ∑ F : Finset (Fin M), (m / M / N) ^ F.card = (1 + m / M / N) ^ M := by
    have := prod_one_add (s := (univ : Finset (Fin M))) (f := fun _ => m / M / N)
    simpa [div_pow] using this.symm
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have e2 : m / N = M * (m / M / N) := by field_simp
  rw [e, e2, exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith [add_one_le_exp (m / M / N)]

/-- The choice of parameters in Corollary 2, for any J <= min(q, J*). Ls = Lam*, Lam = J log N, ta = 2^a, and A is the
corollary's A at J = J* (for J = q, conditions (1) and (1') of Theorem 1 hold trivially). The conclusions are, in order:
Lam <= Lam*, which gives (2); z 2^-a <= 1/2; (1) when mu' <= A; (1') when the second bound fails; the second form of (3);
the count of queries; 1 <= K <= 2^(Lam+2); and a success bound above eps. -/
theorem closed_form_params (N q z J K D : ℕ) (T eps Ls : ℝ) (hN : 2 ≤ N) (hq : q ≤ N) (q1 : 1 ≤ q) (hJq' : J ≤ q) (hz : 2 * q ≤ z)
    (e0 : 0 < eps) (e1 : eps < 3/16) (L0 : 0 ≤ Ls) (hLs : Ls ≤ logb 2 (T / (32 * z * eps)))
    (hT : 4 * N * z * (0.7 * Ls + 7) ≤ T) (hJ : J ≤ ⌊Ls / logb 2 (N + 1)⌋₊)
    (hK : K = min ⌊T / (2 * z)⌋₊ (4 * N ^ J)) :
    let Lam := J * logb 2 N
    let ta := T / (2 * N * (0.7 * Ls + 7))
    let A := (logb 2 (T / (N * q)) - logb 2 (0.7 * Ls + 7) - 1) * (J + 1) - 3
    Lam ≤ Ls ∧ 2 * z ≤ ta ∧
      (J + 1 ≤ q → ∀ mu' ≤ A, mu' + logb 2 (q.choose (J+1)) + 3 ≤ (J + 1) * logb 2 ta) ∧
      (J + 1 ≤ q → ∀ mu ≤ A / (D + 1) - 2 * Ls - logb 2 q - 4,
        (D + 1) * (mu + logb 2 (q.choose (J+1)) + 4) + D * Lam ≤ (J + 1) * logb 2 ta) ∧
      (∀ al mu' k : ℝ, al + mu' + 6 * Ls + 25 ≤ k → al + mu' + J * logb 2 (2 * q) + 4 * Lam + 25 ≤ k) ∧
      N + J + (K + 2) * z + (0.7 * Lam + 6) * N * ta ≤ T ∧
      1 ≤ K ∧ K ≤ 4 * N ^ J ∧ eps < min (13/64 : ℝ) (7/64 * (K:ℝ) / (N:ℝ) ^ J) := by
  intro Lam ta A
  have N2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have qN : (q:ℝ) ≤ N := by exact_mod_cast hq
  have Jq : (J:ℝ) ≤ q := by exact_mod_cast hJq'
  have q1' : (1:ℝ) ≤ q := by exact_mod_cast q1
  have zq : 2 * (q:ℝ) ≤ z := by exact_mod_cast hz
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have D0 : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have q0 : (0:ℝ) < q := by linarith
  have z0 : (0:ℝ) < z := by linarith
  have c0 : (0:ℝ) < 0.7 * Ls + 7 := by positivity
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have lg : 0 < logb 2 ((N:ℝ) + 1) := logb_pos one_lt_two (by linarith)
  have lq0 : 0 ≤ logb 2 (q:ℝ) := logb_nonneg one_lt_two q1'
  have lqN : logb 2 (q:ℝ) ≤ logb 2 N := logb_le_logb_of_le one_lt_two q0 qN
  have a1 : Lam ≤ Ls := by
    have : (J:ℝ) ≤ Ls / logb 2 (N + 1) := le_trans (by exact_mod_cast hJ) (Nat.floor_le (by positivity))
    have h1 := (le_div_iff₀ lg).1 this
    have h2 : logb 2 (N:ℝ) ≤ logb 2 (N + 1) := logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_left h2 J0).trans h1
  have a2 : 2 * z ≤ ta := by rw [le_div_iff₀ (by positivity)]; linarith
  have s28 : 28 ≤ T / (2 * z) := by
    rw [le_div_iff₀ (by positivity)]
    have : (2:ℝ) * 7 ≤ N * (0.7 * Ls + 7) := mul_le_mul N2 (by linarith) (by norm_num) (by linarith)
    nlinarith
  have fl := Nat.lt_floor_add_one (T / (2 * z))
  have pw0 : (0:ℝ) < N ^ J := by positivity
  have h1 : J + 1 ≤ q → logb 2 (q.choose (J+1)) ≤ (J + 1) * logb 2 q := fun hJq => by
    have : (q.choose (J+1) : ℝ) ≤ (q:ℝ) ^ (J+1) := by exact_mod_cast Nat.choose_le_pow q (J+1)
    refine (logb_le_logb_of_le one_lt_two (by exact_mod_cast Nat.choose_pos hJq) this).trans (le_of_eq ?_)
    rw [logb_pow]; push_cast; ring
  have h2 : A = (logb 2 ta - logb 2 q) * (J + 1) - 3 := by
    have n0 : (N:ℝ) ≠ 0 := by positivity
    simp only [ta, A]
    rw [logb_div T0.ne' (by positivity), logb_div T0.ne' (by positivity), logb_mul (by positivity) c0.ne',
      logb_mul two_ne_zero n0, logb_mul n0 q0.ne', logb_self_eq_one one_lt_two]; ring
  have Jlq : J * logb 2 (q:ℝ) ≤ Ls := (mul_le_mul_of_nonneg_left lqN J0).trans a1
  refine ⟨a1, a2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hJq mu' hmu
    have := h1 hJq
    rw [h2] at hmu; linarith
  · intro hJq mu hmu
    have b1 : mu + logb 2 (q.choose (J+1)) + 4 ≤ A / (D + 1) - Ls := by have := h1 hJq; linarith
    have b2 := mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℝ) ≤ D + 1)
    have b3 : ((D:ℝ) + 1) * (A / (D + 1)) = A := by field_simp
    have b4 := mul_le_mul_of_nonneg_left a1 D0
    have b5 := mul_nonneg lq0 (by linarith : (0:ℝ) ≤ J + 1)
    rw [mul_sub, b3, h2] at b2
    nlinarith
  · intro al mu' k hk
    have : logb 2 (2 * (q:ℝ)) ≤ 2 * logb 2 N := by
      have := logb_le_logb_of_le one_lt_two (by positivity : 0 < 2 * (q:ℝ)) (show 2 * (q:ℝ) ≤ (N:ℝ) ^ 2 by nlinarith)
      rwa [logb_pow] at this
    have := mul_le_mul_of_nonneg_left this J0
    simp only [Lam] at a1 ⊢; linarith
  · have k1 : (K:ℝ) ≤ T / (2 * z) := by
      refine le_trans ?_ (Nat.floor_le (by positivity))
      exact_mod_cast hK ▸ min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at k1
    have k2 : ta * (2 * N * (0.7 * Ls + 7)) = T := div_mul_cancel₀ _ (by positivity)
    have k3 : (N:ℝ) * (2 * z) ≤ N * ta := mul_le_mul_of_nonneg_left a2 (by linarith)
    have k4 : Lam * (N * ta) ≤ Ls * (N * ta) := mul_le_mul_of_nonneg_right a1 (by positivity)
    have k5 : 0 ≤ ((N:ℝ) - 2) * (2 * z - 1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [hK]
    exact le_min (Nat.le_floor (by push_cast; linarith)) (Nat.succ_le_of_lt (by positivity))
  · exact hK ▸ min_le_right _ _
  · have e2 : eps < 13/64 := by linarith
    refine lt_min_iff.2 ⟨e2, ?_⟩
    rw [lt_div_iff₀ pw0, hK]
    rcases min_choice ⌊T / (2 * z)⌋₊ (4 * N ^ J) with g | g <;> rw [g]
    · have : (N:ℝ) ^ J ≤ T / (32 * z * eps) := by
        rw [← logb_le_logb one_lt_two pw0 (by positivity), logb_pow]; exact a1.trans hLs
      have e : T / (32 * z * eps) = T / (2 * z) / 16 / eps := by field_simp; ring
      rw [e, le_div_iff₀ e0] at this
      linarith
    · push_cast; nlinarith

/-- The hypotheses of `closed_form_params` on Ls, T and J hold at the sizes of the first entry of the table of
openings (N = 2^13, q = 2^10, z = 2N + 2q), with T = 2^125, eps = T / 2^128, Ls = Lam* and J = 8. Its ranges there contain
mu' = 847 and, with one round, mu = 191, and it gives (1) and (1') for them. -/
theorem closed_form_page :
    let Ls := logb 2 ((2:ℝ)^125 / (32 * 18432 * (1/8)))
    let ta := (2:ℝ)^125 / (2 * 8192 * (0.7 * Ls + 7))
    let A := (logb 2 ((2:ℝ)^125 / (8192 * 1024)) - logb 2 (0.7 * Ls + 7) - 1) * 9 - 3
    0 ≤ Ls ∧ 4 * 8192 * 18432 * (0.7 * Ls + 7) ≤ 2^125 ∧ 8 ≤ ⌊Ls / logb 2 (8192 + 1)⌋₊ ∧
      847 ≤ A ∧ 191 ≤ A / 2 - 2 * Ls - logb 2 1024 - 4 ∧
      847 + logb 2 (Nat.choose 1024 9) + 3 ≤ 9 * logb 2 ta ∧
      2 * (191 + logb 2 (Nat.choose 1024 9) + 4) + 8 * logb 2 8192 ≤ 9 * logb 2 ta := by
  intro Ls ta A
  have hA : A = (logb 2 ((2:ℝ)^125 / (8192 * 1024)) - logb 2 (0.7 * Ls + 7) - 1) * 9 - 3 := rfl
  have hL : Ls = logb 2 ((2:ℝ)^125 / (32 * 18432 * (1/8))) := rfl
  have ht : ta = (2:ℝ)^125 / (2 * 8192 * (0.7 * Ls + 7)) := rfl
  clear_value A ta Ls
  have pw : ∀ n : ℕ, logb 2 ((2:ℝ)^n) = n := fun n => by rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]
  have up : ∀ (x : ℝ) (n : ℕ), 0 < x → x^2 ≤ 2^n → logb 2 x ≤ n / 2 := fun x n x0 h => by
    have := logb_le_logb_of_le one_lt_two (by positivity) h
    rw [pw, logb_pow] at this; push_cast at this; linarith
  have l1 : Ls ≤ 109 := by
    have := up ((2:ℝ)^125 / (32 * 18432 * (1/8))) 218 (by positivity) (by norm_num)
    rw [← hL] at this; push_cast at this; linarith
  have l2 : 108 ≤ Ls := by
    have := logb_le_logb_of_le one_lt_two (by positivity : (0:ℝ) < 2^108)
      (show (2:ℝ)^108 ≤ 2^125 / (32 * 18432 * (1/8)) by norm_num)
    rw [pw, ← hL] at this; exact_mod_cast this
  have l3 : logb 2 (0.7 * Ls + 7) ≤ 6.5 := by
    have := up (0.7 * Ls + 7) 13 (by linarith) (by nlinarith)
    push_cast at this; linarith
  have l4 : logb 2 ((8192:ℝ) + 1) ≤ 27 / 2 := by
    have := up ((8192:ℝ) + 1) 27 (by norm_num) (by norm_num)
    push_cast at this; linarith
  have l5 : logb 2 ((2:ℝ)^125 / (8192 * 1024)) = 102 := by
    rw [show (2:ℝ)^125 / (8192 * 1024) = 2^102 by norm_num, pw]; norm_num
  have l6 : logb 2 (1024:ℝ) = 10 := by rw [show (1024:ℝ) = 2^10 by norm_num, pw]; norm_num
  have lg : 0 < logb 2 ((8192:ℝ) + 1) := logb_pos one_lt_two (by norm_num)
  have l7 : 8 * logb 2 ((8192:ℝ) + 1) ≤ Ls :=
    ((mul_le_mul_of_nonneg_left l4 (by norm_num)).trans (by norm_num)).trans l2
  have l8 : 8 ≤ ⌊Ls / logb 2 ((8192:ℝ) + 1)⌋₊ := Nat.le_floor (by push_cast; rw [le_div_iff₀ lg]; exact l7)
  have l9 : 4 * 8192 * 18432 * (0.7 * Ls + 7) ≤ 2^125 := by linarith only [l1]
  have h := closed_form_params 8192 1024 18432 8 _ 1 (2^125) (1/8) Ls (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by push_cast; exact hL.le)
    (by push_cast; exact l9) (by push_cast; exact l8) rfl
  obtain ⟨-, -, h1, h2, -⟩ := h
  have g1 := h1 (by norm_num) 847 (by push_cast; rw [l5]; linarith)
  have g2 := h2 (by norm_num) 191 (by push_cast; rw [l5, l6]; linarith)
  push_cast at g1 g2
  rw [← ht] at g1 g2
  rw [l5] at hA
  exact ⟨by linarith only [l2], l9, l8, by linarith only [hA, l3], by linarith only [hA, l1, l3, l6],
    by linarith only [g1], by linarith only [g2]⟩

/-- At 128 bits (eps = T / 2^128), for N >= 2^13, q >= 128, z >= 2N and D >= 1, the range of mu in the conclusion (1') of
`closed_form_params` ends below 241. So the second case of Corollary 2 rules out no proof for a longer value. -/
theorem closed_form_rounds_end (N q z J D : ℕ) (T Ls : ℝ) (hN : 8192 ≤ N) (hq : 128 ≤ q) (hz : 2 * N ≤ z) (hD : 1 ≤ D)
    (T0 : 0 < T) (e1 : T / 2^128 < 3/16) (L0 : 0 ≤ Ls) (hLs : Ls ≤ logb 2 (T / (32 * z * (T / 2^128))))
    (hJ : J ≤ ⌊Ls / logb 2 (N + 1)⌋₊) :
    ((logb 2 (T / (N * q)) - logb 2 (0.7 * Ls + 7) - 1) * (J + 1) - 3) / (D + 1) - 2 * Ls - logb 2 q - 4 < 241 := by
  have pw : ∀ n : ℕ, logb 2 ((2:ℝ)^n) = n := fun n => by rw [logb_pow, logb_self_eq_one one_lt_two, mul_one]
  have N' : (8192:ℝ) ≤ N := by exact_mod_cast hN
  have q' : (128:ℝ) ≤ q := by exact_mod_cast hq
  have z' : 2 * (N:ℝ) ≤ z := by exact_mod_cast hz
  have D' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have J0 : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have z0 : (0:ℝ) < z := by linarith
  have lo : ∀ (x : ℝ) (n : ℕ), 2^n ≤ x → (n:ℝ) ≤ logb 2 x := fun x n h => by
    have := logb_le_logb_of_le one_lt_two (by positivity) h
    rwa [pw] at this
  have hi : ∀ (x : ℝ) (n : ℕ), 0 < x → x ≤ 2^n → logb 2 x ≤ n := fun x n x0 h => by
    have := logb_le_logb_of_le one_lt_two x0 h
    rwa [pw] at this
  have a1 : (13:ℝ) ≤ logb 2 (N + 1) := by exact_mod_cast lo (N + 1) 13 (by linarith)
  have a2 : (7:ℝ) ≤ logb 2 q := by exact_mod_cast lo q 7 (by linarith)
  have a3 : Ls ≤ 109 := by
    have e : T / (32 * z * (T / 2^128)) = 2^123 / z := by field_simp; norm_num
    have := hi (2^123 / z) 109 (by positivity) (by rw [div_le_iff₀ z0]; linarith)
    rw [e] at hLs; push_cast at this; linarith
  have a4 : 13 * (J:ℝ) ≤ Ls := by
    have : (J:ℝ) ≤ Ls / logb 2 (N + 1) := le_trans (by exact_mod_cast hJ) (Nat.floor_le (div_nonneg L0 (by linarith)))
    have := (le_div_iff₀ (by linarith)).1 this
    nlinarith
  have a5 : (J:ℝ) ≤ 8 := by
    have : J < 9 := by exact_mod_cast (show (J:ℝ) < (9:ℕ) by push_cast; linarith)
    exact_mod_cast Nat.le_of_lt_succ this
  have a6 : logb 2 (T / (N * q)) ≤ 106 := by
    have nq : (8192:ℝ) * 128 ≤ N * q := mul_le_mul N' q' (by norm_num) (by linarith)
    have := hi (T / (N * q)) 106 (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
    exact_mod_cast this
  have a7 : (2.5:ℝ) ≤ logb 2 (0.7 * Ls + 7) := by
    have := lo ((0.7 * Ls + 7)^2) 5 (by nlinarith)
    rw [logb_pow] at this; push_cast at this; linarith
  have b1 : (logb 2 (T / (N * q)) - logb 2 (0.7 * Ls + 7) - 1) * (J + 1) ≤ 102.5 * (J + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have b2 : ((logb 2 (T / (N * q)) - logb 2 (0.7 * Ls + 7) - 1) * (J + 1) - 3) / (D + 1) ≤ (102.5 * (J + 1) - 3) / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith
end OracleFloors.VilleFlags
#print axioms OracleFloors.VilleFlags.mean_x
#print axioms OracleFloors.VilleFlags.phi_prob
#print axioms OracleFloors.VilleFlags.flagged_mass
#print axioms OracleFloors.VilleFlags.silent_answer_mass
#print axioms OracleFloors.VilleFlags.flag_bayes_step
#print axioms OracleFloors.VilleFlags.flag_step_moment
#print axioms OracleFloors.VilleFlags.cond_three_half
#print axioms OracleFloors.VilleFlags.ville
#print axioms OracleFloors.VilleFlags.flag_step_tail
#print axioms OracleFloors.VilleFlags.marked_steps_factor
#print axioms OracleFloors.VilleFlags.naming_union_markov
#print axioms OracleFloors.VilleFlags.block_density_ratio
#print axioms OracleFloors.VilleFlags.late_marks
#print axioms OracleFloors.VilleFlags.unforced_sets_sum
#print axioms OracleFloors.VilleFlags.closed_form_params
#print axioms OracleFloors.VilleFlags.closed_form_page
#print axioms OracleFloors.VilleFlags.closed_form_rounds_end
