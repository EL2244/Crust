import Shared.LinearAlgebra.Growth.LeadingTerm

/-! # Bounding an expression between exponentials

The tactic `growth` compares expressions that grow or decay faster than any power by comparing their logarithms. -/

noncomputable section

open Filter Topology Real Asymptotics

namespace Shared.Growth

/-- `|f| ≤ exp u` for all large `n`. -/
def ExpUpper (f u : ℕ → ℝ) : Prop := ∀ᶠ n in atTop, |f n| ≤ exp (u n)

/-- `exp u ≤ f` for all large `n`. -/
def ExpLower (f u : ℕ → ℝ) : Prop := ∀ᶠ n in atTop, exp (u n) ≤ f n

variable {f g u v : ℕ → ℝ} {C a b c : ℝ}

private theorem both {p q r : ℕ → Prop} (hp : ∀ᶠ n in atTop, p n) (hq : ∀ᶠ n in atTop, q n)
    (h : ∀ n, p n → q n → r n) : ∀ᶠ n in atTop, r n := (hp.and hq).mono fun n hn => h n hn.1 hn.2

namespace ExpUpper

theorem log (f : ℕ → ℝ) : ExpUpper f fun n => Real.log (f n) := Eventually.of_forall fun n => by
  simpa using le_exp_log |f n|

theorem exp (u : ℕ → ℝ) : ExpUpper (fun n => Real.exp (u n)) u :=
  Eventually.of_forall fun _ => (abs_of_pos (exp_pos _)).le

theorem of_leading (h : Leading f C a b c) :
    ExpUpper f fun n => a * Real.log n + b * Real.log (Real.log n) + (|c| + 1) * Real.log (Real.log n) ^ (1 / 2 : ℝ) * 2 := by
  have h₂ : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have := (h.of_below (c' := |c| + 1) (.third le_rfl le_rfl (by linarith [le_abs_self c]))).abs
  refine both (Tendsto.eventually this (gt_mem_nhds (by simp : |(0 : ℝ)| < 1))) (h₂.eventually_ge_atTop 0) fun n hn h0 => ?_
  refine ((div_lt_one (monomial_pos ..)).1 hn).le.trans (exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (log_le_rpow_div h0 one_half_pos) (by positivity : 0 ≤ |c| + 1)
  linarith

theorem of_eq (h : ∀ n, f n = g n) (hg : ExpUpper g u) : ExpUpper f u := funext h ▸ hg

theorem squeeze (h : AbsAtMost f g) (hg : ExpUpper g u) : ExpUpper f u :=
  both h hg fun _ h₁ h₂ => h₁.trans ((le_abs_self _).trans h₂)

theorem neg (h : ExpUpper f u) : ExpUpper (fun n => -f n) u := by simpa only [ExpUpper, abs_neg] using h

protected theorem abs (h : ExpUpper f u) : ExpUpper (fun n => |f n|) u := by simpa only [ExpUpper, abs_abs] using h

theorem mul (hf : ExpUpper f u) (hg : ExpUpper g v) : ExpUpper (fun n => f n * g n) fun n => u n + v n :=
  both hf hg fun _ h₁ h₂ => by rw [abs_mul, exp_add]; exact mul_le_mul h₁ h₂ (abs_nonneg _) (exp_pos _).le

theorem add (hf : ExpUpper f u) (hg : ExpUpper g v) :
    ExpUpper (fun n => f n + g n) fun n => max (u n) (v n) + Real.log 2 :=
  both hf hg fun n h₁ h₂ => by
    rw [exp_add, exp_log two_pos]
    linarith [abs_add_le (f n) (g n), exp_le_exp.2 (le_max_left (u n) (v n)), exp_le_exp.2 (le_max_right (u n) (v n))]

protected theorem max (hf : ExpUpper f u) (hg : ExpUpper g v) :
    ExpUpper (fun n => max (f n) (g n)) fun n => max (u n) (v n) :=
  both hf hg fun n h₁ h₂ => by
    rcases max_choice (f n) (g n) with h | h <;> simp only [h]
    exacts [h₁.trans (exp_le_exp.2 (le_max_left ..)), h₂.trans (exp_le_exp.2 (le_max_right ..))]

theorem inv (h : ExpLower f u) : ExpUpper (fun n => (f n)⁻¹) fun n => -u n :=
  Eventually.mono h fun _ h => by rw [abs_inv, exp_neg]; exact inv_anti₀ (exp_pos _) (h.trans (le_abs_self _))

theorem rpow (h : ExpUpper f u) (hg : AtMost (fun _ => 0) g) : ExpUpper (fun n => f n ^ g n) fun n => u n * g n :=
  both h hg fun _ h₁ h₂ => by rw [exp_mul]; exact (abs_rpow_le_abs_rpow ..).trans (rpow_le_rpow (abs_nonneg _) h₁ h₂)

theorem rpow_log (f g : ℕ → ℝ) : ExpUpper (fun n => f n ^ g n) fun n => Real.log (f n) * g n :=
  Eventually.of_forall fun _ => abs_rpow_le_exp_log_mul ..

theorem abs_log_nat (f : ℕ → ℕ) (h : ExpUpper (fun n => f n) u) : AbsAtMost (fun n => Real.log (f n)) fun n => |u n| :=
  Eventually.mono h fun n hn => by
    rcases (f n).eq_zero_or_pos with h0 | h0
    · simp [h0]
    · rw [abs_of_nonneg (log_natCast_nonneg _)]
      exact ((log_le_iff_le_exp (Nat.cast_pos.2 h0)).2 ((le_abs_self _).trans hn)).trans (le_abs_self _)

theorem abs_log (h : ExpUpper f u) (h' : ExpLower f v) : AbsAtMost (fun n => Real.log (f n)) fun n => |u n| + |v n| :=
  both h h' fun n h₁ h₂ => by
    have h0 := (exp_pos _).trans_le h₂
    have := (log_le_iff_le_exp h0).2 ((le_abs_self _).trans h₁)
    have := (le_log_iff_exp_le h0).2 h₂
    exact abs_le.2 ⟨by linarith [neg_abs_le (v n), abs_nonneg (u n)], by linarith [le_abs_self (u n), abs_nonneg (v n)]⟩

theorem tendsto_zero (h : ExpUpper f u) (hu : Tendsto (fun n => -u n) atTop atTop) : Tendsto f atTop (𝓝 0) :=
  Leading.iff_tendsto.1 (.squeeze_zero h (Leading.iff_tendsto.2 (tendsto_exp_atBot.comp (tendsto_neg_atTop_iff.1 hu))))

theorem lt (hf : ExpUpper f u) (hg : ExpLower g v) (h : Positive fun n => v n - u n) : Positive fun n => g n - f n :=
  both (Eventually.and hf hg) h fun _ h₁ h₂ =>
    sub_pos.2 (((le_abs_self _).trans h₁.1).trans_lt ((exp_lt_exp.2 (sub_pos.1 h₂)).trans_le h₁.2))

end ExpUpper

namespace ExpLower

theorem log (h : Positive f) : ExpLower f fun n => Real.log (f n) := Eventually.mono h fun _ h => (exp_log h).le

theorem exp (u : ℕ → ℝ) : ExpLower (fun n => Real.exp (u n)) u := Eventually.of_forall fun _ => le_rfl

theorem positive (h : ExpLower f u) : Positive f := Eventually.mono h fun _ => (exp_pos _).trans_le

theorem of_eq (h : ∀ n, f n = g n) (hg : ExpLower g u) : ExpLower f u := funext h ▸ hg

theorem mono (h : AtMost g f) (hg : ExpLower g u) : ExpLower f u := both hg h fun _ => le_trans

theorem mul (hf : ExpLower f u) (hg : ExpLower g v) : ExpLower (fun n => f n * g n) fun n => u n + v n :=
  both hf hg fun _ h₁ h₂ => by rw [exp_add]; exact mul_le_mul h₁ h₂ (exp_pos _).le ((exp_pos _).le.trans h₁)

theorem add_left (hf : ExpLower f u) (hg : AtMost (fun _ => 0) g) : ExpLower (fun n => f n + g n) u :=
  both hf hg fun _ => le_add_of_le_of_nonneg

theorem add_small (hf : ExpLower f u) (hg : Tendsto (fun n => g n / f n) atTop (𝓝 0)) :
    ExpLower (fun n => f n + g n) fun n => u n - Real.log 2 :=
  both hf (hg.eventually (lt_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))) fun n h₁ h₂ => by
    rw [exp_sub, exp_log two_pos]
    linarith [(lt_div_iff₀ ((exp_pos _).trans_le h₁)).1 h₂]

theorem add_symm (f g : ℕ → ℝ) (h : ExpLower (fun n => g n + f n) u) : ExpLower (fun n => f n + g n) u :=
  of_eq (fun _ => add_comm ..) h

theorem sup (h : ExpLower f u) (h' : ExpLower f v) : ExpLower f fun n => max (u n) (v n) :=
  both h h' fun n h₁ h₂ => by rcases max_choice (u n) (v n) with h | h <;> simpa only [h]

theorem max_left (h : ExpLower f u) (g : ℕ → ℝ) : ExpLower (fun n => max (f n) (g n)) u :=
  Eventually.mono h fun _ => le_max_of_le_left

theorem max_right (h : ExpLower g u) (f : ℕ → ℝ) : ExpLower (fun n => max (f n) (g n)) u :=
  Eventually.mono h fun _ => le_max_of_le_right

protected theorem min (hf : ExpLower f u) (hg : ExpLower g v) :
    ExpLower (fun n => min (f n) (g n)) fun n => min (u n) (v n) :=
  both hf hg fun _ h₁ h₂ => le_min ((exp_le_exp.2 (min_le_left ..)).trans h₁) ((exp_le_exp.2 (min_le_right ..)).trans h₂)

theorem inv (h : ExpUpper f u) (h' : Positive f) : ExpLower (fun n => (f n)⁻¹) fun n => -u n :=
  both h h' fun _ h₁ h₂ => by rw [exp_neg]; exact inv_anti₀ h₂ ((le_abs_self _).trans h₁)

theorem rpow (h : ExpLower f u) (hg : AtMost (fun _ => 0) g) : ExpLower (fun n => f n ^ g n) fun n => u n * g n :=
  both h hg fun _ h₁ h₂ => by rw [exp_mul]; exact rpow_le_rpow (exp_pos _).le h₁ h₂

theorem rpow_log (h : Positive f) (g : ℕ → ℝ) : ExpLower (fun n => f n ^ g n) fun n => Real.log (f n) * g n :=
  Eventually.mono h fun _ h => (rpow_def_of_pos h _).ge

theorem le_log (h : ExpLower f u) : AtMost u fun n => Real.log (f n) :=
  Eventually.mono h fun _ h => (le_log_iff_exp_le ((exp_pos _).trans_le h)).2 h

theorem tendsto_top (h : ExpLower f u) (hu : Tendsto u atTop atTop) : Tendsto f atTop atTop :=
  tendsto_atTop_mono' _ h (tendsto_exp_atTop.comp hu)

end ExpLower

/-! ## From these relations to the goals of the tactic -/

theorem Rounded.upper (h : Rounded f g) : AbsAtMost f fun n => |g n| + 1 :=
  Eventually.of_forall fun n => by linarith [h n, abs_sub_abs_le_abs_sub (f n) (g n)]

theorem Rounded.lower (h : Rounded f g) : AtMost (fun n => g n - 1) f :=
  Eventually.of_forall fun n => by linarith [(abs_le.1 (h n)).1]

theorem Positive.of_eq (h : ∀ n, f n = g n) (hg : Positive g) : Positive f := funext h ▸ hg

theorem Positive.nonneg (h : Positive f) : AtMost (fun _ => 0) f := Eventually.mono h fun _ => le_of_lt

theorem Positive.lt (f g : ℕ → ℝ) (h : Positive fun n => g n - f n) : ∀ᶠ n in atTop, f n < g n :=
  Eventually.mono h fun _ => sub_pos.1

theorem Positive.le (f g : ℕ → ℝ) (h : Positive fun n => g n - f n) : ∀ᶠ n in atTop, f n ≤ g n :=
  (h.lt f g).mono fun _ => le_of_lt

theorem Positive.nat_lt (f g : ℕ → ℕ) (h : Positive fun n => g n - f n) : ∀ᶠ n in atTop, f n < g n :=
  Eventually.mono h fun _ h => Nat.cast_lt.1 (sub_pos.1 h)

theorem Positive.nat_le (f g : ℕ → ℕ) (h : Positive fun n => g n - f n) : ∀ᶠ n in atTop, f n ≤ g n :=
  (h.nat_lt f g).mono fun _ => le_of_lt

theorem Positive.add_lt (f₁ f₂ g : ℕ → ℝ) (h₁ : Positive fun n => g n / 2 - f₁ n) (h₂ : Positive fun n => g n / 2 - f₂ n) :
    Positive fun n => g n - (f₁ n + f₂ n) := both h₁ h₂ fun _ h₁ h₂ => by linarith

theorem tendsto_of_eq {l : Filter ℝ} (h : ∀ n, f n = g n) (hg : Tendsto g atTop l) : Tendsto f atTop l := funext h ▸ hg

theorem tendsto_nat (f : ℕ → ℕ) (h : Tendsto (fun n => (f n : ℝ)) atTop atTop) : Tendsto f atTop atTop :=
  tendsto_natCast_atTop_iff.1 h

theorem Positive.isLittleO (hg : Positive g) (f : ℕ → ℝ) (h : Tendsto (fun n => f n / g n) atTop (𝓝 0)) :
    f =o[atTop] g := (isLittleO_iff_tendsto' (Eventually.mono hg fun _ h h' => (h.ne' h').elim)).2 h

theorem Positive.isBigO (hg : Positive g) (f : ℕ → ℝ) (h : Tendsto (fun n => f n / g n) atTop (𝓝 C)) :
    f =O[atTop] g :=
  .of_bound (|C| + 1) <| both hg (h.abs.eventually (gt_mem_nhds (lt_add_one _))) fun n h₁ h₂ => by
    rw [abs_div, div_lt_iff₀ (abs_pos.2 h₁.ne')] at h₂
    exact h₂.le

theorem always {p : ℕ → Prop} (h : ∀ n, p n) : ∀ᶠ n in atTop, p n := .of_forall h

end Shared.Growth
