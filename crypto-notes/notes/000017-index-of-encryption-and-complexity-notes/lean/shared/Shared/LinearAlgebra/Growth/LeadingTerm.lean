import Shared.LinearAlgebra.Limits

/-! # Leading terms of the form `C · n^a (log n)^b (log log n)^c`

These are the rules by which the tactic `growth` finds the leading term of an expression. -/

noncomputable section

open Filter Topology Real

namespace Shared.Growth

/-- `n^a (log n)^b (log log n)^c` for large `n`, written so that it is always positive. -/
def monomial (a b c : ℝ) (n : ℕ) : ℝ := exp (a * log n + b * log (log n) + c * log (log (log n)))

/-- `f(n) = (C + o(1)) · n^a (log n)^b (log log n)^c`. For `C = 0` this is only an upper bound. -/
def Leading (f : ℕ → ℝ) (C a b c : ℝ) : Prop := Tendsto (fun n => f n / monomial a b c n) atTop (𝓝 C)

/-- The monomial with the exponents `a, b, c` grows more slowly than the one with `a', b', c'`. -/
inductive Below (a b c a' b' c' : ℝ) : Prop
  | first (h : a < a')
  | second (h₁ : a ≤ a') (h : b < b')
  | third (h₁ : a ≤ a') (h₂ : b ≤ b') (h : c < c')

/-- `f ≤ g` for all large `n`. -/
def AtMost (f g : ℕ → ℝ) : Prop := ∀ᶠ n in atTop, f n ≤ g n

/-- `|f| ≤ g` for all large `n`. -/
def AbsAtMost (f g : ℕ → ℝ) : Prop := ∀ᶠ n in atTop, |f n| ≤ g n

/-- `0 < f` for all large `n`. -/
def Positive (f : ℕ → ℝ) : Prop := ∀ᶠ n in atTop, 0 < f n

/-- `f` is `g` up to rounding. -/
def Rounded (f g : ℕ → ℝ) : Prop := ∀ n, |f n - g n| ≤ 1

variable {f g : ℕ → ℝ} {C C' a b c a' b' c' : ℝ}

theorem monomial_pos (a b c : ℝ) (n : ℕ) : 0 < monomial a b c n := exp_pos _

theorem monomial_zero (n : ℕ) : monomial 0 0 0 n = 1 := by simp [monomial]

theorem monomial_add (n : ℕ) : monomial (a + a') (b + b') (c + c') n = monomial a b c n * monomial a' b' c' n := by
  simp only [monomial, ← exp_add]; congr 1; ring

theorem monomial_mul (r : ℝ) (n : ℕ) : monomial (a * r) (b * r) (c * r) n = monomial a b c n ^ r := by
  simp only [monomial, ← exp_mul]; congr 1; ring

theorem monomial_neg (n : ℕ) : monomial (-a) (-b) (-c) n = (monomial a b c n)⁻¹ := by
  simp only [monomial, ← exp_neg]; congr 1; ring

private theorem log₁ : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private theorem log₂ : Tendsto (fun n : ℕ => log (log n)) atTop atTop := tendsto_log_atTop.comp log₁

private theorem log_div_self' (h : Tendsto f atTop atTop) : Tendsto (fun n => log (f n) / f n) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h

private theorem ratio (h : Tendsto f atTop atTop) (a b c : ℝ) :
    Tendsto (fun n => (a * f n + b * log (f n) + c * log (log (f n))) / f n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n => log (f n)) atTop atTop := tendsto_log_atTop.comp h
  have := (((log_div_self' h).const_mul b).const_add a).add (((log_div_self' hl).mul (log_div_self' h)).const_mul c)
  simp only [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.eventually_ne_atTop 0, hl.eventually_ne_atTop 0] with n h₁ h₂
  field_simp

private theorem top_of_ratio (h : Tendsto f atTop atTop) (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun n => a * f n + b * log (f n) + c * log (log (f n))) atTop atTop :=
  ((ratio h a b c).pos_mul_atTop ha h).congr' ((h.eventually_ne_atTop 0).mono fun _ hn => div_mul_cancel₀ _ hn)

theorem Below.tendsto (h : Below a b c a' b' c') :
    Tendsto (fun n => monomial a' b' c' n / monomial a b c n) atTop atTop := by
  simp only [monomial, ← exp_sub]
  refine tendsto_exp_atTop.comp ?_
  rcases h with h | ⟨h₁, h⟩ | ⟨h₁, h₂, h⟩
  · exact (top_of_ratio log₁ (sub_pos.2 h) (b' - b) (c' - c)).congr fun n => by ring
  · refine tendsto_atTop_mono (fun n => ?_) (top_of_ratio log₂ (sub_pos.2 h) (c' - c) 0)
    linarith [mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg n)]
  · refine tendsto_atTop_mono' _ ?_ ((tendsto_log_atTop.comp log₂).const_mul_atTop (sub_pos.2 h))
    filter_upwards [log₂.eventually_ge_atTop 0] with n hn
    simp only [Function.comp_apply]
    linarith [mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg n), mul_le_mul_of_nonneg_right h₂ hn]

namespace Leading

theorem cast (h : Leading f C a b c) (hC : C = C') (ha : a = a') (hb : b = b') (hc : c = c') :
    Leading f C' a' b' c' := by subst hC ha hb hc; exact h

theorem of_eq (h : ∀ n, f n = g n) (hg : Leading g C a b c) : Leading f C a b c := funext h ▸ hg

theorem iff_tendsto : Leading f C 0 0 0 ↔ Tendsto f atTop (𝓝 C) := by simp only [Leading, monomial_zero, div_one]

theorem const (C : ℝ) : Leading (fun _ => C) C 0 0 0 := iff_tendsto.2 tendsto_const_nhds

private theorem of_ratio (hg : Tendsto g atTop atTop) (hm : ∀ n, monomial a b c n = exp (log (g n)))
    (h : Tendsto (fun n => f n / g n) atTop (𝓝 C)) : Leading f C a b c :=
  h.congr' ((hg.eventually_gt_atTop 0).mono fun n hn => by simp only [hm, exp_log hn])

theorem self : Leading (fun n => n) 1 1 0 0 :=
  of_ratio tendsto_natCast_atTop_atTop (by simp [monomial]) (by simpa using ratio tendsto_natCast_atTop_atTop 1 0 0)

theorem add (hf : Leading f C a b c) (hg : Leading g C' a b c) : Leading (fun n => f n + g n) (C + C') a b c :=
  (Tendsto.add hf hg).congr fun _ => (add_div ..).symm

theorem neg (hf : Leading f C a b c) : Leading (fun n => -f n) (-C) a b c :=
  (Tendsto.neg hf).congr fun _ => (neg_div ..).symm

protected theorem abs (hf : Leading f C a b c) : Leading (fun n => |f n|) |C| a b c :=
  (Tendsto.abs hf).congr fun n => by rw [abs_div, abs_of_pos (monomial_pos ..)]

protected theorem max (hf : Leading f C a b c) (hg : Leading g C' a b c) :
    Leading (fun n => max (f n) (g n)) (max C C') a b c :=
  (Tendsto.max hf hg).congr fun _ => max_div_div_right (monomial_pos ..).le ..

theorem mul (hf : Leading f C a b c) (hg : Leading g C' a' b' c') :
    Leading (fun n => f n * g n) (C * C') (a + a') (b + b') (c + c') :=
  (Tendsto.mul hf hg).congr fun n => by rw [monomial_add, mul_div_mul_comm]

theorem inv (hf : Leading f C a b c) (hC : C ≠ 0) : Leading (fun n => (f n)⁻¹) C⁻¹ (-a) (-b) (-c) :=
  (Tendsto.inv₀ hf hC).congr fun n => by rw [monomial_neg, inv_div, inv_div_inv]

theorem pow (hf : Leading f C a b c) (k : ℕ) : Leading (fun n => f n ^ k) (C ^ k) (a * k) (b * k) (c * k) :=
  (Tendsto.pow hf k).congr fun n => by rw [monomial_mul, rpow_natCast, div_pow]

theorem positive (hf : Leading f C a b c) (hC : 0 < C) : Positive f :=
  (Tendsto.eventually hf (lt_mem_nhds hC)).mono fun _ h => (div_pos_iff_of_pos_right (monomial_pos ..)).1 h

theorem ne_zero (hf : Leading f C a b c) (hC : C ≠ 0) : ∀ᶠ n in atTop, f n ≠ 0 :=
  Eventually.mono (hf.abs.positive (abs_pos.2 hC)) fun _ => abs_pos.1

protected theorem rpow (hf : Leading f C a b c) (hC : 0 < C) (r : ℝ) :
    Leading (fun n => f n ^ r) (C ^ r) (a * r) (b * r) (c * r) := by
  rw [rpow_def_of_pos hC]
  refine ((Tendsto.log hf hC.ne').mul_const r).rexp.congr' (Eventually.mono (hf.positive hC) fun n hn => ?_)
  beta_reduce
  rw [← rpow_def_of_pos (div_pos hn (monomial_pos ..)), monomial_mul, div_rpow hn.le (monomial_pos ..).le]

theorem of_below (hf : Leading f C a b c) (h : Below a b c a' b' c') : Leading f 0 a' b' c' := by
  have := Tendsto.div_atTop hf h.tendsto
  exact this.congr fun n => div_div_div_cancel_right₀ (monomial_pos ..).ne' ..

/-- Passing to a monomial that is not known to be strictly larger. -/
theorem weaken (hf : Leading f C a b c) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    Leading f (if a = a' ∧ b = b' ∧ c = c' then C else 0) a' b' c' := by
  split_ifs with h
  · exact hf.cast rfl h.1 h.2.1 h.2.2
  · exact hf.of_below <| ha.lt_or_eq.elim .first fun h₁ => hb.lt_or_eq.elim (.second ha) fun h₂ =>
      .third ha hb (hc.lt_of_ne fun h₃ => h ⟨h₁, h₂, h₃⟩)

theorem add_incomparable (hf : Leading f C a b c) (hg : Leading g C' a' b' c') :
    ∃ K, Leading (fun n => f n + g n) K (max a a') (max b b') (max c c') :=
  ⟨_, (hf.weaken (le_max_left ..) (le_max_left ..) (le_max_left ..)).add
    (hg.weaken (le_max_right ..) (le_max_right ..) (le_max_right ..))⟩

theorem max_incomparable (hf : Leading f C a b c) (hg : Leading g C' a' b' c') :
    ∃ K, Leading (fun n => max (f n) (g n)) K (max a a') (max b b') (max c c') :=
  ⟨_, (hf.weaken (le_max_left ..) (le_max_left ..) (le_max_left ..)).max
    (hg.weaken (le_max_right ..) (le_max_right ..) (le_max_right ..))⟩

theorem add_of_pos (hf : Leading f C a b c) (hg : Leading g C' a' b c) (hC : 0 < C) (hC' : 0 < C') :
    ∃ K, Leading (fun n => f n + g n) (exp K) (max a a') b c := by
  rcases lt_trichotomy a a' with h | rfl | h
  · exact ⟨log C', by simpa [exp_log hC', h.le] using (hf.of_below (.first h)).add hg⟩
  · exact ⟨log (C + C'), by simpa [exp_log (add_pos hC hC')] using hf.add hg⟩
  · exact ⟨log C, by simpa [exp_log hC, h.le] using hf.add (hg.of_below (.first h))⟩

theorem max_of_neg (hf : Leading f C a b c) (hg : Leading g C' a' b' c') (h : Below a b c a' b' c') (hC : C' < 0) :
    Leading (fun n => max (f n) (g n)) C a b c :=
  Tendsto.congr' (Eventually.mono (((hf.of_below h).add hg.neg).positive (by linarith)) fun n hn => by
    simp only [max_eq_left (by linarith : g n ≤ f n)]) hf

theorem max_symm (h : Leading (fun n => max (f n) (g n)) C a b c) : Leading (fun n => max (g n) (f n)) C a b c :=
  of_eq (fun _ => max_comm ..) h

theorem squeeze_zero (h : AbsAtMost f g) (hg : Leading g 0 a b c) : Leading f 0 a b c :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (neg_zero (G := ℝ) ▸ hg.neg) hg
    (Eventually.mono h fun _ h => div_le_div_of_nonneg_right (abs_le.1 h).1 (monomial_pos ..).le)
    (Eventually.mono h fun _ h => div_le_div_of_nonneg_right (abs_le.1 h).2 (monomial_pos ..).le)

/-- A function that is only known to be bounded by `g` is `o(g · √(log log n))`. -/
theorem squeeze (h : AbsAtMost f g) (hg : Leading g C a b c) : Leading f 0 a b (c + 1 / 2) :=
  squeeze_zero h (hg.of_below (.third le_rfl le_rfl (by linarith)))

theorem rpow_zero (hf : Leading f 0 a b c) {r : ℝ} (hr : 0 < r) : Leading (fun n => f n ^ r) 0 (a * r) (b * r) (c * r) := by
  refine LinearOrderedAddCommGroup.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [LinearOrderedAddCommGroup.tendsto_nhds.1 hf _ (rpow_pos_of_pos hε r⁻¹)] with n hn
  have hm := monomial_pos a b c n
  rw [sub_zero, abs_div, abs_of_pos (monomial_pos ..)] at hn ⊢
  rw [lt_rpow_inv_iff_of_pos (by positivity) hε.le hr, div_rpow (abs_nonneg _) hm.le, ← monomial_mul] at hn
  exact (div_le_div_of_nonneg_right (abs_rpow_le_abs_rpow ..) (monomial_pos ..).le).trans_lt hn

theorem rounding_error (h : Rounded f g) : Leading (fun n => f n - g n) 0 0 0 (0 + 1 / 2) :=
  squeeze (Eventually.of_forall h) (const 1)

theorem of_error (h : Leading (fun n => f n - g n + g n) C a b c) : Leading f C a b c := by simpa using h

theorem of_div (h : Tendsto (fun n => f n / g n) atTop (𝓝 0)) (hg : Leading g C a b c) (hC : C ≠ 0) :
    Leading f 0 a b c :=
  (zero_mul C ▸ h.mul hg).congr' ((hg.ne_zero hC).mono fun _ hn => div_mul_div_cancel₀ hn)

theorem tendsto (hf : Leading f C 0 0 0) (h : C = C') : Tendsto f atTop (𝓝 C') := h ▸ iff_tendsto.1 hf

theorem tendsto_top (hf : Leading f C a b c) (hC : 0 < C) (h : Below 0 0 0 a b c) : Tendsto f atTop atTop :=
  (Tendsto.pos_mul_atTop hC hf h.tendsto).congr fun n => by
    rw [monomial_zero, div_one, div_mul_cancel₀ _ (monomial_pos ..).ne']

private theorem log_ratio (hf : Leading f C a b c) (hC : C ≠ 0) (hg : Tendsto g atTop atTop)
    (h : Tendsto (fun n => log (monomial a b c n) / g n) atTop (𝓝 C')) :
    Tendsto (fun n => log (f n) / g n) atTop (𝓝 C') :=
  (zero_add C' ▸ ((Tendsto.log hf hC).div_atTop hg).add h).congr' <| (hf.ne_zero hC).mono fun n hn => by
    simp only [← add_div, log_div hn (monomial_pos a b c n).ne', sub_add_cancel]

theorem log_of_power (hf : Leading f C a b c) (hC : C ≠ 0) : Leading (fun n => log (f n)) a 0 1 0 :=
  of_ratio log₁ (by simp [monomial]) (hf.log_ratio hC log₁ (by simpa [monomial] using ratio log₁ a b c))

theorem log_of_polylog (hf : Leading f C 0 b c) (hC : C ≠ 0) : Leading (fun n => log (f n)) b 0 0 1 :=
  of_ratio log₂ (by simp [monomial]) (hf.log_ratio hC log₂ (by simpa [monomial] using ratio log₂ b c 0))

theorem log_of_const (hf : Leading f C 0 0 0) (hC : C ≠ 0) : Leading (fun n => log (f n)) (log C) 0 0 0 :=
  iff_tendsto.2 ((iff_tendsto.1 hf).log hC)

theorem log_one_add (hf : Leading f C a b c) (h : Below a b c 0 0 0) : Leading (fun n => log (1 + f n)) C a b c := by
  have h₁ := (const 1).add (hf.of_below h)
  have h₂ : Leading (fun n => f n * (1 + f n)⁻¹) C a b c := by simpa using hf.mul (h₁.inv (by norm_num))
  have hp := h₁.positive (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ hf ?_ ?_ <;>
    refine Eventually.mono hp fun n hn => div_le_div_of_nonneg_right ?_ (monomial_pos ..).le
  · refine le_trans (le_of_eq ?_) (one_sub_inv_le_log_of_pos hn)
    have : 1 + f n ≠ 0 := hn.ne'
    beta_reduce
    field_simp
    ring
  · simpa using log_le_sub_one_of_pos hn

theorem log_near_one (f : ℕ → ℝ) (hf : Leading (fun n => f n - 1) C a b c) (h : Below a b c 0 0 0) :
    Leading (fun n => log (f n)) C a b c := by simpa using hf.log_one_add h

theorem to_zero (hf : Leading f C a b c) : Leading f 0 a b (c + 1 / 2) := hf.of_below (.third le_rfl le_rfl (by linarith))

end Leading

end Shared.Growth
