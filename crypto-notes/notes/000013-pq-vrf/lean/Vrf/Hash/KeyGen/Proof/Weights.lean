import Common.Tools.Given
import Common.Tools.Mean
/-! # The weight of the true candidate -/
noncomputable section
namespace Vrf.Hash.KeyGen
open Classical Common
open scoped ENNReal
variable {C O : Type}

/-- Minus the logarithm. -/
def nl (x : ℝ≥0∞) : ℝ≥0∞ := if x = 0 then ⊤ else .ofReal (-Real.log x.toReal)
theorem real_step {a b p z l d : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : z + l = 1) (hd : d ≤ 1 / 2) (hp : 1 - d ≤ p) (d0 : 0 ≤ d)
    (z0 : 0 ≤ z) (e : z * b = a * p) : l + -Real.log b ≤ -Real.log a + 2 * d := by
  have p0 : 0 < p := by linarith
  have z1 : 0 < z := z0.lt_of_ne fun h => by rw [← h] at e; nlinarith [mul_pos ha p0]
  have := congrArg Real.log e
  rw [Real.log_mul z1.ne' hb.ne', Real.log_mul ha.ne' p0.ne'] at this
  have h1 := Real.log_le_sub_one_of_pos z1
  have h2 := Real.one_sub_inv_le_log_of_pos p0
  have h3 : p⁻¹ ≤ 1 + 2 * d := by rw [inv_le_iff_one_le_mul₀ p0]; nlinarith
  linarith
theorem weight_step (w : PMF C) (sim : C → PMF O) (y : O) (t : C) {δ : ℝ≥0∞} (hδ : δ ≤ 1 / 2)
    (h : mean (sim t) (fun o => ind (o ≠ y)) ≤ δ) :
    mean w (fun c => mean (sim c) fun o => ind (o ≠ y)) +
      nl ((given (w.bind fun c => (sim c).map (c, ·)) (·.2 = y)).map (·.1) t) ≤ nl (w t) + 2 * δ := by
  by_cases a0 : w t = 0
  · simp [nl, a0]
  set J := w.bind fun c => (sim c).map (c, ·)
  set b := (given J (·.2 = y)).map (·.1) t
  set l := mean w fun c => mean (sim c) fun o => ind (o ≠ y)
  set z := mean J fun r => ind (r.2 = y)
  set p := mean (sim t) fun o => ind (o = y)
  have hz : z + l = 1 := by rw [← mean_ind_add_not J (·.2 = y)]; simp [J, l, z]
  have hp : p + mean (sim t) (fun o => ind (o ≠ y)) = 1 := mean_ind_add_not ..
  have e : z * b = w t * p := by
    have := mul_mean_given J (·.2 = y) fun r => ind (r.1 = t)
    rw [← mean_ind, ← mean_map _ Prod.fst fun c => ind (c = t), mean_ind_eq] at this
    rw [this, ← mean_ind_eq w t, ← mean_mul_const]
    simp only [J, mean_bind, mean_map]
    refine mean_congr _ fun c _ => ?_
    by_cases k : c = t
    · subst k; simp [p, ind]
    · simp [ind_neg k]
  have δt : δ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hδ
  have zt : z ≠ ⊤ := mean_ind_ne_top _ _
  have pt : p ≠ ⊤ := mean_ind_ne_top _ _
  have lt : l ≠ ⊤ := mean_ne_top _ fun _ => mean_ind_le_one ..
  have d2 : δ.toReal ≤ 1 / 2 := by simpa using ENNReal.toReal_mono (by simp) hδ
  have p1 : 1 - δ.toReal ≤ p.toReal := by
    have := toReal_le_add pt δt (hp.ge.trans (add_le_add_right h _)); simp at this; linarith
  have a1 := ENNReal.toReal_pos a0 (w.apply_ne_top t)
  have e' : z.toReal * b.toReal = (w t).toReal * p.toReal := by rw [← ENNReal.toReal_mul, e, ENNReal.toReal_mul]
  have b1 : 0 < b.toReal := ENNReal.toReal_nonneg.lt_of_ne fun k => by rw [← k] at e'; nlinarith [mul_pos a1 (show 0 < p.toReal by linarith)]
  have b0 : b ≠ 0 := fun k => by simp [k] at b1
  have := real_step a1 b1 (by rw [← ENNReal.toReal_add zt lt, hz]; rfl) d2 p1 ENNReal.toReal_nonneg ENNReal.toReal_nonneg e'
  have n (u : ℝ≥0∞) (h : u ≤ 1) : 0 ≤ -Real.log u.toReal :=
    neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg (by simpa using ENNReal.toReal_mono (by simp) h))
  rw [nl, nl, if_neg a0, if_neg b0, ← ENNReal.ofReal_toReal lt, ← ENNReal.ofReal_toReal δt,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (n _ (PMF.coe_le_one ..)), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (n _ (PMF.coe_le_one ..)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal this
theorem nl_uniform (s : Finset C) (hs : s.Nonempty) {t : C} (ht : t ∈ s) {σ : ℕ} (h : s.card ≤ 2 ^ σ) :
    nl (PMF.uniformOfFinset s hs t) ≤ .ofReal (σ * Real.log 2) := by
  rw [PMF.uniformOfFinset_apply_of_mem hs ht, nl, if_neg (by simp)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv, neg_neg, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast hs.card_pos) (by exact_mod_cast h)
end Vrf.Hash.KeyGen
