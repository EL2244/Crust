import Vrf.Lattice.Proof.Walk.Ends
/-! # The chance that the walk survives, and the law of its end given that -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Vrf.Core Vrf.Streams Streams Finset
open scoped ENNReal
variable {P : Params}

variable (P) in
/-- The chance that a coefficient is kept, and its mean. -/
def damp (a : ℤ) : ℝ := if Even a then 1 else P.μ⁻¹
variable (P) in
def kept : ℝ := evenShare P + (1 - evenShare P) / P.μ
theorem μ_pos : 0 < P.μ := one_pos.trans_le one_le_μ
theorem damp_pos (a : ℤ) : 0 < damp P a := by have := μ_pos (P := P); unfold damp; split_ifs <;> positivity
theorem kept_pos (h : Fits P) : 0 < kept P := by
  have := half_le h
  have := div_nonneg (sub_nonneg.2 (share_le (P := P))) (μ_pos (P := P)).le
  rw [kept]; linarith
theorem kept_le : kept P ≤ 1 := by
  have := div_le_self (sub_nonneg.2 (share_le (P := P))) (one_le_μ (P := P))
  rw [kept]; linarith

theorem mean_damp (a : ℤ) (c : ℝ≥0∞) :
    mean (chanceOf P.μ⁻¹) (fun k => if Even a ∨ k = true then c else 0) = .ofReal (damp P a) * c := by
  by_cases e : Even a
  · simp [e, damp]
  · rw [mean_chanceOf, chanceOf_true (inv_le_one_of_one_le₀ one_le_μ)]; simp [e, damp]
theorem mean_wide (h : Fits P) : mean (wide P) (fun a => .ofReal (damp P a)) = .ofReal (kept P) := by
  have m := μ_pos (P := P)
  have e := half_le h
  have l := share_le (P := P)
  have o : (wide P).toOuterMeasure {a | ¬ Even a} = .ofReal (1 - evenShare P) := by
    rw [evenShare, mass, ← toReal_event_compl, ENNReal.ofReal_toReal (event_ne_top _ _)]; rfl
  rw [mean_congr (g' := fun a => ind (Even a) + .ofReal P.μ⁻¹ * ind (¬ Even a)) _ fun a _ => by
      by_cases e : Even a <;> simp [e, damp, ind], mean_add, mean_mul, mean_ind, mean_ind, share_eq, o,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by linarith) (mul_nonneg (by positivity) (by linarith)), kept,
    div_eq_inv_mul]
theorem damped_apply (h : Fits P) (a : ℤ) : damped P a = wide P a * .ofReal (damp P a / kept P) := by
  have k := kept_pos h
  have w (φ : ℤ → ℝ≥0∞) : mean (both (wide P) (chanceOf P.μ⁻¹)) (fun x => if Even x.1 ∨ x.2 = true then φ x.1 else 0) =
      mean (wide P) fun b => .ofReal (damp P b) * φ b := by
    simp only [Streams.both, mean_bind, mean_map, mean_damp]
  have t : (both (wide P) (chanceOf P.μ⁻¹)).toOuterMeasure {x | Even x.1 ∨ x.2 = true} = .ofReal (kept P) := by
    rw [← mean_ind, ← mean_wide h]
    exact (mean_congr _ fun x _ => by rw [ind]; congr).trans ((w fun _ => 1).trans (by simp only [mul_one]))
  have g := mul_mean_given (both (wide P) (chanceOf P.μ⁻¹)) (fun x => Even x.1 ∨ x.2 = true) fun x => ind (x.1 = a)
  replace g := g.trans ((mean_congr _ fun x _ => by congr).trans (w fun b => ind (b = a)))
  rw [t, mean_congr (g' := fun b => .ofReal (damp P a) * ind (b = a)) (wide P) fun b _ => by
    by_cases e : b = a <;> simp [e, ind], mean_mul, mean_ind_eq] at g
  rw [← mean_ind_eq, damped, mean_map, ENNReal.ofReal_div_of_pos k, ← mul_div_assoc, mul_comm, ← g,
    mul_comm, ENNReal.mul_div_cancel_right (by simpa using k) ENNReal.ofReal_ne_top]

variable (P) in
def lives : ℝ := (kept P / (2 * evenShare P)) ^ P.T
theorem lives_pos (h : Fits P) : 0 < lives P := by
  have := kept_pos h
  have := half_le h
  rw [lives]; positivity
theorem lives_le (h : Fits P) : lives P ≤ 1 := by
  have := kept_pos h
  have := half_le h
  exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith [kept_le (P := P)]) (by positivity))
theorem prod_damp (c : Fin P.T → ℤ) : ∏ j, damp P (c j) = (P.μ ^ #{j | Odd (c j)})⁻¹ := by
  simp only [damp, ← Int.not_odd_iff_even, ite_not, prod_ite, prod_const, one_pow, mul_one, inv_pow]
theorem ends_lives (h : Fits P) (y : State P) : ends P (some y) = .ofReal (lives P) * survivor P y := by
  have := kept_pos h
  have := half_le h
  have := μ_pos (P := P)
  have l := lives_pos h
  rw [ends_some h, show survivor P = withLaw P (damped P) from rfl, withLaw_apply, withLaw_apply]
  simp only [damped_apply h, prod_mul_distrib]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (div_pos (damp_pos _) ‹_›).le, prod_div_distrib, prod_damp, prod_const,
    card_univ, Fintype.card_fin, mul_right_comm, ← mul_assoc, mul_left_comm, ← ENNReal.ofReal_mul l.le, keep, lives]
  congr 3
  rw [div_pow]; field_simp
theorem ends_split (h : Fits P) :
    ends P = (do let keep ← chanceOf (lives P); let y ← survivor P; pure (if keep then some y else none)) :=
  Math.Edges.option_ext fun y => by
    rw [ends_lives h, ← mean_ind_eq (_ >>= _), mean_bind', mean_chanceOf, chanceOf_true (lives_le h), ← mean_ind_eq]
    simp [ind_neg]
theorem some_share (h : Fits P) : (ends P).toOuterMeasure {e | e.isSome} = .ofReal (lives P) := by
  rw [← mean_ind, ends_split h, mean_bind', mean_chanceOf, chanceOf_true (lives_le h)]
  simp [ind]
theorem survival_eq (h : Fits P) : survival P = lives P := by
  rw [survival, mass, some_share h, ENNReal.toReal_ofReal (lives_pos h).le]


theorem share_near (h : Fits P) (w : 4 * P.κ ≤ P.var) :
    evenShare P ≤ (1 + 2.01 * TableGauss.ripple (P.var / P.κ / 4)) / 2 := by
  have k : (0 : ℝ) < P.κ := by exact_mod_cast h.κ
  have v : (4 : ℝ) ≤ P.var / P.κ := by rw [le_div_iff₀ k]; exact_mod_cast w
  have c := (TableGauss.classes √(P.var / P.κ) 2 (by norm_num) (Real.le_sqrt_of_sq_le (by norm_num [v]))).1 0
  rw [div_pow, Real.sq_sqrt (by linarith)] at c
  have r := TableGauss.ripple_pos (P.var / P.κ / 4)
  have : ENNReal.ofReal (evenShare P) ≤ .ofReal ((1 + 2.01 * TableGauss.ripple (P.var / P.κ / 4)) / 2) := by
    rw [← share_eq, even_eq, ← mean_ind]
    refine ((mean_congr _ fun a _ => by rw [ind]; congr).trans_le c).trans_eq ?_
    norm_num
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

theorem survives : Survives := fun P h => by
  have e := half_le h
  have l := share_le (P := P)
  have k := kept_pos h
  have m : 0 < P.μ⁻¹ := inv_pos.2 μ_pos
  have m1 : P.μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_μ
  refine ⟨e, survival_eq h, ?_, fun w => ?_⟩ <;> rw [survival_eq h, lives]
  · refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_iff₀ (by positivity), kept, div_eq_mul_inv]; nlinarith
  · have n := share_near h w
    have k0 : (0 : ℝ) < P.κ := by exact_mod_cast h.κ
    have v : (4 : ℝ) ≤ P.var / P.κ := by rw [le_div_iff₀ k0]; exact_mod_cast w
    have r := TableGauss.ripple_pos (P.var / P.κ / 4)
    have r1 := TableGauss.ripple_small (ν := P.var / P.κ / 4) (by linarith)
    generalize TableGauss.ripple _ = r' at *
    calc _ ≤ (1 + -(5 * r')) ^ P.T * ((1 + P.μ⁻¹) / 2) ^ P.T := by
          gcongr
          exact le_of_eq_of_le (by ring) (one_add_mul_le_pow (by linarith) _)
      _ ≤ _ := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) ?_ _
          rw [le_div_iff₀ (by positivity), kept, div_eq_mul_inv _ P.μ]
          have a : (2 * evenShare P - 1) * P.μ⁻¹ ≤ 2.01 * r' := by nlinarith
          have b : r' / 2 ≤ r' * evenShare P := by nlinarith
          have c : 0 ≤ r' * evenShare P * P.μ⁻¹ := by positivity
          nlinarith

theorem survival_between (h : Fits P) (w : 4 * P.κ ≤ P.var) (v : 1.4 ≤ (P.var : ℝ) / P.κ / 4) (T : P.T ≤ 256) {lo hi : ℝ}
    (l : lo ≤ (1 - 1 / 2 ^ 20) * ((1 + P.μ⁻¹) / 2) ^ P.T) (u : ((1 + P.μ⁻¹) / 2) ^ P.T ≤ hi) :
    lo ≤ survival P ∧ survival P ≤ hi := by
  obtain ⟨-, -, a, b⟩ := survives P h
  refine ⟨l.trans (le_trans ?_ (b w)), a.trans u⟩
  have r := TableGauss.ripple_le (ν := P.var / P.κ / 4) (k := 32) (by linarith) (by push_cast; linarith)
  have r0 := TableGauss.ripple_pos (P.var / P.κ / 4)
  have t : (P.T : ℝ) ≤ 256 := by exact_mod_cast T
  have := inv_pos.2 (μ_pos (P := P))
  gcongr
  nlinarith

theorem survival_sets : Survival := by
  obtain ⟨a, b, c, d⟩ := fits_sets
  refine ⟨survival_between a ?_ ?_ ?_ ?_ ?_, survival_between b ?_ ?_ ?_ ?_ ?_, survival_between c ?_ ?_ ?_ ?_ ?_,
    survival_between d ?_ ?_ ?_ ?_ ?_⟩ <;> norm_num [cat1, cat3, cat5, tight, Params.μ]
end Vrf.Lattice.Walk
