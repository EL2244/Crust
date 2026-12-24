import Vrf.Lattice.Proof.Rate.Plan
import Vrf.Lattice.Proof.Walk.Survive
import Vrf.Math.Numeric.Reads
/-! # Means inside a bound as finite sums, and the binomial tail -/
noncomputable section
namespace Vrf.Lattice.Rate
open Classical Common Vrf.Core Vrf.Math Finset Real
variable {p : PMF ℤ} {w : ℤ → ℝ} {K c : ℝ}

/-- The sum over the integers of size at most C. -/
def band (C : ℕ) (f : ℤ → ℝ) : ℝ := ∑ a ∈ Icc (-C : ℤ) C, f a
/-- The Gaussian weight. -/
def bell (c : ℝ) (a : ℤ) : ℝ := exp (-(c * a ^ 2))
theorem hasSum_band (C : ℕ) (f : ℤ → ℝ) : HasSum (fun a : ℤ => if |a| ≤ C then f a else 0) (band C f) := by
  have : band C f = ∑ a ∈ Icc (-C : ℤ) C, if |a| ≤ C then f a else 0 :=
    sum_congr rfl fun a h => (if_pos (abs_le.2 (mem_Icc.1 h))).symm
  rw [this]
  exact hasSum_sum_of_ne_finset_zero fun a h => if_neg fun e => h (mem_Icc.2 (abs_le.1 e))
theorem mass_eq {α : Type} (q : PMF α) (E : α → Prop) : mass q {a | E a} = ex q fun a => I (E a) := by
  rw [ex_eq_mean q fun _ => I_nonneg _, mass, ← mean_ind]
  congr 2; funext a; by_cases h : E a <;> simp [h, I_def, ind]
theorem mass_band (h : ∀ a, (p a).toReal = K * w a) (C : ℕ) : mass p {a | |a| ≤ C} = K * band C w := by
  rw [mass_eq, ex, ← (hasSum_band C w).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fun a => by rw [h, I_def]; split_ifs <;> simp
theorem band_pos (hw : ∀ a, 0 < w a) (C : ℕ) : 0 < band C w := sum_pos (fun a _ => hw a) ⟨0, by simp⟩
theorem ex_given (hK : 0 < K) (hw : ∀ a, 0 < w a) (h : ∀ a, (p a).toReal = K * w a) (C : ℕ) (f : ℤ → ℝ) :
    ex (given p (|·| ≤ C)) f = band C (fun a => w a * f a) / band C w := by
  have m := mass_band h C
  have b := band_pos hw C
  have n : p.toOuterMeasure {a | |a| ≤ C} ≠ 0 := fun e => by
    rw [mass, e] at m; exact (mul_pos hK b).ne (by simpa using m)
  rw [ex, ← (hasSum_band C fun a => w a * f a).tsum_eq, ← tsum_div_const]
  refine tsum_congr fun a => ?_
  rw [given_apply n]
  split_ifs
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, h]; change _ * (mass _ _)⁻¹ * _ = _; rw [m]; field_simp
  · simp
/-- The chance of the bound, with the weights beyond D bounded by the Gaussian ones. -/
theorem le_mass (hK : 0 < K) (hw : ∀ a, 0 < w a) (h : ∀ a, (p a).toReal = K * w a) (hc : 0 < c) (hb : ∀ a, w a ≤ bell c a) (C D : ℕ) :
    band C w / (band D w + (Numeric.tail c 0 + Numeric.tail c 1 - band D (bell c))) ≤ mass p {a | |a| ≤ C} := by
  have g : HasSum (bell c) (Numeric.tail c 0 + Numeric.tail c 1) := by
    unfold bell; simpa using Numeric.hasSum_int hc 0
  have s := (hasSum_band D w).add (g.sub (hasSum_band D (bell c)))
  have one : 1 ≤ K * (band D w + (Numeric.tail c 0 + Numeric.tail c 1 - band D (bell c))) := by
    rw [← s.tsum_eq, ← tsum_mul_left]; refine (tsum_toReal p).ge.trans ?_
    refine Summable.tsum_le_tsum (fun a => ?_) (by simpa using (Bdd.const (1 : ℝ)).summable p) (s.summable.mul_left K)
    rw [h]; gcongr; split_ifs <;> simp [hb]
  have d := (mul_pos_iff_of_pos_left hK).1 (one_pos.trans_le one)
  rw [mass_band h, div_le_iff₀ d]
  nlinarith [band_pos hw C]

theorem gauss_bell {v : ℝ} (hv : 0 < v) : ∃ K, 0 < K ∧ ∀ a, ((gauss √v : PMF ℤ) a).toReal = K * bell (1 / (2 * v)) a := by
  have s : √v ≠ 0 := by positivity
  refine ⟨(Gauss.theta √v 0)⁻¹, inv_pos.2 (Gauss.theta_pos' s 0), fun a => ?_⟩
  rw [Gauss.gauss_apply_real s, Gauss.rho, sq_sqrt hv.le, bell, div_eq_inv_mul]
  congr 2; ring
variable (P : Params)
/-- The weights of c and z. -/
def cWeight (a : ℤ) : ℝ := bell (1 / (2 * (P.var / P.κ))) a * if a % 2 = 0 then 1 else (1 + 2⁻¹ ^ P.logμ)⁻¹
def zWeight : ℤ → ℝ := bell (1 / (2 * P.var))
variable {P}
theorem bell_pos (a : ℤ) : 0 < bell c a := exp_pos _
theorem cWeight_pos (a : ℤ) : 0 < cWeight P a := mul_pos (bell_pos a) (by split_ifs <;> positivity)
theorem damped_weight (h : Walk.Fits P) : ∃ K, 0 < K ∧ ∀ a, (Walk.damped P a).toReal = K * cWeight P a := by
  have v : (0 : ℝ) < P.var / P.κ := div_pos (by exact_mod_cast h.var) (by exact_mod_cast h.κ)
  obtain ⟨K, k, e⟩ := gauss_bell v
  have t := Walk.kept_pos h
  refine ⟨K / Walk.kept P, by positivity, fun a => ?_⟩
  rw [Walk.damped_apply h, ENNReal.toReal_mul, Walk.wide, e, ENNReal.toReal_ofReal (div_pos (Walk.damp_pos a) t).le, cWeight,
    Walk.damp, Params.μ]
  simp only [Int.even_iff]; ring
theorem ex_cIn (h : Walk.Fits P) (f : ℤ → ℝ) : ex (cIn P) f = band 8 (fun a => cWeight P a * f a) / band 8 (cWeight P) :=
  let ⟨_, k, e⟩ := damped_weight h; ex_given k cWeight_pos e 8 f
theorem ex_zIn (h : Walk.Fits P) (f : ℤ → ℝ) : ex (zIn P) f = band P.Z (fun a => zWeight P a * f a) / band P.Z (zWeight P) :=
  let ⟨_, k, e⟩ := gauss_bell (v := P.var) (by exact_mod_cast h.var); ex_given k bell_pos e P.Z f
theorem le_cMeets (h : Walk.Fits P) {b : ℝ} (D : ℕ) (hb : let c : ℝ := 1 / (2 * (P.var / P.κ))
    b ≤ (band 8 (cWeight P) / (band D (cWeight P) + (Numeric.tail c 0 + Numeric.tail c 1 - band D (bell c)))) ^ P.T)
    (h0 : let c : ℝ := 1 / (2 * (P.var / P.κ))
      0 ≤ band 8 (cWeight P) / (band D (cWeight P) + (Numeric.tail c 0 + Numeric.tail c 1 - band D (bell c)))) : b ≤ cMeets P := by
  have v : (0 : ℝ) < P.var / P.κ := div_pos (by exact_mod_cast h.var) (by exact_mod_cast h.κ)
  obtain ⟨K, k, e⟩ := damped_weight h
  refine hb.trans (pow_le_pow_left₀ h0 (le_mass k cWeight_pos e (by positivity) (fun a => ?_) 8 D) _)
  refine mul_le_of_le_one_right (bell_pos a).le ?_
  split_ifs
  exacts [le_rfl, inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))]
theorem le_zMeets (h : Walk.Fits P) {b b₁ : ℝ} (h0 : 0 ≤ b₁) (hb : b ≤ b₁ ^ (256 * P.n0)) (h1 : let c : ℝ := 1 / (2 * P.var)
    b₁ ≤ band P.Z (bell c) / (Numeric.tail c 0 + Numeric.tail c 1)) : b ≤ zMeets P := by
  have v : (0 : ℝ) < P.var := by exact_mod_cast h.var
  obtain ⟨K, k, e⟩ := gauss_bell v
  refine hb.trans (pow_le_pow_left₀ h0 (h1.trans ?_) _)
  simpa using le_mass k bell_pos e (by positivity) (fun _ => le_rfl) P.Z 0

/-- More than H odd values among T independent ones. -/
theorem odd_tail (q : PMF ℤ) (T H : ℕ) {o e : ℝ} (ho : ex q (fun a => if a % 2 = 0 then 0 else 1) ≤ o)
    (he : ex q (fun a => if a % 2 = 0 then 1 else 0) ≤ e) :
    mass (each T fun _ => q) {c | H < oddCount c} ≤ ∑ k ∈ range (T + 1), T.choose k * if H < k then o ^ k * e ^ (T - k) else 0 := by
  let F (S : Finset (Fin T)) (j : Fin T) (a : ℤ) : ℝ := if j ∈ S then (if a % 2 = 0 then 0 else 1) else if a % 2 = 0 then 1 else 0
  have b (S j) : Bdd (F S j) := ⟨1, fun a => by simp only [F]; split_ifs <;> simp⟩
  have b' (S) : Bdd fun c : Fin T → ℤ => (if H < #S then 1 else 0) * ∏ j, F S j (c j) := (Bdd.const _).mul
    ⟨1, fun c => by
      rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => by simp only [F]; split_ifs <;> simp⟩
  have n (S j a) : 0 ≤ F S j a := by simp only [F]; split_ifs <;> simp
  have pt (c : Fin T → ℤ) : I (H < oddCount c) ≤ ∑ S ∈ powerset univ, (if H < #S then 1 else 0) * ∏ j, F S j (c j) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun S => (if H < #S then (1 : ℝ) else 0) * ∏ j, F S j (c j))
      (fun S _ => mul_nonneg (by split_ifs <;> simp) (prod_nonneg fun j _ => n S j _)) (mem_powerset.2 (subset_univ {j | Odd (c j)})))
    rw [prod_eq_one fun j _ => by simp only [F, mem_filter, mem_univ, true_and, Int.odd_iff]; split_ifs <;> first | rfl | omega, mul_one]
    rw [I_def, oddCount]; congr
  rw [mass_eq]
  refine (ex_mono _ (Bdd.ind _) (Bdd.sum _ b') fun c _ => pt c).trans ?_
  rw [ex_sum _ _ b']
  have := sum_powerset_apply_card (x := (univ : Finset (Fin T))) fun k => if H < k then o ^ k * e ^ (T - k) else 0
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← this]
  refine sum_le_sum fun S _ => ?_
  rw [ex_mul_left, ex_each_prod _ (b S)]
  split_ifs
  · rw [one_mul]
    calc _ ≤ ∏ j, if j ∈ S then o else e :=
          prod_le_prod₀ (fun j _ => ex_nonneg _ (n S j)) fun j _ => by by_cases m : j ∈ S <;> simp only [F, m, if_true, if_false, ho, he]
      _ = _ := by simp [prod_ite, filter_not, card_univ_diff]
  · simp
end Vrf.Lattice.Rate
