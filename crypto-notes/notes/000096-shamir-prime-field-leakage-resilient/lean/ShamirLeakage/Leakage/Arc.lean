import ShamirLeakage.Background.Weyl
import ShamirLeakage.Leakage.Sine

/-!
# No set correlates with a phase much better than an arc does (Lemma 9.8)

The correlation of a set of density `μ` with a phase is bounded through the mean of the cap `max (cos θ - cos (π μ)) 0`
at the values of the polynomial. Those values are spread evenly, so the mean is close to the integral. Where the paper
bounds the Fourier series of the cap by integrating by parts, we smooth it over a short interval.
-/

noncomputable section

namespace ShamirLeakage.Resilience

open Finset Polynomial Real

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {ε : ℝ} {P : (ZMod p)[X]}

section Smoothing

variable (h : Equidistributed p d ε) (hε : 0 ≤ ε) (pos : 1 ≤ P.natDegree) (deg : P.natDegree ≤ d)
include h hε pos deg

theorem norm_mean_comp_sub_le (φ : ZMod p → ℂ) :
    ‖𝔼 x ∼ unif (ZMod p), φ (P.eval x) - 𝔼 y ∼ unif (ZMod p), φ y‖ ≤ (∑ ξ, ‖fourier φ ξ‖) * ε := by
  have series : 𝔼 x ∼ unif (ZMod p), φ (P.eval x) =
      ∑ ξ, fourier φ ξ * 𝔼 x ∼ unif (ZMod p), e ((C ξ * P).eval x) := by
    simp only [← cex_const_mul, ← cex_sum, eval_mul, eval_C, fourier_inversion]
  have main : 𝔼 y ∼ unif (ZMod p), φ y = ∑ ξ, fourier φ ξ * if ξ = 0 then 1 else 0 := by simp [fourier_eq_mean]
  rw [series, main, ← sum_sub_distrib, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun ξ _ => ?_
  rw [← mul_sub, norm_mul]
  gcongr
  split_ifs with zero
  · simpa [zero] using hε
  · rw [sub_zero]
    exact h _ (by rwa [natDegree_C_mul zero]) (by rwa [natDegree_C_mul zero])

/-- A function that changes little under the shifts in a dense set `S` has nearly its usual mean at the values of a
polynomial. -/
theorem ex_comp_le {g : ZMod p → ℝ} (bounded : ∀ y, |g y| ≤ 1) {S : Finset (ZMod p)} {η : ℝ}
    (steady : ∀ x ∈ S, ∀ y, g y - η ≤ g (x + y)) :
    ((unif (ZMod p)).ex (fun x => g (P.eval x)) - η - (unif (ZMod p)).ex g) * (#S / p) ≤ ε := by
  set shifts := fun x => if x ∈ S then (1 : ℝ) else 0
  set smooth := fun y => (unif (ZMod p)).ex fun x => g (x + y) * shifts x
  have density : (unif (ZMod p)).ex shifts = #S / p := by rw [← Law.pr_eq, pr_unif_mem, ZMod.card]
  have same_mean : (unif (ZMod p)).ex smooth = (unif (ZMod p)).ex g * (#S / p) := by
    rw [Law.ex_comm, ← density, ← Law.ex_const_mul]
    exact Law.ex_congr _ fun x => by rw [Law.ex_mul_const, ex_unif_comp (law_add_left x) g]
  have above (y : ZMod p) : (g y - η) * (#S / p) ≤ smooth y := by
    rw [← density, ← Law.ex_const_mul]
    refine Law.ex_mono _ fun x => ?_
    simp only [shifts]
    split_ifs with mem
    exacts [by linarith [steady x mem y], by simp]
  have summable := sum_fourier_crossCorr_le_one (u := fun y => (g y : ℂ)) (v := fun x => (shifts x : ℂ))
    (by simpa using bounded) fun x => by simp only [shifts]; split_ifs <;> simp
  have convolution : crossCorr (fun y => (g y : ℂ)) (fun x => (shifts x : ℂ)) = fun y => (smooth y : ℂ) :=
    _root_.funext fun y => by simp only [crossCorr, Complex.conj_ofReal, ← Complex.ofReal_mul, cex_ofReal, smooth]
  have close := (norm_mean_comp_sub_le h hε pos deg _).trans (mul_le_of_le_one_left hε summable)
  simp only [convolution, cex_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at close
  have := (unif (ZMod p)).ex_mono fun x => above (P.eval x)
  rw [Law.ex_mul_const, Law.ex_sub, Law.ex_const] at this
  linarith [(abs_le.1 close).2]

end Smoothing

/-- The real part of `e y`, after a turn by the angle `θ`. -/
def turned (θ : ℝ) (y : ZMod p) : ℝ := (Complex.exp (θ * Complex.I) * e y).re

theorem turned_intCast (θ : ℝ) (j : ℤ) : turned θ (j : ZMod p) = cos (θ + j * (2 * π / p)) := by
  rw [turned, e, ZMod.stdAddChar_coe, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

theorem turned_sub_le (θ : ℝ) (j : ℕ) (y : ZMod p) : turned θ y - turned θ (j + y : ZMod p) ≤ j * (2 * π / p) := by
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective y
  have nonneg : 0 ≤ j * (2 * π / p) := by positivity
  rw [show (j + l : ZMod p) = (j + l : ℤ) by simp, turned_intCast, turned_intCast]
  exact (le_abs_self _).trans ((abs_cos_sub_cos_le _ _).trans (abs_le.2 (by push_cast; constructor <;> linarith)))

/-- The mean of the cap over the field is close to its integral. -/
theorem ex_cap_le (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π) :
    (unif (ZMod p)).ex (fun y => max (turned θ y - cos a) 0) ≤ (sin a - cos a * a) / π + 2 * π / p := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hδ : 0 < 2 * π / p := by positivity
  have around (g : ZMod p → ℝ) : ∑ y, g y = ∑ j ∈ range p, g (j : ℤ) :=
    sum_nbij' ZMod.val (↑) (by simp [ZMod.val_lt]) (by simp) (by simp)
      (fun j hj => ZMod.val_cast_of_lt (mem_range.1 hj)) (by simp)
  have slope : LipschitzWith 1 fun x => cos x - cos a := by simpa using lipschitzWith_cos.sub (.const (cos a))
  have riemann := riemann_sum_le (slope.max_const 0) θ hδ.le p
  rw [mul_div_cancel₀ _ hp.ne', integral_cap ha ha'] at riemann
  rw [ex_unif, around, ZMod.card, div_le_iff₀ hp]
  simp only [turned_intCast]
  exact le_of_mul_le_mul_left (riemann.trans_eq (by field_simp)) hδ

/-- The mean of the cap at the values of a polynomial is close to its integral. -/
theorem ex_cap_comp_le {B : ℕ} (hB : 2 ≤ B) (large : d * (B ^ 2) ^ 2 ^ d + B < p) (pos : 1 ≤ P.natDegree)
    (deg : P.natDegree ≤ d) (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ π) :
    (unif (ZMod p)).ex (fun x => max (turned θ (P.eval x) - cos a) 0) ≤ (sin a - cos a * a) / π + 18 / B := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have hB' : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  have short (j : ℕ) (hj : j * B ≤ p) : j * (2 * π / p) ≤ 8 / B := by
    have : (j : ℝ) * B ≤ p := by exact_mod_cast hj
    rw [← mul_div_assoc, div_le_div_iff₀ hp hB']
    nlinarith [pi_le_four, pi_pos]
  have smoothed := ex_comp_le (equidistributed (B := B ^ 2) (by positivity) (by omega : _ < p)) (by positivity) pos deg
    (g := fun y => max (turned θ y - cos a) 0 / 2) (S := (range (p / B + 1)).image fun j : ℕ => (j : ZMod p))
    (η := 8 / B / 2) (fun y => by
      have : turned θ y ≤ 1 := (Complex.re_le_norm _).trans (by simp)
      rw [abs_of_nonneg (by positivity), div_le_one two_pos]
      exact max_le (by linarith [neg_one_le_cos a]) zero_le_two)
    fun x hx y => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      have := (turned_sub_le θ j y).trans (short j (Nat.mul_le_of_le_div _ _ _ (Nat.le_of_lt_succ (mem_range.1 hj))))
      have : max (turned θ y - cos a) 0 ≤ max (turned θ (j + y : ZMod p) - cos a) 0 + 8 / B :=
        max_le (by linarith [le_max_left (turned θ (j + y : ZMod p) - cos a) 0]) (by positivity)
      linarith
  have dense : (B : ℝ)⁻¹ ≤ (p / B + 1 : ℕ) / p := by
    rw [le_div_iff₀ hp, inv_mul_le_iff₀ hB']
    exact_mod_cast (Nat.lt_mul_div_succ p (by omega : 0 < B)).le
  have distinct : Set.InjOn (fun j : ℕ => (j : ZMod p)) (range (p / B + 1)) :=
    (CharP.natCast_injOn_Iio _ p).mono fun j hj => (mem_range.1 hj).trans_le (Nat.div_lt_self (by omega) hB)
  rw [card_image_of_injOn distinct, card_range, Law.ex_div_const, Law.ex_div_const,
    ← le_div_iff₀ (by positivity)] at smoothed
  have error : ((B ^ 2 : ℕ) : ℝ)⁻¹ / ((p / B + 1 : ℕ) / p) ≤ 1 / B :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) dense).trans_eq (by push_cast; field_simp)
  have mesh := short 1 (by omega)
  rw [Nat.cast_one, one_mul] at mesh
  rw [show (18 / B : ℝ) = 8 / B + 8 / B + 2 * (1 / B) by ring]
  linarith [ex_cap_le (p := p) θ ha ha']

/-- If the cap has nearly its usual mean at the values of `g`, no set correlates with `e ∘ g` much better than an arc.
Turn the circle to make the correlation real. The cosine is at most the cap plus `cos (π μ)`. -/
theorem norm_mean_indicator_le {g : ZMod p → ZMod p} (cap : ∀ θ a, 0 ≤ a → a ≤ π →
      (unif (ZMod p)).ex (fun x => max (turned θ (g x) - cos a) 0) ≤ (sin a - cos a * a) / π + ε)
    (A : ZMod p → Prop) [DecidablePred A] :
    ‖𝔼 x ∼ unif (ZMod p), (if A x then 1 else 0) * e (g x)‖ ≤ sin (π * (unif (ZMod p)).pr A) / π + ε := by
  set μ := (unif (ZMod p)).pr A with hμ
  set c := 𝔼 x ∼ unif (ZMod p), (if A x then 1 else 0) * e (g x) with hc
  obtain ⟨u, unit, turn⟩ := c.exists_norm_eq_mul_self
  obtain ⟨θ, rfl⟩ := u.norm_eq_one_iff.1 unit
  calc ‖c‖ = (Complex.exp (θ * Complex.I) * c).re := congrArg Complex.re turn
    _ ≤ (unif (ZMod p)).ex fun x => max (turned θ (g x) - cos (π * μ)) 0 + cos (π * μ) * if A x then 1 else 0 := by
      rw [hc, ← cex_const_mul, re_cex]
      refine Law.ex_mono _ fun x => ?_
      split_ifs
      · rw [one_mul, mul_one, ← sub_le_iff_le_add]
        exact le_max_left _ _
      · simp
    _ ≤ (sin (π * μ) - cos (π * μ) * (π * μ)) / π + ε + cos (π * μ) * μ := by
      rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, add_le_add_iff_right]
      exact cap θ _ (mul_nonneg pi_nonneg (Law.pr_nonneg _ _)) (mul_le_of_le_one_right pi_nonneg (Law.pr_le_one _ _))
    _ = _ := by rw [sub_div, mul_left_comm _ π, mul_div_cancel_left₀ _ pi_ne_zero]; ring

/-- **Lemma 9.8,** with an error `1 / B` from Weyl's inequality in the place of `3 d / √p`. -/
theorem norm_corr_indicator_le {B : ℕ} (hB : 0 < B) (large : d * ((18 * B) ^ 2) ^ 2 ^ d + 18 * B < p)
    (pos : 1 ≤ P.natDegree) (deg : P.natDegree ≤ d) (A : ZMod p → Prop) [DecidablePred A] :
    ‖corr (fun x => if A x then 1 else 0) P‖ ≤ sin (π * (unif (ZMod p)).pr A) / π + (B : ℝ)⁻¹ := by
  rw [show (B : ℝ)⁻¹ = 18 / (18 * B : ℕ) by push_cast; field_simp]
  simp only [corr_eq_mean, ← eval_neg]
  exact norm_mean_indicator_le
    (fun θ _ => ex_cap_comp_le (by omega) large (by rwa [natDegree_neg]) (by rwa [natDegree_neg]) θ) A

/-- Lemma 9.8 for a linear phase, whose values are exactly uniform. -/
theorem norm_fourier_indicator_le {ξ : ZMod p} (ne : ξ ≠ 0) (A : ZMod p → Prop) [DecidablePred A] :
    ‖fourier (fun x => if A x then 1 else 0) ξ‖ ≤ sin (π * (unif (ZMod p)).pr A) / π + 2 * π / p := by
  have bijective : Function.Bijective fun x : ZMod p => -(ξ * x) := neg_bijective.comp (mulLeft_bijective₀ ξ ne)
  rw [fourier_eq_mean]
  exact norm_mean_indicator_le (g := fun x => -(ξ * x)) (fun θ a ha ha' =>
    (ex_unif_comp (law_bijective bijective) fun y => max (turned θ y - cos a) 0).trans_le (ex_cap_le θ ha ha')) A

end ShamirLeakage.Resilience
