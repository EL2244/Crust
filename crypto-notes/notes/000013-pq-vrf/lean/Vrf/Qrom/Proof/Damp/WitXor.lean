import Vrf.Qrom.Proof.Damp.WitBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
/-! # Without XOR the bound fails -/
noncomputable section
namespace Vrf.Qrom.Damp.Witness
open Classical Common Matrix Quantum Quantum.Puncture
open Textbook (M Alg)
open scoped ENNReal

theorem two (x : Fin 2) : x = 0 ∨ x = 1 := by omega
theorem dot_wave (a b a' b' : ℂ) : star (wave a b) ⬝ᵥ wave a' b' = star a * a' + star b * b' := by
  have h (c c' : ℂ) (y : ZMod 128) : star (c * ZMod.stdAddChar y / (√128 : ℝ)) * (c' * ZMod.stdAddChar y / (√128 : ℝ)) = star c * c' / 128 := by
    have u : star (ZMod.stdAddChar y : ℂ) * ZMod.stdAddChar y = 1 := by
      rw [Complex.star_def, Complex.conj_mul', AddChar.norm_apply]; simp
    have r : ((√128 : ℝ) : ℂ) * (√128 : ℝ) = 128 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
    rw [star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, r, ← Complex.star_def]
    linear_combination star c * c' / 128 * u
  simp only [dotProduct, Pi.star_apply, wave, h]
  rw [Fintype.sum_prod_type, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp [Fin.sum_univ_two, ZMod.card]; ring
theorem mass_wave (a b : ℂ) : mass (wave a b) = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have := (mass_eq_dot (wave a b)).trans (dot_wave a b a b)
  rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul'] at this
  exact_mod_cast this
/-- The phase that world b puts on the point 1. -/
def phase (b : Bool) : ℂ := if b then ZMod.stdAddChar (-1 : ZMod 128) else 1
theorem shift_wave (c : Bool) (s) (a b : ℂ) :
    shift (S := wide) {0} (fun x => if flip.F c s x then 1 else 0) (wave a b) = wave a (phase c * b) := by
  funext z
  cases c <;> rcases two (z.1 0) with h | h <;> simp [shift, wave, flip, phase, h, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring
theorem phase_eq : phase true = Complex.exp (Complex.I * (-(Real.pi / 64) : ℝ)) := by
  have := ZMod.stdAddChar_coe (N := 128) (-1)
  rw [phase, if_pos rfl]
  refine (congrArg _ (by simp)).trans (this.trans (congrArg _ ?_))
  push_cast; ring
theorem phase_pow : phase true ^ 64 = -1 := by
  rw [phase_eq, ← Complex.exp_nat_mul, ← Complex.exp_neg_pi_mul_I]; congr 1; push_cast; ring
theorem phase_near : ‖1 - phase true‖ ≤ Real.pi / 64 := by
  rw [norm_sub_rev, phase_eq]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [norm_neg, Real.norm_of_nonneg (by positivity)])
theorem odd_adding {w : ℝ} (hw : |w| ≤ 1) (n : ℕ) (a b : ℂ) (s) :
    odd flip w (adding n) s (wave a b) ≤ .ofReal (n * ((Real.pi / 128) ^ 2 * ‖b‖ ^ 2)) := by
  induction n generalizing b with
  | zero => exact (odd_last _ _ _ _ _).le.trans zero_le
  | succ n ih =>
    refine (odd_layer (S := wide) w _ id (fun r => if r then 1 else 0) _ s _).le.trans ?_
    have o : od (S := wide) {0} (fun c x => if flip.F c s (id x) then 1 else 0) (wave a b) = wave 0 ((1 - phase true) / 2 * b) := by
      simp only [od, id]; erw [shift_wave, shift_wave]; funext z; rcases two (z.1 0) with h | h <;> simp [wave, h, phase]; ring
    have p : pass (S := wide) {0} (fun c x => if flip.F c s (id x) then 1 else 0) w (wave a b) =
        wave a ((((1 + w) / 2 : ℝ) + ((1 - w) / 2 : ℝ) * phase true) * b) := by
      simp only [pass, ev, od, id]; erw [shift_wave, shift_wave]; funext z; rcases two (z.1 0) with h | h <;> simp [wave, h, phase] <;> ring
    have c : ‖(((1 + w) / 2 : ℝ) + ((1 - w) / 2 : ℝ) * phase true : ℂ)‖ ≤ 1 := by
      have := abs_le.1 hw
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, phase, if_pos rfl, AddChar.norm_apply, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith)]
      linarith
    rw [o, p, M, mass_wave, Nat.cast_succ, add_mul (n : ℝ), one_mul, add_comm, ENNReal.ofReal_add (p := _ * _) (by positivity) (by positivity)]
    refine add_le_add ((ih _).trans (ENNReal.ofReal_le_ofReal ?_)) (ENNReal.ofReal_le_ofReal ?_)
    · gcongr; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) c
    · rw [norm_zero, norm_mul, norm_div, mul_pow, Complex.norm_two, zero_pow two_ne_zero, zero_add]
      gcongr ?_ ^ 2 * _; linarith [phase_near]
theorem half : ‖(((√2 : ℝ) : ℂ))⁻¹‖ ^ 2 = 1 / 2 := by simp
theorem mass_plus : mass plus = 1 := by rw [plus, mass_wave, half]; norm_num
theorem caps_adding (n : ℕ) : (adding n).Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) n n 0 := by
  induction n with
  | zero => exact Hiding.Wit.caps_last mass_plus _
  | succ n ih => exact ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, by simp, by simpa using ih⟩
theorem law_adding (c : Bool) (s) (n : ℕ) (a b : ℂ) : fixed (flip.F c s) ((adding n).shadow (wave a b)) =
    fixed (flip.F c s) ((adding 0).shadow (wave a (phase c ^ n * b))) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    refine (Hiding.Wit.fixed_layer (v := fun x => if flip.F c s x then 1 else 0) _ (fun x => ?_) _).trans ?_
    · simp only [lawWith, PMF.pure_bind]
    · rw [shift_wave, ih, pow_succ, mul_assoc]
theorem needsXor : NeedsXor := by
  intro J hJ A
  have F : A.Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) 64 64 0 := ⟨mass_plus, fun _ => caps_adding 64⟩
  obtain ⟨f0, f1, f⟩ := found_le (D := flip) F 64 J (fun _ => 8 * (Real.pi / 64) ^ 2) (fun _ => by positivity) fun s j => by
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (sub_le_self _ (sq_nonneg _)))).trans
      ((odd_adding (ws_abs _ _ j).le 64 _ _ s).trans (le_of_eq ?_))
    rw [half]; congr 1; push_cast; ring
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, sum_grid, ENNReal.toReal_one, one_mul] at f
  have b : (2 + Real.log (64 : ℕ)) * √(found flip A 64 J none) < 1 := by
    have l : Real.log (64 : ℕ) < 9 / 2 := by
      rw [show ((64 : ℕ) : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; have := Real.log_two_lt_d9; push_cast; linarith
    have r : √(found flip A 64 J none) ≤ 1 / 7 :=
      Real.sqrt_le_iff.2 ⟨by norm_num, f.trans (by nlinarith [Real.pi_lt_d2, Real.pi_pos])⟩
    exact (mul_le_mul (by linarith : _ ≤ (13 / 2 : ℝ)) r (Real.sqrt_nonneg _) (by norm_num)).trans_lt (by norm_num)
  refine ⟨holds F hJ, fun u => absurd (u (1 : ZMod 128)) (by decide), ?_, f, by rw [f0, f1, add_zero]; exact b, b⟩
  refine (apart_eq (x := fun c => if c then 1 else 0) fun c s => ?_).trans (by simp)
  refine (congrArg (fun p : PMF Bool => (p true).toReal) (law_adding c s 64 _ _)).trans
    ((Hiding.Wit.fixed_last _ mass_plus ?_ _).trans ?_)
  · cases c
    · simpa [phase, plus] using mass_plus
    · rw [mass_wave, phase_pow, neg_one_mul, norm_neg, half]; norm_num
  · have e : star (((√2 : ℝ) : ℂ))⁻¹ * (((√2 : ℝ) : ℂ))⁻¹ = 1 / 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, half]; simp
    rw [plus, dot_wave, mul_left_comm, e]
    cases c
    · norm_num [phase]
    · norm_num [phase_pow]
end Vrf.Qrom.Damp.Witness
