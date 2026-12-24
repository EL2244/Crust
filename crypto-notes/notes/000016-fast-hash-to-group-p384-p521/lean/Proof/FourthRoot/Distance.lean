import Proof.FourthRoot.Inverse
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The fourth-root map: distance from uniform -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

include k in
theorem exists_char_ne_one : ∃ ψ : AddChar C.Point ℂ, ψ ≠ 1 := by
  obtain ⟨y, hy⟩ := k.isSquare_eta_cube
  obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) (x := k.x0) (y := y) (by rw [sq, ← hy, ← k.g_x0]; rfl)
  obtain ⟨ψ, h⟩ := (AddChar.exists_apply_ne_zero (a := P)).2 hP.ne_zero
  exact ⟨ψ, fun e => h (by rw [e]; rfl)⟩

theorem sum_bCount_real (e : Bool) : ∑ Q, (k.bCount e Q : ℝ) = C.p - 1 := by
  rw [← Nat.cast_one, ← Nat.cast_sub C.p_prime.one_le, ← k.sum_bCount e]; push_cast; rfl

theorem sum_aCount_real : ∑ Q, (k.aCount true Q : ℝ) + ∑ Q, (k.aCount false Q : ℝ) = C.p - 1 := by
  rw [← Nat.cast_one, ← Nat.cast_sub C.p_prime.one_le, ← k.sum_aCount]; push_cast; rfl

theorem sum_conv (e : Bool) : ∑ P, ∑ Q, (k.aCount e Q : ℝ) * k.bCount e (P - Q)
    = (∑ Q, (k.aCount e Q : ℝ)) * (C.p - 1) := by
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun Q _ => ?_
  rw [← mul_sum, ← k.sum_bCount_real e]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight Q) _ _ fun _ => rfl

/-- One branch: the convolution is flat up to σ sqrt(n M - (p - 1)^2), where M bounds the number of
colliding pairs of coins. -/
theorem branch_le_of_collide (e : Bool) {σ M : ℝ} (hM : ∑ Q, (k.bCount e Q : ℝ) ^ 2 ≤ M)
    (h : ∀ ψ : AddChar C.Point ℂ, ψ ≠ 1 → ‖∑ P, ((k.aCount e P : ℝ) : ℂ) * ψ P‖ ≤ σ) :
    ∑ P, |∑ Q, (k.aCount e Q : ℝ) * k.bCount e (P - Q)
      - (∑ Q, (k.aCount e Q : ℝ)) * (C.p - 1) / C.n| ≤ σ * √(C.n * M - (C.p - 1) ^ 2) := by
  obtain ⟨ψ, hψ⟩ := k.exists_char_ne_one
  have := conv_l1_le (fun P => (k.aCount e P : ℝ)) (fun Q => (k.bCount e Q : ℝ)) σ h
  simp only [k.sum_bCount_real, card_point] at this
  refine this.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) ((norm_nonneg _).trans (h ψ hψ)))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) _

/-- The distance from bounds on the two branches. -/
theorem tv_mapFourth_le_of_branch {D1 D2 : ℝ}
    (b1 : ∑ P, |∑ Q, (k.aCount true Q : ℝ) * k.bCount true (P - Q)
      - (∑ Q, (k.aCount true Q : ℝ)) * (C.p - 1) / C.n| ≤ D1)
    (b2 : ∑ P, |∑ Q, (k.aCount false Q : ℝ) * k.bCount false (P - Q)
      - (∑ Q, (k.aCount false Q : ℝ)) * (C.p - 1) / C.n| ≤ D2) :
    tv k.mapFourth ≤ (D1 + D2) / (2 * C.p ^ 2) + 2 / C.p := by
  have hp : 1 ≤ C.p := C.p_prime.one_le
  have hp1 : (1 : ℝ) ≤ C.p := by exact_mod_cast hp
  have hn0 : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  set A1 := ∑ Q, (k.aCount true Q : ℝ)
  set A2 := ∑ Q, (k.aCount false Q : ℝ)
  set c1 := fun P => ∑ Q, (k.aCount true Q : ℝ) * k.bCount true (P - Q)
  set c2 := fun P => ∑ Q, (k.aCount false Q : ℝ) * k.bCount false (P - Q)
  have hA : A1 + A2 = C.p - 1 := k.sum_aCount_real
  have hge (P) : c1 P + c2 P ≤ fibre k.mapFourth P := by
    have h := k.fibre_good P
    rw [Fintype.sum_bool] at h
    have h' : #{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P} ≤ fibre k.mapFourth P :=
      card_le_card fun uv => by simp only [mem_filter, mem_univ, true_and]; tauto
    rw [h] at h'
    simp only [c1, c2]
    exact_mod_cast h'
  have hM : (Fintype.card (C.F × C.F) : ℝ) = C.p ^ 2 := by
    rw [Fintype.card_prod, card_F]; push_cast; ring
  have hsf : ∑ P, (fibre k.mapFourth P : ℝ) = C.p ^ 2 := by
    rw [← hM, ← sum_fibre k.mapFourth]; push_cast; rfl
  have hp2 : (0 : ℝ) < C.p ^ 2 := by positivity
  have hpt (P) : |(fibre k.mapFourth P : ℝ) / C.p ^ 2 - 1 / C.n|
      ≤ (|c1 P - A1 * (C.p - 1) / C.n| + |c2 P - A2 * (C.p - 1) / C.n|
        + (fibre k.mapFourth P - (c1 P + c2 P)) + (2 * C.p - 1) / C.n) / C.p ^ 2 := by
    have e : (fibre k.mapFourth P : ℝ) / C.p ^ 2 - 1 / C.n
        = ((c1 P - A1 * (C.p - 1) / C.n) + (c2 P - A2 * (C.p - 1) / C.n)
          + (fibre k.mapFourth P - (c1 P + c2 P)) - (2 * C.p - 1) / C.n) / C.p ^ 2 := by
      have : A2 = C.p - 1 - A1 := by linarith
      rw [this]; field_simp; ring
    rw [e, abs_div, abs_of_pos hp2]
    refine div_le_div_of_nonneg_right ?_ hp2.le
    have g1 := hge P
    have g2 : (0 : ℝ) ≤ (2 * C.p - 1) / C.n := div_nonneg (by linarith) hn0.le
    have := le_abs_self (c1 P - A1 * (C.p - 1) / C.n)
    have := neg_abs_le (c1 P - A1 * (C.p - 1) / C.n)
    have := le_abs_self (c2 P - A2 * (C.p - 1) / C.n)
    have := neg_abs_le (c2 P - A2 * (C.p - 1) / C.n)
    rw [abs_le]; constructor <;> linarith
  rw [tv, hM, card_point]
  have hs := sum_le_sum fun P (_ : P ∈ (univ : Finset C.Point)) => hpt P
  rw [← sum_div] at hs
  simp only [sum_add_distrib, sum_sub_distrib, hsf, sum_const, card_univ, card_point,
    nsmul_eq_mul] at hs
  have s1 : ∑ P, c1 P = A1 * (C.p - 1) := k.sum_conv true
  have s2 : ∑ P, c2 P = A2 * (C.p - 1) := k.sum_conv false
  rw [s1, s2, mul_div_cancel₀ _ hn0.ne'] at hs
  have hb : ∑ P, |c1 P - A1 * (C.p - 1) / C.n| + ∑ P, |c2 P - A2 * (C.p - 1) / C.n|
      + ((C.p : ℝ) ^ 2 - (A1 * (C.p - 1) + A2 * (C.p - 1))) + (2 * C.p - 1)
      ≤ D1 + D2 + 4 * C.p := by
    have : A1 * (C.p - 1) + A2 * (C.p - 1) = (C.p - 1) ^ 2 := by rw [← add_mul, hA]; ring
    rw [this]; nlinarith
  have := hs.trans (div_le_div_of_nonneg_right hb hp2.le)
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (le_of_eq ?_)
  field_simp; ring

end ConstsFourth

end HashToGroup.Proof
