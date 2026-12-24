import RedrawFloors.BlockSums
import RedrawFloors.FloorAssembly
import RedrawFloors.LateRedrawForger
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

theorem no_rewind_floor_event : sc.NoRewindFloorEvent := by
  intro Q0 qS v J t0 q hb hv hqS hvq hJ ht hQ hα
  obtain ⟨k1, k2, k3, k4⟩ := const_h sc.alpha q v J hα sc.alpha_le_one hv hvq hJ
  set α := sc.alpha with hαd
  set θ := α * v / (J * Real.log 2)
  set h := hPrime α q v J
  set N := t0 * 2 ^ J
  set Φ := v * (Real.log (√2 * (3 * q / θ)) ^ 2 / (2 * Real.log 2))
  set p := sc.prEv (Real.exp (-(h + 1))) N
  have ht' : (1 : ℝ) ≤ t0 := by exact_mod_cast ht
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hD : 1 ≤ 3 * q / θ := by rw [le_div_iff₀ k1]; linarith
  have hq0 : 0 ≤ q := le_trans (by positivity) hvq
  let b : ℕ → ℝ := fun j => sc.EE N fun r f l =>
    sc.rho.E fun ρ => ind (sc.Acc r f ρ f) * sc.Cmax (3 * q / θ) (θ * t0 * 2 ^ j) r f l ρ
  have hsum : ∑ j ∈ range J, b j ≤ Φ * α := by
    have e : Φ * α = sc.EE N fun r f _ => Φ * sc.rho.E fun ρ => ind (sc.Acc r f ρ f) := by
      rw [EE_mul, EE_world]; rfl
    rw [e, ← EE_sum]
    refine sc.EE_mono fun r f l _ => ?_
    rw [← Law.E_sum, ← Law.E_mul]
    refine Law.E_mono _ fun ρ => ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (sc.sum_Cmax hb (by positivity) hD J r f l ρ) (ind_nonneg _)
  have hblk : ∀ j ∈ range J,
      α * (Real.log α + (h + 1)) - θ * Real.log (2 * (3 * q / θ)) - (h + 1) * p ≤ b j := by
    intro j hj
    have hj := mem_range.1 hj
    set t := t0 * 2 ^ j with htd
    have hN : t + t ≤ N := by
      have : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
      calc t + t = t0 * 2 ^ (j + 1) := by rw [htd]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    have htr : (t : ℝ) = t0 * 2 ^ j := by rw [htd]; push_cast; ring
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have htt : (t0 : ℝ) ≤ t := by rw [htr]; nlinarith
    have htp : (0 : ℝ) < t := by linarith
    have hd : ∀ m : ℕ, m ≤ t + t → ((Q0 + qS * m : ℕ) : ℝ) ≤ 3 * q / θ * (θ * t0 * 2 ^ j) := by
      intro m hm
      have hm' : (m : ℝ) ≤ t + t := by exact_mod_cast hm
      have e : 3 * q / θ * (θ * t0 * 2 ^ j) = 3 * q * t := by rw [htr]; field_simp
      have e1 : (qS : ℝ) * m ≤ q * (t + t) := mul_le_mul hqS hm' (by positivity) hq0
      have e2 : q * t0 ≤ q * t := mul_le_mul_of_nonneg_left htt hq0
      rw [e]; push_cast; linarith
    have ha : 0 < θ * t0 * 2 ^ j := by positivity
    have B := sc.block codeLemma hb hα (H := h + 1) (a := θ * t0 * 2 ^ j)
      (d := 3 * q / θ * (θ * t0 * 2 ^ j)) (b := b j) (by linarith) ha
      (le_mul_of_one_le_left ha.le hD) t t (hd _ le_rfl) fun k hk =>
        sc.EE_extend (by omega) fun r f l' l hl => Law.E_mono _ fun ρ =>
          mul_le_mul_of_nonneg_left (sc.C_le_Cmax hb l ρ (hd _ (by omega))) (ind_nonneg _)
    have e : 2 * (3 * q / θ * (θ * t0 * 2 ^ j)) / (θ * t0 * 2 ^ j) = 2 * (3 * q / θ) := by
      field_simp
    have hp : sc.prEv (Real.exp (-(h + 1))) (t + t) ≤ p := sc.prEv_mono _ hN
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ t * (h + 1) by positivity)
    rw [e, mul_assoc θ, ← htr] at B
    refine le_of_mul_le_mul_left ?_ htp
    nlinarith
  have hall := (card_nsmul_le_sum _ _ _ hblk).trans hsum
  rw [card_range, nsmul_eq_mul] at hall
  have e1 : α * Φ / J * J = Φ * α := by field_simp
  rw [one_div, Real.log_inv] at k3
  rw [div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_left ?_ hJ'
  nlinarith

theorem no_rewind_floor_end_to_end : sc.NoRewindFloorEndToEnd := sc.no_rewind_floor_of_parts sc.forger_phase sc.no_rewind_floor_event
end Scheme
end PlainSigFloors

#print axioms PlainSigFloors.Scheme.stopped_law
#print axioms PlainSigFloors.Scheme.forger_phase
#print axioms PlainSigFloors.Scheme.redraw_mean
#print axioms PlainSigFloors.codeLemma
#print axioms PlainSigFloors.Scheme.redraw_tail
#print axioms PlainSigFloors.Scheme.no_rewind_floor_event
#print axioms PlainSigFloors.Scheme.no_rewind_floor_end_to_end
