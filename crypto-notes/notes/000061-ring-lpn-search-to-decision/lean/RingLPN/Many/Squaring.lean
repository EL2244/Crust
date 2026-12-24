import RingLPN.Detector.Estimate
import RingLPN.Detector.Scores
import RingLPN.Many.Elimination
import Shared.Probability.Concentration.Chebyshev

/-!
# A distinguisher squares the error rate (Section 2.1, and Step 1 of Proposition 6.1)

Flip one position of a sample, and keep its equation if the detector then fires there. Flipping a right equation makes an
error for the detector to find. Flipping a wrong one repairs it, so that it is kept only after a false alarm.
-/

noncomputable section
namespace RingLPN.Many
open Complexity Finset

/-- Fire with probability equal to the square of the average of the estimates `z`. -/
def fire {N : ℕ} (z : Fin N → ℤ) : Law Bool := coin (((∑ r, z r).natAbs ^ 2 : ℕ) / (N ^ 2 : ℕ))

/-- With `N` independent estimates, the chance of firing is the square of their mean, up to `1 / N`. -/
theorem pr_fire {N : ℕ} (pos : 0 < N) {Z : Law ℤ} (bounded : ∀ z ∈ Z.support, |(z : ℝ)| ≤ 1) :
    ((Z.iid (Fin N)).bind fire).pr (· = true) ∈ Set.Icc ((Z.ex fun z => z) ^ 2) ((Z.ex fun z => z) ^ 2 + 1 / N) := by
  have pos' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have square : ((Z.iid (Fin N)).bind fire).pr (· = true) = (Z.iid (Fin N)).ex fun z => (1 / N * ∑ r, (z r : ℝ)) ^ 2 := by
    rw [Law.pr_bind]
    refine Law.ex_congr_support _ fun z hz => ?_
    have value : (((∑ r, z r).natAbs ^ 2 : ℕ) / (N ^ 2 : ℕ) : ℝ) = (1 / N * ∑ r, (z r : ℝ)) ^ 2 := by
      rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
      push_cast
      field_simp
    rw [fire, value]
    refine pr_coin (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 ?_)
    rw [one_div_mul_eq_div, abs_div, abs_of_pos pos', div_le_one pos']
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun r _ => bounded _ (Law.mem_support_pi.1 hz r)).trans (by simp))
  have mean : ((Z.iid (Fin N)).ex fun z => 1 / N * ∑ r, (z r : ℝ)) = Z.ex fun z => z := by
    rw [Law.ex_const_mul, Law.ex_pi_sum _ _ fun _ (z : ℤ) => z]
    simp [pos.ne']
  have variance : ((Z.iid (Fin N)).variance fun z => 1 / N * ∑ r, (z r : ℝ)) ≤ 1 / N := by
    have one : (Z.variance fun z => z) ≤ 1 := (Z.variance_eq _).trans_le ((sub_le_self _ (sq_nonneg _)).trans
      (Z.ex_le_const_support fun z hz => (sq_le_one_iff_abs_le_one _).2 (bounded z hz)))
    rw [Law.variance_const_mul, Law.variance_pi_sum _ _ fun _ (z : ℤ) => z]
    calc _ ≤ (1 / N : ℝ) ^ 2 * ∑ _ : Fin N, (1 : ℝ) := by gcongr
      _ = 1 / N := by simp [sq, pos.ne']
  have nonneg := (Z.iid (Fin N)).variance_nonneg fun z => 1 / N * ∑ r, (z r : ℝ)
  rw [Law.variance_eq, mean, ← square] at variance nonneg
  constructor <;> linarith

variable {n ℓ N : ℕ} [NeZero n]

/-- One trial. Flip position 0 of sample `i` in `S 0`, and estimate its score `N` times, adding the fresh samples
`S 1, …, S N` in turn. If the detector fires, keep the original equation of that position. -/
def trial (estimate : Samples n ℓ → Law ℤ) (i : Fin ℓ) (S : Fin (N + 1) → Samples n ℓ) : Law (Option (Equation n)) :=
  ((Law.pi fun r : Fin N => estimate (addErrors (S 0) (errorAt i 0) + S r.succ)).bind fire).map fun fired =>
    if fired then some ((S 0 i).1, 0, (S 0 i).2.coeff 0) else none

/-- If the law `Z x` of an estimate depends only on the errors `x`, then so does the chance of keeping the equation. -/
theorem law_trial (estimate : Samples n ℓ → Law ℤ) (i : Fin ℓ) {ψ : Law (R n)} {s : R n} {Z : Errors n ℓ → Law ℤ}
    (blind : ∀ x a, ((samples ℓ ψ s).bind fun fresh => estimate (samplesOf a s x + fresh)) = Z x) :
    ((samples ℓ ψ s).iid (Fin (N + 1))).bind (trial estimate i) = (ψ.iid (Fin ℓ)).bind fun e => (unif (R n)).bind fun a =>
      (((Z (e + errorAt i 0)).iid (Fin N)).bind fire).map fun fired =>
        if fired then some (a, 0, (a * s).coeff 0 + (e i).coeff 0) else none := by
  rw [Law.iid, Law.pi_finCons, Law.bind_bind]
  conv_lhs => arg 1; rw [samples, iid_sample]
  rw [Law.bind_bind]
  refine Law.bind_congr _ fun e => ?_
  rw [law_bind, ← Law.pi_map_apply (fun _ => unif (R n)) i, ← unif_pi, Law.map_bind]
  refine Law.bind_congr _ fun a => ?_
  rw [← blind _ a, Law.iid, Law.pi_bind, ← addErrors_samplesOf, Law.map_bind, Law.bind_bind, Law.bind_map]
  rfl

/-- If the chance of keeping an equation depends only on the errors, then a kept equation is one of plain LPN. -/
theorem law_of_kept {Ω : Type} (ψ : Law Ω) (keep : Ω → Law Bool) (error : Ω → F2) (s : R n) {κ q : ℝ} (pos : 0 < κ)
    (hκ : κ = ψ.ex fun ω => (keep ω).pr (· = true))
    (hq : κ * q = ψ.ex fun ω => if error ω = 1 then (keep ω).pr (· = true) else 0) :
    0 ≤ q ∧ (ψ.bind fun ω => (unif (R n)).bind fun a => (keep ω).map fun b =>
      if b then some ((a, 0, (a * s).coeff 0 + error ω) : Equation n) else none) = sometimes κ (noisyEquation q s) := by
  have κ1 : κ ≤ 1 := hκ ▸ ψ.ex_le_const fun _ => Law.pr_le_one ..
  have q0 : 0 ≤ q := (mul_nonneg_iff_of_pos_left pos).1 (hq ▸ ψ.ex_nonneg _ fun ω => by split_ifs <;> simp [Law.pr_nonneg])
  have q1 : q ≤ 1 := (mul_le_iff_le_one_right pos).1
    (hq.trans_le (hκ ▸ ψ.ex_mono fun ω => by split_ifs <;> simp [Law.pr_nonneg]))
  refine ⟨q0, Law.ext' fun g => ?_⟩
  set G : F2 → ℝ := fun b => (unif (R n)).ex fun a => g (some (a, 0, (a * s).coeff 0 + b))
  have given (ω : Ω) : ((unif (R n)).bind fun a => (keep ω).map fun b =>
      if b then some ((a, 0, (a * s).coeff 0 + error ω) : Equation n) else none).ex g = g none +
        (keep ω).pr (· = true) * (G 0 - g none) + (if error ω = 1 then (keep ω).pr (· = true) else 0) * (G 1 - G 0) := by
    simp only [Law.ex_bind, Law.ex_map, apply_ite g, Law.ex_ite, Law.ex_add, Law.ex_const_mul, Law.ex_const]
    rcases F2.eq_zero_or_one (error ω) with h | h <;> simp only [h, G, zero_ne_one, ite_true, ite_false] <;> ring
  rw [Law.ex_bind, Law.ex_congr _ given, ex_sometimes_noisyEquation pos.le κ1 q0 q1]
  simp only [Law.ex_add, Law.ex_mul_const, Law.ex_const, ← hκ, ← hq, G]
  ring

/-- **A distinguisher squares the error rate.** Let the samples have an error rate of about `p = μ / n`, and let `k` be a level
at which `V (k + 1) ≤ ρ V k`. Then a trial keeps an equation with probability at least `V k ^ 2`, and the kept equation is a
uniformly random one, which is wrong with probability at most about `2 ρ p²`. -/
theorem squares_error_rate [Fact n.Prime] (D : Distinguisher n ℓ) (i : Fin ℓ) (t : ℕ) {K k : ℕ} {μ ρ : ℝ} (s : R n)
    (hμ : 1 ≤ μ) (hρ : 1 ≤ ρ) (hk : k + 2 ≤ K) (level : (detector D i t K μ).V (k + 1) ≤ ρ * (detector D i t K μ).V k)
    (hN : n ≤ N * (detector D i t K μ).V k ^ 2) :
    ∃ κ ∈ Set.Icc ((detector D i t K μ).V k ^ 2) 1, ∃ q ∈ Set.Icc 0 (2 * ρ * (μ / n) * (μ / (n - 1))),
      ((samples ℓ (poisson n μ) s).iid (Fin (N + 1))).bind
        (trial (estimateScore (symmetrized D i t) i K μ k (K - (k + 2)) 0) i) = sometimes κ (noisyEquation q s) := by
  have valid := detector_valid D i t K hμ
  choose Z blind mean bounded using exists_law_estimateScore D i t K μ k 0 hμ hk s
  set d := detector D i t K μ
  have n0 := cast_pos (n := n)
  have n1 := Detector.cast_sub_one_pos (n := n)
  have N0 : (0 : ℝ) < N := pos_of_mul_pos_left (n0.trans_le hN) (sq_nonneg _)
  have V0 : 0 < d.V k ^ 2 := pos_of_mul_pos_right (n0.trans_le hN) N0.le
  -- the chance of firing depends only on the errors, and is about the square of their score
  let fires (x : Errors n ℓ) : ℝ := (((Z x).iid (Fin N)).bind fire).pr (· = true)
  have near (x : Errors n ℓ) : fires x ∈ Set.Icc (d.score k 0 x ^ 2) (d.score k 0 x ^ 2 + 1 / N) :=
    mean x ▸ pr_fire (Nat.cast_pos.1 N0) (bounded x)
  set κ := (errors n ℓ μ).ex fun e => fires (e + errorAt i 0)
  set wrong := (errors n ℓ μ).ex fun e => if (e i).coeff 0 = 1 then fires (e + errorAt i 0) else 0
  -- after a flip the detector fires at its normal rate
  have often : d.V k ^ 2 ≤ κ := by
    rw [← valid.mean_score (show k < K by omega) 0]
    exact (Law.ex_sq_le ..).trans (Law.ex_mono _ fun e => (near _).1)
  -- without a flip it fires about `p` times as often
  have rarely : (errors n ℓ μ).ex fires ≤ 2 * ρ * (μ / (n - 1)) * κ :=
    calc (errors n ℓ μ).ex fires ≤ ((errors n ℓ μ).ex fun e => d.score k 0 e ^ 2) + 1 / N :=
          (Law.ex_mono _ fun e => (near e).2).trans_eq (by rw [Law.ex_add, Law.ex_const])
      _ ≤ μ / (n - 1) * (d.V k * d.V (k + 1)) + 1 * (1 / n) * d.V k ^ 2 :=
          add_le_add (valid.false_alarms (show k < K by omega) 0) (by
            rw [one_mul, one_div_mul_eq_div, div_le_div_iff₀ N0 n0]
            linarith)
      _ ≤ μ / (n - 1) * (d.V k * (ρ * d.V k)) + ρ * (μ / (n - 1)) * d.V k ^ 2 := by
          have := d.V_nonneg k
          gcongr
          linarith
      _ = 2 * ρ * (μ / (n - 1)) * d.V k ^ 2 := by ring
      _ ≤ _ := by gcongr
  -- a wrong equation is kept only after two accidents
  have accidents : wrong ≤ μ / n * (2 * ρ * (μ / (n - 1)) * κ) :=
    (ex_errorAt_error_le i valid.μ_nonneg (g := fires) (fun _ => Law.pr_nonneg ..) 0).trans
      (mul_le_mul_of_nonneg_left rarely (div_nonneg valid.μ_nonneg n0.le))
  have κ0 := V0.trans_le often
  obtain ⟨q0, kept⟩ := law_of_kept (errors n ℓ μ) (fun e => ((Z (e + errorAt i 0)).iid (Fin N)).bind fire)
    (fun e => (e i).coeff 0) s κ0 rfl (mul_div_cancel₀ wrong κ0.ne')
  exact ⟨κ, ⟨often, Law.ex_le_const _ fun _ => Law.pr_le_one ..⟩, wrong / κ,
    ⟨q0, (div_le_iff₀ κ0).2 (accidents.trans_eq (by ring))⟩, (law_trial _ i blind).trans kept⟩

end RingLPN.Many
