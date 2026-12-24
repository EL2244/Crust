import ShannonKEM.Correctness.FailureRates
import ShannonKEM.Quantum.Facts.Statements
import Shared.Probability.Concentration.Chebyshev
/-!
# No message fails much more often than the others

For fixed masks, the failure rate of a message is an average over 2^640 tags, whose masks are
independent. Its variance is so small that it can be summed over all messages.
-/
noncomputable section
namespace ShannonKEM.KEM.Correctness
open Sum Params
variable {P : Params}

/-- The mean square error of an average of independent samples from the unit interval. -/
theorem ex_sq_average_le {κ α : Type} [Fintype κ] [Nonempty κ] [Finite α] [Nonempty α] {f : α → ℝ}
    (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    (unif (κ → α)).ex (fun g => ((unif κ).ex (fun i => f (g i)) - (unif α).ex f) ^ 2) ≤
      (unif α).ex f / Fintype.card κ := by
  have pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have one : (unif α).variance f ≤ (unif α).ex f := by
    rw [Law.variance_eq]
    exact (sub_le_self _ (sq_nonneg _)).trans (Law.ex_mono _ fun a => by nlinarith [h0 a, h1 a])
  have all := Law.variance_pi_sum (fun _ : κ => unif α) Finset.univ fun _ => f
  rw [Law.variance, Law.ex_pi_sum (fun _ : κ => unif α) Finset.univ fun _ => f, ← unif_pi] at all
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  calc _ = (unif (κ → α)).ex (fun g => (∑ i, f (g i) - Fintype.card κ * (unif α).ex f) ^ 2) /
        (Fintype.card κ : ℝ) ^ 2 := by
        rw [← Law.ex_div_const]
        refine Law.ex_congr _ fun g => ?_
        rw [ex_unif κ, ← div_pow, sub_div, mul_div_cancel_left₀ _ pos.ne']
    _ = (unif α).variance f / Fintype.card κ := by rw [all]; field_simp
    _ ≤ _ := by gcongr

theorem law_flat {n N : ℕ} (h : N ≤ 1088 * n) :
    law (fun (c : Fin n → Bits (Fin 1088)) (i : Fin N) => flat c i) = unif _ := by
  let place (i : Fin N) : Fin n × Fin 1088 := (⟨i / 1088, by omega⟩, ⟨i % 1088, by omega⟩)
  refine (law_congr fun c => funext fun i => dite_eq_left ⟨(place i).1.2, (place i).2.2⟩).trans
    (law_read (place := place) fun i j same => Fin.ext ?_)
  have block : i.1 / 1088 = j.1 / 1088 := congrArg (·.1.1) same
  have bit : i.1 % 1088 = j.1 % 1088 := congrArg (·.2.1) same
  omega

/-- The sum over all messages of the squared deviations of their rates. -/
def deviation (H : P.Hash) (sk : P.SecretKey) : ℝ :=
  ∑ μ, (messageRate H sk μ - (unif P.code.Masks).ex
    (rateForMasks (decodingTable H sk) sk.vectors μ)) ^ 2

theorem ex_deviation_le (fits : Fits P) (sk : P.SecretKey) :
    (unif P.Hash).ex (deviation · sk) ≤ 2 ^ P.m * (keyRate sk.vectors / 2 ^ 640) := by
  have count (n : ℕ) : (Fintype.card (Bits (Fin n)) : ℝ) = 2 ^ n := by simp
  rw [ex_withUse 2]
  refine Law.ex_le_const _ fun H => ?_
  simp only [deviation, messageRate, fun G => decodingTable_congr (agree_withUse 1 2 G H),
    fun G => maskTable_congr (agree_withUse_self 2 G H)]
  rw [Law.ex_sum, ← count, ← count, ← nsmul_eq_mul, ← Finset.card_univ (α := Bits (Fin P.m)),
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [ex_unif_comp (law_maskTable fits)
    fun g => (((unif (Bits (Fin 640))).ex fun tag => rateForMasks (decodingTable H sk) sk.vectors μ
    (g tag)) - (unif P.code.Masks).ex (rateForMasks (decodingTable H sk) sk.vectors μ)) ^ 2]
  exact (ex_sq_average_le (f := rateForMasks (decodingTable H sk) sk.vectors μ)
    (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _).trans
    (div_le_div_of_nonneg_right (le_keyRate ..) (Nat.cast_nonneg _))

theorem worstMessageRarelyFails {δ δ' ε bound : ℝ} (fits : Fits P) (rates : KeyRates P δ δ')
    (hε : 0 < ε) (le : (1 + 2 ^ P.m / 2 ^ 640 / ε) * δ + ε ≤ bound) :
    P.WorstMessageRarelyFails bound := by
  intro X seed ζ n hn
  refine ⟨fun e H => keyRate e + ε + deviation H ⟨seed, e, ζ⟩ / ε, fun e H x => ?_,
    fun e H H' same => ?_, ?_⟩
  · refine (pr_failure_le X H _ x _ (law_flat (by omega))).trans ?_
    have term : (messageRate H ⟨seed, e, ζ⟩ (x ∘ inr) -
        (unif P.code.Masks).ex (rateForMasks (decodingTable H ⟨seed, e, ζ⟩) e (x ∘ inr))) ^ 2 ≤
          deviation H ⟨seed, e, ζ⟩ := by
      unfold deviation
      exact Finset.single_le_sum (f := fun μ => (messageRate H ⟨seed, e, ζ⟩ μ -
        (unif P.code.Masks).ex (rateForMasks (decodingTable H ⟨seed, e, ζ⟩) e μ)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    have tangent {a s : ℝ} (h : a ^ 2 ≤ s) : a - ε ≤ s / ε := by
      rw [le_div_iff₀ hε]
      nlinarith [sq_nonneg (a - ε), sq_nonneg a]
    linarith [tangent term, le_keyRate (decodingTable H ⟨seed, e, ζ⟩) e (x ∘ inr)]
  · simp only [deviation, messageRate, decodingTable_congr fun q hq => same q (.inl hq),
      maskTable_congr fun q hq => same q (.inr hq)]
  · have one (e : Fin P.ℓA → P.SecretVector) :
        (unif P.Hash).ex (fun H => keyRate e + ε + deviation H ⟨seed, e, ζ⟩ / ε) ≤
          (1 + 2 ^ P.m / 2 ^ 640 / ε) * keyRate e + ε := by
      rw [Law.ex_add, Law.ex_const, Law.ex_div_const]
      have := div_le_div_of_nonneg_right (ex_deviation_le fits ⟨seed, e, ζ⟩) hε.le
      refine (add_le_add le_rfl this).trans_eq ?_
      generalize (2 : ℝ) ^ 640 = tags
      ring
    refine (Law.ex_mono _ one).trans (le_trans ?_ le)
    rw [Law.ex_add, Law.ex_const, Law.ex_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left rates.mean (by positivity)) le_rfl

end ShannonKEM.KEM.Correctness
