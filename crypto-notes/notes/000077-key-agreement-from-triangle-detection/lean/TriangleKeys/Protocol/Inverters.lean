import TriangleKeys.Protocol.Parties
import TriangleKeys.Protocol.Withstanding
import Shared.Probability.RandomLinear

/-!
# An inverter gives an eavesdropper (Theorem 9.3(b))

Eve runs the inverter on the value that Bob points to, and takes the inner product of its answer with `r`. For a wrong
answer this bit is a coin toss, so, unlike the paper's eavesdropper, she need not check the answer.
-/

noncomputable section
namespace TriangleKeys
open Filter Function
set_option synthInstance.maxSize 1024

section
variable {ℓ : ℕ} {Tables : Type} [Finite Tables] [Nonempty Tables] (sum : Tables → Str ℓ → 𝕂 ℓ)
  (inverter : Instance Tables ℓ × 𝕂 ℓ → Law (Str ℓ))

/-- The eavesdropper that an inverter gives. -/
def eveOf (transcript : Transcript Tables ℓ) : Law F2 :=
  let ((I, list), answer) := transcript
  let (π, r) := answer.elim (Fin.ofNat _ 0, 0) id
  (inverter (I, list π)).map (r ⬝ᵥ ·)

theorem pr_same_parity (i j : Str ℓ) : (2 * (unif (Str ℓ)).pr fun r => r ⬝ᵥ j = r ⬝ᵥ i) = 1 + if j = i then 1 else 0 := by
  split_ifs with same
  · norm_num [same]
  · have half := pr_eq_of_unif (law_dotProduct_left (sub_ne_zero.2 same)) 0
    simp only [dotProduct_sub, sub_eq_zero] at half
    norm_num [half]

/-- In an ideal transcript, her advantage is half the probability that the inverter recovers the very index. -/
theorem ideal_advantage_eveOf :
    (2 * (idealSession sum).ex fun p => (eveOf inverter p.1).pr (· = p.2)) =
      1 + (unif (Instance Tables ℓ)).ex fun I => (unif (Str ℓ)).ex fun i => (inverter (I, value sum I i)).pr (· = i) := by
  have guess (μ : Law (Str ℓ)) (i) :
      (2 * (unif (Str ℓ)).ex fun r => μ.pr fun j => r ⬝ᵥ j = r ⬝ᵥ i) = 1 + μ.pr (· = i) := by
    rw [← Law.pr_prod _ μ fun p => p.1 ⬝ᵥ p.2 = p.1 ⬝ᵥ i, Law.pr_prod', ← Law.ex_const_mul]
    simp only [pr_same_parity, Law.ex_add, Law.ex_const, ← Law.pr_eq]
  have index (φ : Str ℓ → ℝ) : ((distinctIndices ℓ).ex fun a => (unif (Place ℓ)).ex fun π => φ (a π)) = (unif _).ex φ := by
    rw [Law.ex_comm, ← Law.ex_const (unif (Place ℓ)) ((unif _).ex φ)]
    exact Law.ex_congr _ fun π => congrArg (·.ex φ) (distinctIndices_map_apply π)
  simp only [idealSession, Law.ex_map, Law.ex_prod, ex_unif_pair (Ξ := Place ℓ), eveOf, Option.elim, id, Law.pr_map]
  rw [Law.ex_congr _ fun I => index fun i => (unif _).ex fun r => (inverter (I, value sum I i)).pr fun j => r ⬝ᵥ j = r ⬝ᵥ i,
    ← Law.ex_const_mul, Law.ex_congr _ fun _ => (Law.ex_const_mul ..).symm]
  simp only [guess, Law.ex_add, Law.ex_const]

/-- An index with the right value is almost always the right index, and a real transcript is almost an ideal one. -/
theorem inversion_le (large : 4 ≤ ℓ) :
    inversion sum inverter ≤ 2 * (merkle sum).advantage (eveOf inverter) + 3 * slack ℓ := by
  have real := (abs_le.1 <| (close_idealSession sum large).abs_ex_sub_le
    (φ := fun p => (eveOf inverter p.1).pr (· = p.2)) (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..).1
  classical
  have recovers : inversion sum inverter ≤ (unif (Instance Tables ℓ)).ex fun I =>
      ((unif (Str ℓ)).ex fun i => (inverter (I, value sum I i)).pr (· = i)) + if ¬Injective (value sum I) then 1 else 0 := by
    refine (ex_unif_pair _).trans_le (Law.ex_mono _ fun I => ?_)
    split_ifs with distinct
    · simp only [distinct.eq_iff, add_zero, le_refl]
    · exact le_add_of_nonneg_of_le (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
        (Law.ex_le_const _ fun _ => Law.pr_le_one ..)
  rw [Law.ex_add, ← Law.pr_eq] at recovers
  simp only [Protocol.advantage]
  linarith [ideal_advantage_eveOf sum inverter, pr_values_coincide_le_slack sum]

end

variable {m : Model} {sizes : Sizes} {ℓ : ℕ → ℕ} {Tables : ℕ → Type} [∀ n, Written (Tables n)] [∀ n, Finite (Tables n)]
  [∀ n, Nonempty (Tables n)] {sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)} {a c t σ σ' : ℝ}

/-- Eve costs as much as the inverter, and her advantage is half its success, up to a negligible term. -/
theorem Samples.exists_eve [Width ℓ c] [Sized Tables t]
    {inverter : ∀ n, Instance (Tables n) (ℓ n) × 𝕂 (ℓ n) → Law (Str (ℓ n))} (h : Samples m a inverter)
    (sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)) (large : Large fun n => 2 ^ ℓ n) (le : max c t ≤ a := by exponents) :
    ∃ (eve : ∀ n, Transcript (Tables n) (ℓ n) → Law F2) (δ : ℕ → ℝ), HasExponent m a eve ∧ Negligible δ ∧
      ∀ᶠ n in atTop, inversion (sum n) (inverter n) ≤ 2 * (merkle (sum n)).advantage (eve n) + δ n := by
  rw [max_le_iff] at le
  have asked := h.call (a := a) fun n (p : Transcript (Tables n) (ℓ n)) => (p.1.1, p.1.2 (p.2.elim (Fin.ofNat _ 0, 0) id).1)
  have ideal : Samples m a fun n => eveOf (inverter n) := asked.step fun _ p i => (p.2.elim (Fin.ofNat _ 0, 0) id).2 ⬝ᵥ i
  obtain ⟨eve, δ, cost, small, close⟩ := ideal.implemented
  refine ⟨eve, _, cost, (small.add (negligible_slack large)).poly_mul (Param.const 3).polyBounded, ?_⟩
  filter_upwards [close, large.tendsto_bits.eventually (eventually_ge_atTop 4)] with n close large
  have nearly : (merkle (sum n)).advantage (eveOf (inverter n)) ≤ (merkle (sum n)).advantage (eve n) + δ n := by
    have := (merkle (sum n)).session.ex_mono fun p => (close p.1).symm.pr_le (· = p.2)
    rw [Law.ex_add, Law.ex_const] at this
    exact (sub_le_sub_right this _).trans_eq (add_sub_right_comm ..)
  push_cast
  linarith [inversion_le (sum n) (inverter n) large, (close Classical.ofNonempty).nonneg]

/-- **Theorem 9.3(b),** for any tables: if the protocol is secure, then the value of an index is hard to invert. -/
theorem Withstands.oneWay [Width ℓ c] [Sized Tables t] (h : Withstands m sizes (fun n => merkle (sum n)) σ')
    (large : Large fun n => 2 ^ ℓ n) (lt : max σ (max c t) < σ') : OneWay m sizes sum σ := by
  obtain ⟨a, above, below⟩ := exists_between lt
  simp only [max_lt_iff] at above
  obtain ⟨ξ, pos, secure⟩ := h
  refine ⟨ξ / 2, half_pos pos, fun inverter cost => ?_⟩
  obtain ⟨eve, δ, cost, small, le⟩ := (cost.hasExponent.implemented.samples (a := a)).exists_eve sum large
  obtain ⟨k, enough⟩ := exists_nat_gt ξ
  have room : ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ (-ξ) + 1 / (n : ℝ) ^ k ≤ (n : ℝ) ^ (-(ξ / 2)) := by
    clear * - pos enough
    growth
  refine (secure eve (cost.hasCost below)).mp ?_
  filter_upwards [le, small.abs_le_inv_pow k, room] with n le small room bound
  linarith [le_abs_self (δ n), (abs_lt.1 bound).2]

end TriangleKeys
