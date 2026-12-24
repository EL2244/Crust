import AC0OfParities.Basic
import Shared.Probability.RandomLinear
import Shared.Probability.Concentration.Binomial
import Shared.LinearAlgebra.Estimates
import Shared.LinearAlgebra.Numerical

/-!
# Testing whether any bit is 1

An OR gate reads bits `α i` that are inputs of the circuit, and bits `v k` that come from other gates. A *trial* is a random
product that is 1 if all these bits are 0, and otherwise is 0 at least half of the time.

There may be very many inputs, but their sums modulo 2 are inputs too, so a single factor `1 - (a random sum)` tests them all.
The `v k` can only be added as integers. They are tested by factors `1 - ∑ k ∈ Z, v k`, for four random sets `Z` of each density
`1/2, 1/4, …, 1/2^ℓ`. One of these sets probably contains exactly one 1.
-/

noncomputable section

namespace AC0OfParities

open Finset

variable {Ω I K : Type} [Fintype I] {ℓ : ℕ}

/-- The coefficients of a sum of inputs, and four sets of gates for each density. -/
abbrev Trial (I K : Type) (ℓ : ℕ) := (I → ZMod 2) × (Fin ℓ → Fin 4 → Finset K)

namespace Trial

/-- The product of the `1 + 4ℓ` factors. -/
def value (T : Trial I K ℓ) (α : I → ZMod 2) (v : K → ℤ) : ℤ :=
  (1 - (α ⬝ᵥ T.1).val) * ∏ j, ∏ n, (1 - ∑ k ∈ T.2 j n, v k)

theorem isPolynomialIn_value (T : Trial I K ℓ) {A : Set (Ω → ZMod 2)} {α : Ω → I → ZMod 2} {v : Ω → K → ℤ} {d : ℕ}
    (hα : (fun z => α z ⬝ᵥ T.1) ∈ A) (hv : ∀ k, IsPolynomialIn A (v · k) d) :
    IsPolynomialIn A (fun z => T.value (α z) (v z)) (1 + 4 * ℓ * d) := by
  have first : IsPolynomialIn A (fun z => 1 - (α z ⬝ᵥ T.1).val) 1 := .sub (.const 1) (.coord (⟨_, hα⟩ : A))
  have factor (Z : Finset K) : IsPolynomialIn A (fun z => 1 - ∑ k ∈ Z, v z k) d := .sub (.const 1) (.sum fun k _ => hv k)
  refine (first.mul (.prod fun j _ => .prod fun n _ => factor (T.2 j n))).mono (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

end Trial

variable [Fintype K] [DecidableEq K]

/-- A random set of the right density contains exactly one element of `S`, with probability at least 1/6. -/
theorem pr_isolates {S : Finset K} {j : ℕ} (lower : 2 ^ j ≤ #S) (upper : #S < 2 ^ (j + 1)) :
    1 / 6 ≤ (randomSubset K (1 / 2 ^ (j + 1))).pr fun Z => #(S ∩ Z) = 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ (j + 1) = n + 1 := ⟨2 ^ (j + 1) - 1, by omega⟩
  rw [show (2 : ℝ) ^ (j + 1) = n + 1 by exact_mod_cast hn, one_div (n + 1 : ℝ)]
  have q0 : (0 : ℝ) ≤ (n + 1 : ℝ)⁻¹ := by positivity
  have q1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have one : 1 / 2 ≤ #S * (n + 1 : ℝ)⁻¹ := by
    have : (n + 1 : ℝ) ≤ 2 * #S := by exact_mod_cast (by omega : n + 1 ≤ 2 * #S)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have others : 1 / 3 ≤ (1 - (n + 1 : ℝ)⁻¹) ^ (#S - 1) :=
    calc (1 / 3 : ℝ) ≤ Real.exp (-1) := by numerical
      _ ≤ (1 - (n + 1 : ℝ)⁻¹) ^ n := Real.exp_neg_one_le_one_sub_inv_pow n
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  change _ ≤ ((randomSubset K _).map fun Z => #(S ∩ Z)).mass 1
  rw [randomSubset_map_card_inter q0 q1, mass_binomial q0 q1, Nat.choose_one_right, pow_one, ← mul_assoc]
  exact le_trans (by norm_num) (mul_le_mul one others (by norm_num) (by linarith))

variable (I K ℓ) in
/-- The sum is uniform, and the sets are independent. -/
def randomTrial : Law (Trial I K ℓ) :=
  (unif (I → ZMod 2)).prod (Law.pi fun j : Fin ℓ => (randomSubset K (1 / 2 ^ (j.val + 1))).iid (Fin 4))

omit [DecidableEq K] in
/-- If some input is 1, a random sum of the inputs is 1 half of the time. -/
theorem pr_trial_misses_input {α : I → ZMod 2} (hα : α ≠ 0) (v : K → ℤ) :
    ((randomTrial I K ℓ).pr fun T => T.value α v ≠ 0) ≤ 1 / 2 :=
  calc _ ≤ (randomTrial I K ℓ).pr fun T => α ⬝ᵥ T.1 = 0 ∧ True :=
        Law.pr_mono _ fun T ne => ⟨(bit_cases _).resolve_right fun one => ne (by simp [Trial.value, one]), trivial⟩
    _ = (law fun c => α ⬝ᵥ c).pr (· = 0) := by
        rw [randomTrial, Law.pr_prod_and _ _ (α ⬝ᵥ · = 0) fun _ => True, Law.pr_true, mul_one, pr_law]
    _ = 1 / 2 := by simp [law_dotProduct hα, pr_unif_eq]

/-- If some gate is 1, the four sets of the right density all fail with probability at most `(5/6)⁴ < 1/2`. -/
theorem pr_trial_misses_gate (α : I → ZMod 2) {S : Finset K} (nonempty : S.Nonempty) (small : #S < 2 ^ ℓ) :
    ((randomTrial I K ℓ).pr fun T => T.value α (fun k => if k ∈ S then 1 else 0) ≠ 0) ≤ 1 / 2 := by
  have pos : #S ≠ 0 := (card_pos.2 nonempty).ne'
  let j : Fin ℓ := ⟨Nat.log 2 #S, Nat.log_lt_of_lt_pow pos small⟩
  have isolates := pr_isolates (j := j.val) (Nat.pow_log_le_self 2 pos) (Nat.lt_pow_succ_log_self one_lt_two #S)
  calc _ ≤ (randomTrial I K ℓ).pr fun T => True ∧ ∀ n, ¬#(S ∩ T.2 j n) = 1 :=
        Law.pr_mono _ fun T ne => ⟨trivial, fun n one => ne (mul_eq_zero_of_right _
          (prod_eq_zero (mem_univ j) (prod_eq_zero (mem_univ n) (by simp [inter_comm _ S, one]))))⟩
    _ = ((randomSubset K (1 / 2 ^ (j.val + 1))).pr fun Z => ¬#(S ∩ Z) = 1) ^ 4 := by
        rw [randomTrial, Law.pr_prod_and _ _ (fun _ => True) fun Z : Fin ℓ → Fin 4 → _ => ∀ n, ¬#(S ∩ Z j n) = 1, Law.pr_true,
          one_mul, Law.pr_pi_apply (A := fun _ => Fin 4 → Finset K) _ j fun Z => ∀ n, ¬#(S ∩ Z n) = 1,
          Law.pr_iid_forall _ fun Z => ¬#(S ∩ Z) = 1, Fintype.card_fin]
    _ ≤ (5 / 6) ^ 4 := pow_le_pow_left₀ (Law.pr_nonneg _ _) (by rw [Law.pr_not]; linarith) 4
    _ ≤ 1 / 2 := by norm_num

/-- The product of `t` independent trials tells whether all the bits are 0, except with probability `1 / 2 ^ t`. -/
theorem pr_trials_err (t : ℕ) (α : I → ZMod 2) {S : Finset K} (small : #S < 2 ^ ℓ) :
    (((randomTrial I K ℓ).iid (Fin t)).pr fun T =>
      ∏ n, (T n).value α (fun k => if k ∈ S then 1 else 0) ≠ if α = 0 ∧ S = ∅ then 1 else 0) ≤ 1 / 2 ^ t := by
  split_ifs with zero
  · exact (Law.pr_eq_zero _ fun T => by simp [Trial.value, zero]).trans_le (by positivity)
  · simp only [prod_ne_zero_iff, mem_univ, true_imp_iff]
    rw [Law.pr_iid_forall _ fun T : Trial I K ℓ => T.value α (fun k => if k ∈ S then 1 else 0) ≠ 0, Fintype.card_fin,
      ← one_div_pow]
    refine pow_le_pow_left₀ (Law.pr_nonneg _ _) ?_ t
    obtain input | gate := not_and_or.1 zero
    exacts [pr_trial_misses_input input _, pr_trial_misses_gate α (nonempty_iff_ne_empty.2 gate) small]

end AC0OfParities
