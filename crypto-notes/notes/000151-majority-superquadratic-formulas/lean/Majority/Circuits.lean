import Majority.Statements.Circuits
import Majority.Circuits.NotGates
import Majority.Circuits.Alternation
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-!
# Monotone circuits for majority need about (n log log n) / 2 gates (Sections 15 to 17.1)

A monotone gate changes only once as variables are added, so in a circuit of size c n many variables are quiet: adding
them changes at most c gates.

* `Histories`: a variable is often quiet after a bounded part of its past has been added to any starting set.
* `RandomInput` and `QuietInput`: so many variables are quiet at one input, just below the threshold.
* `Spreading` and `Subcubes`: their effects do not meet, so the output does not notice when they cross the threshold.

`NotGates` and `Alternation` are the two ways of limiting how often a gate changes. The histories have size doubly
exponential in c, and the argument works as long as that is less than a power of n.

We depart from the paper in small ways. Its condition that few steps of a chain change a NOT gate becomes a monotone
function, the stage, which in Markov's lemma is a binary counter. The starting set is extended greedily, not by a random
number of trials. We keep the variables with small neighbourhoods, where the paper counts adjacent pairs. And the bound
on the size of a history, and with it η(c), is a little smaller.
-/

namespace Majority
open Complexity Filter Finset Real Circuits

/-- A threshold function is not constant on a subcube that straddles the threshold. -/
theorem IsGapThreshold.not_constantOn {n k ℓ μ : ℕ} {κ : Type} {f : BoolFn (Fin n)} (hf : IsGapThreshold f k ℓ) (gap : ℓ ≤ μ)
    {C : Circuit (Fin n) κ} {w : Node C} (output : ∀ S, Circuits.val C w S = f (point S)) {lo hi : Finset (Fin n)}
    (straddles : Straddles k μ lo hi) : ¬ConstantOn C w lo hi := fun constant => by
  obtain ⟨sub, bottom, top⟩ := straddles
  have h := constant.eq subset_rfl sub subset_rfl
  rw [output, output, (hf (point lo)).2 (by rw [ones_point]; omega), (hf (point hi)).1 (by rw [ones_point]; omega)] at h
  cases h

/-- If σ ≤ c (n - k) is possible only for k < η(c) μ, then σ / (n - k) is about log log (k / μ) or more. -/
theorem loglog_le_of_no_room {n k μ σ : ℕ} (hμ : 0 < μ) (hk : 4 * μ ≤ k) (hn : k < n)
    (h : ∀ c, 0 < c → σ ≤ c * (n - k) → ¬η c * μ ≤ k) :
    (n - k : ℝ) * (logb 2 (logb 2 (k / μ)) - 2 * logb 2 (logb 2 (logb 2 (k / μ))) - 10) ≤ σ := by
  obtain ⟨c, hc, upper, lower⟩ : ∃ c, 0 < c ∧ σ ≤ c * (n - k) ∧ c * (n - k) ≤ σ + (n - k) :=
    ⟨σ / (n - k) + 1, Nat.succ_pos _, by rw [mul_comm]; exact (Nat.lt_mul_div_succ σ (by omega)).le,
      by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _⟩
  have μ0 : (0 : ℝ) < μ := Nat.cast_pos.2 hμ
  have c1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have four : (2 : ℝ) ^ 2 ≤ k / μ := (le_div_iff₀ μ0).2 (by exact_mod_cast hk)
  have ratio : (k / μ : ℝ) ≤ 2 ^ (2 ^ (c + 9) * c ^ 2) := (div_le_iff₀ μ0).2 <| by
    exact_mod_cast (not_le.1 (h c hc upper)).le.trans
      (Nat.mul_le_mul_right μ ((Nat.le_mul_of_pos_left _ (by omega)).trans (η_le hc)))
  have two : 2 ≤ logb 2 (k / μ) := (le_logb_iff_pow_le (k := 2) one_lt_two (by linarith)).2 four
  have once := (logb_le_iff_le_pow one_lt_two (by linarith)).2 ratio
  have twice := logb_le_logb_of_le one_lt_two (by linarith) once
  push_cast at twice
  rw [logb_mul (by positivity) (by positivity), logb_two_two_pow, logb_pow] at twice
  have one : 1 ≤ logb 2 (logb 2 (k / μ)) := one_le_logb one_lt_two two
  generalize logb 2 (logb 2 (k / μ)) = d at *
  have solved : d - 2 * logb 2 d - 10 ≤ c - 1 := by
    push_cast at twice
    rcases le_total (c : ℝ) d with le | le
    · linarith [logb_le_logb_of_le one_lt_two (by linarith) le]
    · linarith [logb_nonneg one_lt_two one]
  replace lower : (c * (n - k : ℕ) : ℝ) ≤ σ + (n - k : ℕ) := by exact_mod_cast lower
  rw [← Nat.cast_sub hn.le]
  linarith [mul_le_mul_of_nonneg_left solved (Nat.cast_nonneg (n - k))]

/-- **Theorem 17.1.** -/
theorem threshold_circuit_bound : ThresholdCircuitBound := by
  intro n k ℓ ν f C hf basis few computes μ d hℓ hk hn
  have gap : ℓ ≤ μ := le_max_left _ _
  obtain ⟨out, output⟩ := exists_node_of_computes C computes
  refine loglog_le_of_no_room (by omega) hk (by omega) fun c hc size room => ?_
  have whole : IsSubcircuit C univ := fun _ _ _ i _ => mem_univ i
  have markov : FewStages C univ ∅ univ μ := fewStages_of_few (Z := notGates C) basis whole
    (fun j hj => ⟨mem_univ j, mem_notGates.1 hj⟩) (fun _ _ neg h => (h (mem_notGates.2 neg)).elim)
    (by rw [card_notGates]; exact le_max_of_le_right (Nat.pow_le_pow_right two_pos few))
  obtain ⟨lo, hi, -, -, straddles, constant⟩ := markov.exists_constant_subcube (W := {out}) (k := k) basis whole
    (fun _ _ j _ => mem_univ j) hc (by omega) (by simp; omega) size (empty_subset _) (by simp; omega)
    (by simpa using room) (by omega)
  exact hf.not_constantOn gap output straddles (constant out (mem_singleton_self _))

/-- **Theorem 17.2.** -/
theorem alternation_bound : AlternationBound := by
  intro n k ℓ f C hf binary computes d hℓ hk hn
  obtain ⟨out, output⟩ := exists_node_of_computes C computes
  rw [← Nat.cast_sum]
  refine loglog_le_of_no_room hℓ hk (by omega) fun c hc budget room => ?_
  obtain ⟨lo, hi, straddles, constant⟩ :=
    exists_constant_subcube_of_alternation (W := {out}) binary hc hℓ (by simpa using hℓ) budget (by simp; omega) room (by omega)
  exact hf.not_constantOn le_rfl output straddles (constant out (mem_singleton_self _))

/-- **Theorem 1.3.** Majority is the threshold ⌊n/2⌋ + 1, to which Theorem 17.1 applies with a gap of 2. -/
theorem monotone_circuit_bound : MonotoneCircuitBound := by
  intro ε hε
  rcases le_total (1 / 2) ε with trivial | small
  · filter_upwards [show ∀ᶠ n : ℕ in atTop, 0 ≤ logb 2 (logb 2 n) by growth] with n hn size _
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) n.cast_nonneg) hn).trans size.cast_nonneg
  have eventually : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ 4 ≤ logb 2 n ∧ 2 / ε ≤ n ∧
      logb 2 (logb 2 (logb 2 n)) + 6 ≤ ε / 2 * logb 2 (logb 2 n) := by growth
  filter_upwards [eventually] with n ⟨n16, log4, large, error⟩
  rintro size ⟨C, monotone, hsize, computes⟩
  have none : negations C = 0 := by
    rw [← card_notGates, card_eq_zero, eq_empty_iff_forall_notMem]
    exact fun j hj => (monotone j).elim (fun h => by cases congrArg Gate.arity (h.symm.trans (mem_notGates.1 hj)))
      fun h => by cases congrArg Gate.arity (h.symm.trans (mem_notGates.1 hj))
  have bound := threshold_circuit_bound n (n / 2 + 1) 2 0 (majority n) C (fun x => by simp [majority]; omega)
    (fun j => .inl (monotone j)) none.le ⟨(), fun x => by rw [computes]⟩
  rw [show max 2 (2 ^ 0) = 2 from rfl] at bound
  refine le_trans (le_trans ?_ (bound one_le_two (by omega) (by omega))) (Nat.cast_le.2 hsize)
  -- Here k / 2 lies between n / 4 and n, so d is within 1 of log log n.
  have lower : (n : ℝ) ≤ 2 * (n / 2 + 1 : ℕ) := by norm_cast; omega
  have upper : (2 * (n / 2 + 1 : ℕ) : ℝ) ≤ n + 2 := by norm_cast; omega
  have n0 : (16 : ℝ) ≤ n := by exact_mod_cast n16
  generalize ((n / 2 + 1 : ℕ) : ℝ) = k at *
  push_cast
  have half : logb 2 n / 2 ≤ logb 2 (k / 2) := by
    have h := logb_le_logb_of_le one_lt_two (x := n / 2 ^ 2) (y := k / 2) (by positivity) (by linarith)
    rw [logb_div (by positivity) (by positivity), logb_two_two_pow] at h
    push_cast at h; linarith
  have above := logb_le_logb_of_le one_lt_two (by linarith) half
  rw [logb_div (by positivity) two_ne_zero, logb_self_eq_one one_lt_two] at above
  have below := logb_le_logb_of_le one_lt_two (logb_pos one_lt_two (by linarith)) <|
    logb_le_logb_of_le one_lt_two (by linarith) (logb_le_logb_of_le one_lt_two (x := k / 2) (y := n) (by linarith) (by linarith))
  have loglog : 0 ≤ logb 2 (logb 2 n) := logb_nonneg one_lt_two (by linarith)
  calc _ ≤ (1 - ε) / 2 * n * ((1 - ε) * logb 2 (logb 2 n)) := by
        linarith [show 0 ≤ ε ^ 2 * n * logb 2 (logb 2 n) by positivity]
    _ ≤ _ := mul_le_mul (by linarith [(div_le_iff₀ hε).1 large]) (by linarith) (mul_nonneg (by linarith) loglog) (by linarith)

end Majority
