import OilAndVinegar.SearchToDecision.Circuit
import OilAndVinegar.SearchToDecision.Parameters
import OilAndVinegar.Statements.Steps

/-!
# Step 1: from search to decision (Section 6.2)

A distinguisher for the outputs of the secret map `Φ` lets us find the oil space of almost every instance.

* `LiftedForms` and `FixedKey`: the forms give samples of `Φ`, under a key made from a basis `U` of the oil space.
* `Hybrids`: in some row of the outputs, the distinguisher tells correct from random.
* `Guess`: a guess for an entry of `U` leaves this row correct if it is right and makes it random if it is wrong.
* `Refresh`: almost every list of samples serves for any number of calls, if each call embeds it afresh in a larger one.
* `Solver` finds all the entries in this way, and `Circuit` bounds its size.
-/

noncomputable section
namespace OilAndVinegar
open Complexity Cryptography Filter Search Shared

/-- **Lemma 6.2.** -/
theorem solver_from_distinguisher : SolverFromDistinguisher := by
  intro F _ _ _ _ type allowed
  -- With `N = n + K + v + Q`, the power `N ^ C` is to bound both the size of the solver and its loss.
  obtain ⟨size, polynomial, circuit⟩ := exists_solver_size F type
  obtain ⟨C, le_pow⟩ := PolyBounded.exists_le_pow (f := fun N => size (6 * N + repetitions F N) * 2 + failureFactor F N)
    (((polynomial.comp (by unfold repetitions; fun_prop)).mul (.const 2)).add (by unfold failureFactor; fun_prop))
  refine ⟨C, fun n o K v t k Q S columns dimension forms v_pos Q_pos D small advantage => ?_⟩
  generalize total : n + K + v + Q = N
  have N_pos : 0 < N := by omega
  replace le_pow := le_pow N (by omega)
  -- The distinguisher, or its negation, tells two adjacent hybrids apart.
  obtain ⟨flip, i, step⟩ := exists_adjacent_hybrids (type.sign : F) D (by positivity) advantage
  have gap : 4 * (1 / (4 * (N : ℝ) ^ 2)) ≤ 1 / Q / t := calc
    _ = 1 / (N : ℝ) / N := by ring
    _ ≤ _ := by have := i.pos; gcongr <;> omega
  -- The solver uses that row to test its guesses.
  obtain ⟨layout, rfl⟩ := exists_layout columns forms i
  obtain ⟨coins, rarely_fails⟩ :=
    exists_coins_failureRate_le layout (D · + flip) allowed (by positivity) (gap.trans step) dimension (repetitions F N)
  refine ⟨solver type layout (D · + flip) coins, ?_, ?_⟩
  · have flipped : HasCirc (D · + flip) (S + 1) := by simpa using small.add ((IsProj.const flip).hasCirc (s := 0))
    refine (circuit (total := 6 * N + repetitions F N) layout coins (by omega) flipped).mono ?_
    calc _ ≤ size (6 * N + repetitions F N) * (2 * (S + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N ^ C * (S + 1) := mul_assoc _ 2 (S + 1) ▸ Nat.mul_le_mul_right _ (by omega)
  · refine rarely_fails.trans ((failure_le F N_pos (by omega) (by omega) (by omega)).trans ?_)
    gcongr
    omega

/-- Lemma 6.2 read backwards, at the side `s = n + v`: if every small circuit fails often enough, then 𝒟(s, t, k) is
pseudorandom. -/
theorem Search.pseudorandom_of_hard (F : Type) [Field F] [Fintype F] [Bits F] [Faithful F] {type : FormType}
    (allowed : type.AllowedOver F) :
    ∃ C : ℕ, ∀ {n o K s t k S : ℕ}, 2 * t ≤ o → o ≤ n → 2 * k ≤ K → n < s → 0 < S →
      let b := (s + K + S) ^ C
      (∀ solver : (Fin K → Matrix (Fin n) (Fin n) F) → Fin o → Fin n → F, HasCirc solver (b * (S + 1)) →
        b * (Fintype.card F : ℝ) ^ (2 * (n : ℝ) - s) < failureRate F type solver) →
      Pseudorandom (decisionProblem (type.sign : F) s t k) S (1 / S) := by
  obtain ⟨C, solver_of⟩ := solver_from_distinguisher F type allowed
  refine ⟨C, fun {n o K s t k S} columns dimension forms fewer positive hard D small => ?_⟩
  refine le_of_not_ge fun advantage => ?_
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le fewer.le
  obtain ⟨solver, size, rarely_fails⟩ :=
    solver_of n o K v t k S S columns dimension forms (by omega) positive D small advantage
  rw [add_right_comm n K v] at size rarely_fails
  have exponent : (n : ℝ) - v = 2 * n - (n + v : ℕ) := by push_cast; ring
  exact (hard solver size).not_ge (exponent ▸ rarely_fails)

/-- **Step 1.** Lemma 6.2 is applied with `v` much larger than `n`. -/
theorem decision_from_search : DecisionFromSearch := by
  intro F _ _ _ _ type g c r K g_pos c_pos c_small allowed range hard C
  obtain ⟨C₀, pseudorandom⟩ := pseudorandom_of_hard F allowed
  -- A distinguisher of size `s ^ C` with advantage `1 / s ^ C` would give a solver of size `n ^ C₁`.
  let b (s : ℕ) : ℕ := (s + K (variablesAt c s) + s ^ C) ^ C₀
  have b_small : PolyBounded b :=
    ((PolyBounded.id.add (range.1.comp (polyBounded_variablesAt c_pos c_small))).add (PolyBounded.id.pow C)).pow C₀
  obtain ⟨C₁, solver_small⟩ := exists_le_variablesAt_pow c_small (b_small.mul (PolyBounded.id.pow C).succ)
  filter_upwards [(tendsto_variablesAt c_small).eventually (hard C₁), solver_small, variablesAt_lt c_pos c_small,
    enough_room c_pos c_small g_pos range, failure_below_threshold F c_pos c_small b_small]
    with s hard solver_small fewer room below_threshold t k t_small k_small
  obtain ⟨columns, dimension, forms⟩ := room t k t_small k_small
  -- That solver would fail less often than the assumption allows.
  exact pseudorandom columns dimension forms fewer (Nat.pow_pos (by omega)) fun solver size =>
    below_threshold.trans_lt (hard solver (size.mono solver_small))

end OilAndVinegar
