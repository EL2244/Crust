import QuantumOracleQueries.ClassicalGames.Rounding
import QuantumOracleQueries.ClassicalGames.Thrifty
import QuantumOracleQueries.Fakes.Circuits
import QuantumOracleQueries.Statements.Introduction
import QuantumOracleQueries.Statements.PartII
import Shared.Cryptography.Ideal.RandomOracle
import Shared.Quantum.Queries.Hybrid

/-!
# Section 7: a better bound for classical games

Given everything that the honest parties have seen, the oracle is uniform except on the `q` positions that they queried. Against
such an oracle the thrifty Eve matches the attack (`Attack.close_thriftyEve`). Neither of the two quoted results is used.
-/

noncomputable section
namespace QuantumOracleQueries
open Complexity Shared.Quantum
open Cryptography (QueryAlg)

variable {X Y In Secret Out : Type} [Fintype X] [DecidableEq X]

/-- **A classical game only fixes `q` positions.** Two attackers are close in it if they are close on every input against every
oracle that is fixed on `q` positions. -/
theorem close_experiment [Fintype Y] [Nonempty Y] {honest : Law (QueryAlg X Y (In × Secret))} {A B : In → (X → Y) → Law Out}
    {q : ℕ} {δ : ℝ} (few : ∀ P ∈ honest.support, P.AtMost q)
    (close : ∀ a (σ : List (X × Y)), σ.length ≤ q → Close δ ((fake σ).bind (A a)) ((fake σ).bind (B a))) :
    Close δ (experiment honest A) (experiment honest B) := by
  have overwritten (H G : X → Y) (asked : List X) :
      reprogram (asked.map fun i => (i, H i)) G = fun i => if i ∈ asked then H i else G i := by
    induction asked with
    | nil => simp
    | cons j asked ih => ext i; by_cases h : i = j <;> simp [ih, h]
  have givenView (A : In → (X → Y) → Law Out) : experiment honest A = honest.bind fun P => (unif (X → Y)).bind fun H =>
      ((fake (P.trace H)).bind (A (P.run H).1)).map fun answer => ((P.run H).1, (P.run H).2, answer) := by
    refine Law.ext' fun φ => (Law.ex_comm ..).trans (Law.ex_congr _ fun P => ?_)
    simp only [Law.ex_bind, Law.ex_map, ex_fake, QueryAlg.trace, overwritten]
    exact P.ex_resample fun z _ H => (A z.1 H).ex fun answer => φ (z.1, z.2, answer)
  rw [givenView, givenView]
  exact .bind_support _ fun P hP => .bind _ fun H => (close _ _ ((few P hP).length_trace_le H)).map _

/-- Query weights are `T` times the probabilities of where the algorithm is looking. -/
theorem QuantumQueryAlgorithm.queryWeight_eq (A : QuantumQueryAlgorithm X Y Out) (T : ℕ) [NeZero T] (hT : A.queries = T)
    (H : X → Y) (E : X → Prop) : A.algorithm.queryWeight (A.oracle H) (fun z => E z.1) = T * (A.look T H).pr E := by
  rw [look, Law.pr_bind, ex_unif, Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne T)),
    QueryAlgorithm.queryWeight, ← queries, hT, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ =>
    ((A.algorithm.state_isState (isIsometry_controlled fun i => A.gate_isUnitary i (H i)) t).pr_law _).symm

/-- A quantum algorithm is an attack, by the hybrid argument of the shared library. -/
def QuantumQueryAlgorithm.attack (A : QuantumQueryAlgorithm X Y Out) (T : ℕ) [NeZero T] (hT : A.queries = T) :
    Attack X Y Out where
  queries := T
  queries_pos := NeZero.pos T
  run := A.run
  look := A.look T
  hybrid H H' := by
    have unitary (H : X → Y) : IsUnitary (A.oracle H) := isIsometry_controlled fun i => A.gate_isUnitary i (H i)
    have agree : AgreeOff (A.oracle H) (A.oracle H') fun z => H z.1 ≠ H' z.1 := fun z same y => by
      by_cases h : y.1 = z.1 <;> simp [oracle, controlled_apply, h, not_not.1 same]
    have weight := A.queryWeight_eq T hT H fun i => H i ≠ H' i
    refine (A.algorithm.close_law (unitary H) (unitary H') agree).mono (le_of_eq ?_)
    rw [weight, ← queries, hT, ← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self T.cast_nonneg, mul_assoc]

/-- **Proposition 7.1.** -/
theorem classical_game_bound : ClassicalGameBound := fun _ _ _ _ _ _ _ _ _ _ T R _ _ _ A few hT =>
  close_experiment few fun a σ short => ((A a).attack T (hT a)).close_thriftyEve σ short R

/-- `Q = 4 q T² E²` queries allow `R = Q + 1` runs. The extra run brings the distance below `1 / E`, which leaves a little room
for rounding. -/
theorem thrifty_error_le {q T E Q : ℕ} (hE : 1 ≤ E) (hQ : Q = 4 * q * T ^ 2 * E ^ 2) :
    2 * T * √(q / (Q + 1 : ℕ)) + 1 / ((2 * (Q + 1) * E : ℕ) + 1) ≤ (1 / E : ℝ) := by
  have positive : (0 : ℝ) < E := Nat.cast_pos.2 hE
  have square : (2 * T * √(q / (Q + 1)) * E) ^ 2 = 1 - 2 * (1 / (2 * (Q + 1) * E) * E : ℝ) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    rw [hQ]
    push_cast
    ring
  push_cast
  refine (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one))).trans ?_
  rw [le_div_iff₀ positive, add_mul]
  linarith [two_mul_le_add_sq (2 * T * √(q / (Q + 1)) * E) 1]

/-- **The quadratic bound of the introduction.** A quantum computer carries out the thrifty Eve in polynomial time. -/
theorem quadratic_bound : QuadraticBound := by
  intro G
  have fakeable := Description.fakeable_guess G (ℕ × ℕ)
  have hT := fakeable.queries
  let Q (p : Description × List Bool × ℕ × ℕ) := 4 * p.2.2.2 * (p.1.guess G p.2.1).queries ^ 2 * p.2.2.1 ^ 2
  have hQ : PTime enc Q := by unfold Q; ptime
  obtain ⟨B, efficient, thrifty⟩ := fakeable.exists_thrifty_eve hQ (D := fun p => 2 * (Q p + 1) * p.2.2.1) (by ptime)
  refine ⟨B, efficient, fun n m S T E q A hT few hE => ⟨fun a => ?_, ?_⟩⟩
  · refine (thrifty (A.describe, List.ofFn a, E, q)).1.trans_le ?_
    have : (A.describe.guess G (List.ofFn a)).queries ≤ T := (A.queries_attack a).trans_le (max_le hT few)
    simp only [Q]
    gcongr
  · rintro game ⟨honest, fewHonest, computes⟩
    have success (A : Eavesdropper n m S) : game.success A = (experiment honest A).pr fun z => z.2.2 = z.2.1 := by
      simp only [Game.success, computes]; rfl
    rw [success, success]
    refine close_experiment fewHonest (fun a σ short => ?_) _
    let p := (A.describe, List.ofFn a, E, q)
    rw [QuantumCircuit.run_eq]
    exact (((p.1.guess G p.2.1).close_thriftyEve σ short (Q p + 1)).trans (.bind _ fun H => ((thrifty p).2 H).symm)).mono
      (thrifty_error_le hE rfl)

end QuantumOracleQueries
