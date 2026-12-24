import Shared.Cryptography.Ideal.RandomOracle
import Shared.Cryptography.Ideal.Simulation
import Shared.Probability.Birthday
import OneQuantumParty.Statements
import OneQuantumParty.Picture.Tables
import OneQuantumParty.Examples.Puzzles.Search
import OneQuantumParty.Examples.Puzzles.Steps

/-!
# Merkle's puzzles with Grover's search force n³ queries

This is the protocol of Brassard and Salvail from Section 1. The oracle has about n³ points and long values. Bob sends
the values at `n` random points. Alice finds one of these points with O(n) queries and replies with its value. The key
is the point. To find it, Eve has to invert the oracle.

Two classical parties cannot force more than O(n²) queries, so this also tests that our Alice is really quantum.
-/

noncomputable section
namespace OneQuantumParty
open Filter Function Shared.Quantum Cryptography

namespace Puzzles
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] {n m T : ℕ}

/-- The transcript when Bob's points are `xs` and Alice finds the one with the number `i`. -/
def transcript (H : X → Y) (xs : Fin n → X) (i : Fin n) : List Y := List.ofFn (H ∘ xs) ++ [H (xs i)]

/-- An Eve who finds the key can invert the oracle: the inverter chooses the other points itself. -/
theorem pr_finds_le {eve : List Y → QueryAlg X Y X} (few : ∀ t, (eve t).AtMost T) (i : Fin n) :
    ((unif (Fin n → X)).ex fun xs => (randomOracle X Y).pr fun H => (eve (transcript H xs i)).run H = xs i) ≤
      (n + T + 1) / Fintype.card X + (n + T + 1) / Fintype.card Y := by
  rw [← ex_resample i]
  refine Law.ex_le_const _ fun xs => ?_
  choose inverter queries output using fun y : Y => (HasQueries.pi fun j => HasQueries.query (xs j)).bind
    fun ys => (few (List.ofFn (update ys i y) ++ [y])).hasQueries
  refine le_trans (Law.ex_mono _ fun x => Law.pr_mono _ fun H found => congrArg H ?_)
    ((randomOracle_oneWay queries).trans_eq (by simp))
  rw [output]
  rwa [transcript, comp_update, update_self] at found

variable [NeZero n]

/-- Unless the search fails or there is a collision, both keys are the same uniform one of Bob's points. -/
theorem exists_puzzles (few : n ≤ Fintype.card X) (enough : Fintype.card X ≤ m ^ 2 * n) {q : ℕ} (hq : 2 * m + 1 ≤ q) :
    ∃ P : Protocol X Y Y X, P.steps.AtMost (q + n) ∧ ∀ E : (X → Y) → Event Y X,
      |((randomOracle X Y).ex fun H => P.prob H (E H)) - (unif (Fin n)).ex fun i => (unif (Fin n → X)).ex fun xs =>
        (randomOracle X Y).pr fun H => E H (transcript H xs i) (xs i) (xs i)| ≤
      n / Fintype.card X + n ^ 2 / Fintype.card X + Fintype.card X ^ 2 / Fintype.card Y := by
  classical
  choose A queries finds using exists_search (Y := Y) few enough
  obtain ⟨P, atMost, prob⟩ := exists_protocol A (fun ys => (queries ys).trans hq) fun xs ys y => xs (invFun ys y)
  refine ⟨P, atMost, fun E => ?_⟩
  have each (H : X → Y) (xs : Fin n → X) :
      |((A (H ∘ xs)).prob (standardOracle H) fun o => E H (List.ofFn (H ∘ xs) ++ [o.2]) o.1 (xs (invFun (H ∘ xs) o.2)))
        - (unif (Fin n)).pr fun i => E H (transcript H xs i) (xs i) (xs i)| ≤
      n / Fintype.card X + (if ¬Injective xs then 1 else 0) + if ¬Injective H then 1 else 0 := by
    by_cases distinct : Injective H ∧ Injective xs
    · have close := finds (H ∘ xs) H xs distinct.1 distinct.2 (fun _ => rfl)
        fun o => E H (List.ofFn (H ∘ xs) ++ [o.2]) o.1 (xs (invFun (H ∘ xs) o.2))
      simp only [leftInverse_invFun (distinct.1.comp distinct.2) _] at close
      simpa [distinct.1, distinct.2, transcript] using close
    · refine (abs_sub_le_of_nonneg_of_le ((A _).prob_nonneg _ _) ((A _).prob_le_one (isUnitary_standardOracle H) _)
        (Law.pr_nonneg _ _) (Law.pr_le_one _ _)).trans ?_
      have : (0 : ℝ) ≤ n / Fintype.card X := by positivity
      split_ifs <;> first | linarith | tauto
  have averaged := (randomOracle X Y).abs_ex_sub_le fun H => (unif (Fin n → X)).abs_ex_sub_le (each H)
  simp only [Law.ex_add, Law.ex_const, ← Law.pr_eq, ← prob] at averaged
  refine le_trans (le_of_eq ?_) (averaged.trans (add_le_add (add_le_add le_rfl ?_) pr_not_injective))
  · simp only [Law.pr, Law.ex_comm (unif (Fin n)), Law.ex_comm (unif (Fin n → X)) (randomOracle X Y)]
  · simpa using pr_not_injective (ι := Fin n) (α := X)

/-- With `N ≥ n³` points and at least N³ values, each of the errors is O(n³ / N). -/
theorem exists_secure (many : n ^ 3 ≤ Fintype.card X) (enough : Fintype.card X ≤ m ^ 2 * n)
    (long : Fintype.card X ^ 3 ≤ Fintype.card Y) {q : ℕ} (hq : 2 * m + 1 ≤ q) {ε : ℝ}
    (small : 9 * ((n : ℝ) ^ 3 / Fintype.card X) ≤ ε) :
    ∃ P : Protocol X Y Y X, P.steps.AtMost (q + n) ∧ 1 - ε ≤ agreement P.prob ∧
      ∀ eve party, (∀ t, (eve t).AtMost (n ^ 3)) → success P.prob eve party ≤ ε := by
  obtain ⟨P, atMost, close⟩ := exists_puzzles (Y := Y) ((Nat.le_self_pow (by norm_num) n).trans many) enough hq
  have hN : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_neZero n
  have long : (Fintype.card X : ℝ) ^ 3 ≤ Fintype.card Y := by exact_mod_cast long
  have finds := fun eve few => (unif (Fin n)).ex_le_const (pr_finds_le (X := X) (Y := Y) (T := n ^ 3) (eve := eve) few)
  generalize (Fintype.card X : ℝ) = N at *
  generalize (Fintype.card Y : ℝ) = V at *
  have power (j : ℕ) (hj : j ≤ 3) : (n : ℝ) ^ j / N ≤ n ^ 3 / N :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hn hj) (by linarith)
  have power₀ : 1 / N ≤ n ^ 3 / N := by simpa using power 0 (by norm_num)
  have power₁ : n / N ≤ n ^ 3 / N := by simpa using power 1 (by norm_num)
  have power₂ := power 2 (by norm_num)
  have pos : 0 < N := by linarith
  have nonneg : 0 ≤ 1 / N := by positivity
  have collision : N ^ 2 / V ≤ 1 / N :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) long).trans_eq (by field_simp)
  refine ⟨P, atMost, ?_, fun eve party few => ?_⟩
  · have agree := (abs_le.1 (close fun _ _ a b => a = b)).1
    simp only [Law.pr_true, Law.ex_const] at agree
    rw [agreement]
    linarith
  · have key (x : X) : party.key x x = x := by cases party <;> rfl
    have wins := (abs_le.1 (close fun H t a b => (eve t).run H = party.key a b)).2
    have lucky : ((n : ℝ) + n ^ 3 + 1) / V ≤ (n + n ^ 3 + 1) / N :=
      div_le_div_of_nonneg_left (by positivity) pos ((le_self_pow₀ hN (by norm_num)).trans long)
    have finds := finds eve few
    simp only [key, Nat.cast_pow, add_div _ _ N] at wins finds lucky
    rw [success]
    linarith

end Puzzles

/-- **The exponent is at least 3.** We take D² n³ points, for a constant `D` that depends on `ε`. -/
theorem cubic_lower_bound : CubicLowerBound := by
  intro ε hε
  obtain ⟨D, hD⟩ := exists_nat_gt (9 / ε)
  have pos : (0 : ℝ) < D := lt_trans (by positivity) hD
  have one_le : 1 ≤ D := Nat.cast_pos.1 pos
  refine ⟨2 * D + 16, (eventually_ge_atTop (D + 1)).mono fun n hn => ?_⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = D ^ 2 * n ^ 3 := ⟨_, rfl⟩
  have many : n ^ 3 ≤ N := hN ▸ Nat.le_mul_of_pos_left _ (Nat.pow_pos one_le)
  have : NeZero N := ⟨((Nat.pow_pos (Nat.pos_of_neZero n)).trans_le many).ne'⟩
  have small : 9 * ((n : ℝ) ^ 3 / N) ≤ ε := calc
    _ = 9 / (D : ℝ) ^ 2 := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      rw [hN]; push_cast; field_simp
    _ ≤ 9 / D := div_le_div_of_nonneg_left (by norm_num) pos (le_self_pow₀ (by exact_mod_cast one_le) two_ne_zero)
    _ ≤ ε := by rw [div_lt_iff₀ hε] at hD; rw [div_le_iff₀ pos]; linarith
  have short : 2 ^ (Nat.log 2 (N ^ 3) + 1) ≤ n ^ (2 * D + 16) := calc
    _ ≤ N ^ 3 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (pow_ne_zero 3 (NeZero.ne N)))
    _ ≤ (n ^ 2 * n ^ 3) ^ 3 * n := by rw [hN]; gcongr <;> omega
    _ = n ^ 16 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨P, atMost, secure⟩ := Puzzles.exists_secure (X := Fin N) (Y := Str (Nat.log 2 (N ^ 3) + 1)) (n := n)
    (m := D * n) (q := 2 * (D * n) + 15 * n) (ε := ε) (by simpa using many)
    (by rw [Fintype.card_fin, hN]; exact le_of_eq (by ring))
    (by simpa using (Nat.lt_pow_succ_log_self one_lt_two (N ^ 3)).le) (by omega) (by simpa using small)
  exact ⟨_, _, P, short, (by ring : 2 * (D * n) + 15 * n + n = (2 * D + 16) * n) ▸ atMost, secure⟩

end OneQuantumParty
