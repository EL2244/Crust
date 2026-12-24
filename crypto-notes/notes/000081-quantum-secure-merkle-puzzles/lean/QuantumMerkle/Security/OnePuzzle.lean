import QuantumMerkle.Statements
import QuantumMerkle.Security.PuzzleOperator
import QuantumMerkle.Quantum.Guessing
import QuantumMerkle.Quantum.Search
import Shared.Probability.Part
import Shared.Quantum.Algorithms.Classical

/-! # One puzzle costs about `m` queries

Given the puzzle, the table has the planted distribution. There the operator of the puzzle starts near `1` and loses at most
`34 / m` in a query. It must be near `0` before a solution is known with its entries, so a solution is hard to find. It is also an
adversary matrix for the key. The proof of Theorem 1.1 composes these operators and does not use the bounds of this file. -/

noncomputable section
namespace QuantumMerkle
open Complexity Cryptography Shared.Quantum
open scoped ComplexOrder

namespace Setup
variable {ℓ : ℕ} (S : Setup ℓ) (i : S.Position (depth ℓ))

/-! ## Sampling the puzzle first -/

open Classical in
/-- The oracle in which table `i` is `F`, and the maker's solution `z` has the puzzle's tag and the key `K`. Elsewhere it
is `G`. -/
def oracleFor (G : S.Point → Entry ℓ) (puzzle : S.Puzzle) (F : S.Table (depth ℓ)) (z : S.Tuple (depth ℓ)) (K : Entry ℓ) :
    S.Point → Entry ℓ
  | .table j p => if j = i then F p else G (.table j p)
  | .tag j C => if j = some i ∧ C = S.restrict F z ∧ S.targetsOf C = puzzle.1 then puzzle.2 else G (.tag j C)
  | .key j C => if j = some i ∧ C = S.restrict F z ∧ S.targetsOf C = puzzle.1 then K else G (.key j C)

theorem innerTable_oracleFor (G puzzle F z K) : S.innerTable (S.oracleFor i G puzzle F z K) i = F := funext fun _ => ite_eq_left rfl

/-- The table, the tag and the key are independent, and may be written into an unrelated function. -/
theorem ex_make_eq (φ : (S.Point → Entry ℓ) → S.Puzzle × Entry ℓ → ℝ) (z : S.Tuple (depth ℓ)) :
    ((randomOracle S.Point (Entry ℓ)).ex fun H => φ H (S.make H (some i) (S.innerTable H i) z)) =
      (unif _).ex fun F => (unif _).ex fun G => (unif _).ex fun tag => (unif _).ex fun K =>
        φ (S.oracleFor i G (S.targetsOf (S.restrict F z), tag) F z K) ((S.targetsOf (S.restrict F z), tag), K) := by
  have injective : (Point.table (S := S) i).Injective := fun _ _ eq => (Point.table.inj eq).2
  have redraw (x : S.Point) (ψ : (S.Point → Entry ℓ) → ℝ) :=
    (ex_unif_comp (law_update (K := fun _ => Entry ℓ) x) ψ).symm.trans (ex_unif_pair _)
  refine ((ex_unif_comp (law_extend injective) _).symm.trans (ex_unif_pair _)).trans ?_
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun F => (redraw (.key (some i) (S.restrict F z)) _).trans <|
    (redraw (.tag (some i) (S.restrict F z)) _).trans ?_
  refine Law.ex_congr _ fun G => Law.ex_congr _ fun tag => Law.ex_congr _ fun K => ?_
  dsimp only
  generalize written : Function.extend (Point.table i) F _ = H
  obtain rfl : H = S.oracleFor i G (S.targetsOf (S.restrict F z), tag) F z K := by
    subst written
    funext x
    by_cases inside : ∃ p, Point.table i p = x
    · obtain ⟨p, rfl⟩ := inside
      exact (injective.extend_apply ..).trans (ite_eq_left rfl).symm
    · rw [Function.extend_apply' _ _ _ inside]
      cases x <;> simp only [oracleFor, Function.update_apply] <;> grind
  rw [innerTable_oracleFor]
  simp [make, oracleFor]

/-- To bound a mean over the making of puzzle `i`, fix the puzzle and draw only the key and a planted table. -/
theorem ex_make_le {φ : (S.Point → Entry ℓ) → S.Puzzle × Entry ℓ → ℝ} {c : ℝ}
    (bound : ∀ G (puzzle : S.Puzzle) (choice : S.Table (depth ℓ) → S.Tuple (depth ℓ)), ((unif (Entry ℓ)).ex fun K =>
      (S.planted puzzle.1).ex fun F => φ (S.oracleFor i G puzzle F (choice F) K) (puzzle, K)) ≤ c) :
    ((randomOracle S.Point (Entry ℓ)).ex fun H => (law (S.make H (some i) (S.innerTable H i))).ex (φ H)) ≤ c := by
  obtain ⟨ν, reversed⟩ := S.exists_reverse_sampling
  have same := congrArg (Law.ex · fun r => (unif _).ex fun G => (unif _).ex fun tag => (unif _).ex fun K =>
    φ (S.oracleFor i G (r.1, tag) r.2.1 r.2.2 K) ((r.1, tag), K)) reversed
  simp only [Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair, Law.ex_comm (S.planted _) (unif _)] at same ⊢
  rw [Law.ex_comm, Law.ex_congr _ (S.ex_make_eq i φ), Law.ex_comm, ← same]
  exact ν.ex_le_const fun v => Law.ex_le_const _ fun G => Law.ex_le_const _ fun tag => bound G (v.1, tag) v.2

/-! ## Every query moves the operator by at most `34 / m`

A query to a tag or a key matters only if it names a solution with its entries, and there the operator nearly vanishes. -/

variable (large : 12 ≤ ℓ) (G : S.Point → Entry ℓ) (puzzle : S.Puzzle) (choice : S.Table (depth ℓ) → S.Tuple (depth ℓ))

/-- A query either reads the table, or has a fixed answer unless a certain solution occurs in the table. -/
theorem oracleFor_cases (x : S.Point) : (∃ p, ∀ F z K, S.oracleFor i G puzzle F z K x = F p) ∨
    ∃ C, ∀ F z K, ¬(S.targetsOf C = puzzle.1 ∧ S.OccursIn C F) → S.oracleFor i G puzzle F z K x = G x := by
  cases x with
  | table j p =>
    by_cases same : j = i
    · exact .inl ⟨p, fun _ _ _ => ite_eq_left same⟩
    · exact .inr ⟨0, fun _ _ _ _ => ite_eq_right same⟩
  | tag j C | key j C => exact .inr ⟨C, fun _ _ _ no => ite_eq_right fun ⟨_, eq, solves⟩ => no ⟨solves, eq ▸ fun _ => rfl⟩⟩

private theorem four_div_sq_le : 4 * (1 / (2 ^ ℓ) ^ 2) ≤ (34 : ℝ) / 2 ^ ℓ := by
  rw [mul_one_div]
  gcongr ?_ / ?_
  · norm_num
  · exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero

include large in
theorem movesAtMost_oracleFor (K : Entry ℓ) (x : S.Point) :
    MovesAtMost (fun F => S.oracleFor i G puzzle F (choice F) K x) (S.puzzleOperator puzzle.1) (34 / 2 ^ ℓ) := by
  obtain ⟨p, reads⟩ | ⟨C, fixed⟩ := S.oracleFor_cases i G puzzle x
  · simpa only [reads] using S.movesAtMost_puzzleOperator puzzle.1 p
  · refine (movesAtMost_of_const_outside (S.isEffect_puzzleOperator _).posSemidef.isHermitian _ fun F => fixed F _ K).mono ?_
    linarith [S.opNorm_puzzleOperator_mul_proj_le puzzle.1 large C, four_div_sq_le (ℓ := ℓ)]

include large in
/-- The operator of the puzzle is an adversary matrix for telling two values of its key apart. -/
theorem isAdversaryMatrix_puzzleOperator (K : F2 → Entry ℓ) :
    IsAdversaryMatrix (S.planted puzzle.1) (fun F c => S.oracleFor i G puzzle F (choice F) (K c)) (leaves ℓ / 2 ^ ℓ) (34 / 2 ^ ℓ)
      (S.puzzleOperator puzzle.1) := by
  refine .of_movesAtMost (S.isEffect_puzzleOperator _) (S.le_meanIn_puzzleOperator _ large) fun x => ?_
  obtain ⟨p, reads⟩ | ⟨C, fixed⟩ := S.oracleFor_cases i G puzzle x
  · simpa only [reads] using (S.movesAtMost_puzzleOperator puzzle.1 p).flip
  · exact (movesAtMost_flip_of_const_outside (S.isEffect_puzzleOperator _).posSemidef.isHermitian
      (S.opNorm_puzzleOperator_mul_proj_le _ large C) fun r => fixed r.1 _ _).mono four_div_sq_le

/-! ## The bounds -/

include large in
/-- **The end of Section 5.3.** With `T` queries to a planted table, an algorithm outputs a solution together with its entries
with probability at most `(34 T + k + 1) / m`. -/
theorem ex_prob_solution_le (s : Targets S.Label (depth ℓ))
    (A : QueryAlgorithm (S.Position (depth ℓ) × Entry ℓ) (S.Candidate (depth ℓ))) :
    ((S.planted s).ex fun F => A.prob (standardOracle F) fun C => S.targetsOf C = s ∧ S.OccursIn C F) ≤
      (34 * A.queries + leaves ℓ + 1) / 2 ^ ℓ := by
  refine (ex_prob_correct_le (H := fun F => F) (S.isEffect_puzzleOperator s) (S.le_meanIn_puzzleOperator s large)
    (S.movesAtMost_puzzleOperator s) (S.opNorm_puzzleOperator_mul_proj_le s large) A).trans ?_
  have two : (2 : ℝ) ≤ 2 ^ ℓ := le_self_pow₀ one_le_two (by omega)
  have : 2 * (1 / (2 ^ ℓ) ^ 2) ≤ (1 : ℝ) / 2 ^ ℓ := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ (leaves ℓ : ℝ) / 2 ^ ℓ + 34 / 2 ^ ℓ * A.queries + 1 / 2 ^ ℓ := by linarith
    _ = _ := by ring

/-- With `k` more queries, an algorithm that finds a solution finds its entries too. -/
theorem exists_algorithm_with_entries (s : Targets S.Label (depth ℓ))
    (A : QueryAlgorithm (S.Point × Entry ℓ) (S.Tuple (depth ℓ))) :
    ∃ B : QueryAlgorithm (S.Point × Entry ℓ) (S.Candidate (depth ℓ)), B.queries ≤ A.queries + leaves ℓ ∧
      ∀ H, A.prob (standardOracle H) (· ∈ S.list (S.innerTable H i) s) =
        B.prob (standardOracle H) fun C => S.targetsOf C = s ∧ S.OccursIn C (S.innerTable H i) := by
  have : Nonempty S.Point := ⟨.table i i⟩
  have unitary (H : S.Point → Entry ℓ) := isUnitary_standardOracle H
  have reads (z : S.Tuple (depth ℓ)) : HasQueryAlgorithm (fun H : S.Point → Entry ℓ => standardOracle H)
      (fun H => .pure (S.restrict (S.innerTable H i) z)) (leaves ℓ) :=
    ((HasQueryAlgorithm.pi unitary fun j => (HasQueryAlgorithm.read (fun H => H) (Point.table i (j, z j))).map (z j, ·)).congr
      fun H => Law.pi_pure (S.restrict (S.innerTable H i) z)).mono (mul_one _).le
  obtain ⟨B, queries, outputs⟩ := (A.hasQueryAlgorithm unitary).bind unitary reads
  refine ⟨B, queries, fun H => ?_⟩
  rw [outputs, ← A.pr_law (unitary H)]
  refine .trans (Law.pr_congr _ fun z => ?_) (Law.pr_map _ (S.restrict (S.innerTable H i)) _).symm
  simp [list, OccursIn, restrict]

end Setup

theorem one_solution_is_hard : OneSolutionIsHard := by
  refine fun ℓ large S i T A budget => S.ex_make_le i fun G puzzle choice => Law.ex_le_const _ fun K => ?_
  obtain ⟨B, queries, same⟩ := S.exists_algorithm_with_entries i puzzle.1 (A puzzle)
  have := le_leaves large
  have := budget puzzle
  simp only [same]
  simp only [Setup.innerTable_oracleFor]
  calc _ ≤ (leaves ℓ : ℝ) / 2 ^ ℓ + 34 / 2 ^ ℓ * B.queries + 2 * (1 / (2 ^ ℓ) ^ 2) :=
        ex_prob_correct_le (S.isEffect_puzzleOperator _) (S.le_meanIn_puzzleOperator _ large)
          (S.movesAtMost_oracleFor i large G puzzle choice K) (S.opNorm_puzzleOperator_mul_proj_le _ large) B
    _ ≤ (T + leaves ℓ : ℝ) / 2 ^ ℓ + 34 / 2 ^ ℓ * (T + leaves ℓ) + (T + leaves ℓ) * (1 / 2 ^ ℓ) := by
        gcongr ?_ / _ + _ * ?_ + ?_ * (1 / ?_)
        iterate 3 · norm_cast; omega
        exact le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero
    _ = _ := by ring

theorem one_puzzle_is_hard : OnePuzzleIsHard := by
  refine fun ℓ large S i T A budget => S.ex_make_le i fun G puzzle choice => ?_
  have k : (1 : ℝ) ≤ leaves ℓ := Nat.one_le_cast.2 Nat.one_le_two_pow
  have few : ((A puzzle).queries : ℝ) ≤ T := Nat.cast_le.2 (budget puzzle)
  have T0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have long : (2 : ℝ) ^ ℓ ≤ 2 ^ entryBits ℓ := by
    have := pow_le_card_entry large (e := 1) (by norm_num)
    rw [pow_one, card_entry] at this
    exact_mod_cast this
  -- Each term of the bound is at most a constant times `x = (T + k) / m`.
  rw [mul_div_assoc]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (T + leaves ℓ) / 2 ^ ℓ := ⟨_, rfl⟩
  have start : (leaves ℓ : ℝ) / 2 ^ ℓ ≤ x := by rw [hx]; gcongr ?_ / _; linarith
  have moves : ((A puzzle).queries : ℝ) / 2 ^ ℓ ≤ x := by rw [hx]; gcongr ?_ / _; linarith
  have luck : (1 : ℝ) / 2 ^ entryBits ℓ ≤ x := by rw [hx]; gcongr ?_ / ?_; linarith
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) luck
  rw [← hx]
  rcases le_total 1 (34 * x) with trivial | small
  · exact Law.ex_le_const _ fun K => Law.ex_le_const _ fun F =>
      ((A puzzle).prob_le_one (isUnitary_standardOracle _) _).trans (by linarith)
  refine (ex_prob_key_le (H := fun F => S.oracleFor i G puzzle F (choice F))
    (S.isAdversaryMatrix_puzzleOperator i large G puzzle choice) (by positivity) (by positivity)
    ⟨by linarith, small⟩ (A puzzle) (by rw [div_mul_eq_mul_div, mul_div_assoc]; linarith)).trans ?_
  linarith [mul_le_mul (add_le_add start (le_refl (34 * x))) Real.exp_one_lt_d9.le (Real.exp_pos 1).le (by linarith)]

end QuantumMerkle
