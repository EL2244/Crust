import WalkingOut.Definitions.Secrets
import WalkingOut.Codes.Moves

/-! # The paper's tables and examples, computed from the definitions -/

namespace WalkingOut.Sanity
open Matrix
open LinearCode (ofGenerator)
open SearchToDecision (isReducedRowEchelon_of_pivots ofGenerator_le_iff_exists_mul)
open scoped RightActions

/-! ## The weights of the strategies -/

/-- The table of Construction 7.4. Stop_j has weight 2, but 1 at the two ends, and Relay_j has weight 2. -/
theorem weights_of_the_table (L j : ℕ) :
    (stopsAndRelays L).count (.stop j) = (if j < L then 1 else 0) + (if 1 ≤ j ∧ j ≤ L then 1 else 0) ∧
    (stopsAndRelays L).count (.relay j) = if 1 ≤ j ∧ j ≤ L then 2 else 0 := by
  unfold stopsAndRelays
  induction L with
  | zero => simp; omega
  | succ L ih =>
    simp only [List.range_succ, List.flatMap_append, List.count_append, ih]
    grind

/-- The table on the front page. On a staircase of two steps Bob has nine plans. For `a = 1` and for `a = 0`, and for
the top, the middle and the bottom, these are the numbers of plans that end there with guess 1 and with guess 0. -/
theorem nine_plans :
    let plans := Strategy.read :: stopsAndRelays 2
    let cell (a : Bool) (level : ℕ) (guess : Bool) := plans.countP fun s => s.level 2 a = level ∧ s.guess a = guess
    ([true, false].map fun a => [0, 1, 2].map fun level => (cell a level true, cell a level false)) =
      [[(1, 0), (2, 2), (2, 2)],
       [(1, 2), (2, 2), (1, 1)]] := by decide

/-! ## The cost (Section 6.2) -/

/-- At `q = 127`, `n = 600` and `λ = 28`, which gives error below `2^(-40)`, a session sends just under `2^63` codes. -/
theorem codes_sent :
    let sent := numRuns 300 28 * (1 + 301 * (1 + numMoves (ZMod 127) 600))
    15 * 2 ^ 63 ≤ 16 * sent ∧ sent ≤ 2 ^ 63 := by
  norm_num [numRuns, numMoves]

/-! ## Example 7.3 -/

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance : Fact (2 ≤ 4) := ⟨by decide⟩

/-- The mask with the given values of `π` and `γ`. The eleventh power of a permutation of four points is its inverse. -/
def mask (π : Fin 4 → Fin 4) (γ : Fin 4 → ZMod 5) (valid : ∀ j, π^[12] j = j ∧ γ j ≠ 0 := by decide) :
    Mask (ZMod 5) 4 where
  perm := ⟨π, π^[11], fun j => (valid j).1, fun j => (valid j).1⟩
  scalar j := .mk0 (γ j) (valid j).2

/-- A way to check a row reduction. Let `E` be reduced, with its pivots in the columns 0 and `p`. If the rows of a
generator matrix of `x` are combinations of the rows of `E`, then `E` is the matrix of `x`. -/
theorem reduces {x : Code (ZMod 5) 4 2} {G E : Matrix (Fin 2) (Fin 4) (ZMod 5)} (p : Fin 4)
    (generates : ofGenerator G = x.words) (increasing : StrictMono ![0, p] := by decide)
    (identity : E.submatrix id ![0, p] = 1 := by decide) (leading : ∀ r, ∀ l < ![0, p] r, E.row r l = 0 := by decide)
    (rows : G = G.submatrix id ![0, p] * E := by decide +kernel) : x.matrix = E := by
  have reduced : E.IsReducedRowEchelon := isReducedRowEchelon_of_pivots increasing identity leading
  have contained : x.words ≤ ofGenerator E := generates ▸ ofGenerator_le_iff_exists_mul.2 ⟨_, rows⟩
  refine Code.matrix_eq reduced (Submodule.eq_of_le_of_finrank_le contained ?_).symm
  exact (finrank_range_le_card _).trans_eq x.dimension.symm

/-- Example 7.3: one round and a relay, with `q = 5` and `n = 4`. -/
theorem one_round_and_a_relay :
    let A : Matrix (Fin 2) (Fin (4 - 2)) (ZMod 5) := !![2, 3; 4, 2]
    let g := mask ![2, 0, 3, 1] ![2, 1, 3, 4]
    let h := mask ![3, 2, 0, 1] ![1, 2, 2, 3]
    let g' := mask ![1, 3, 2, 0] ![4, 1, 2, 1]
    let u : MoveIndex (ZMod 5) 4 := some (1, 2, 4)
    -- The staircase.
    (baseCode A).matrix = !![1, 0, 2, 3; 0, 1, 4, 2] ∧
    (stair A 1).matrix = !![1, 0, 2, 0; 0, 1, 4, 2] ∧
    (stair A 2).matrix = !![1, 0, 2, 0; 0, 1, 4, 0] ∧
    -- Bob's request, and the correct move on it.
    (baseCode A <• g).matrix = !![1, 0, 2, 3; 0, 1, 1, 3] ∧
    correctIndex A 0 g = u ∧
    (baseCode A <• g <• move u).matrix = !![1, 0, 2, 3; 0, 1, 2, 3] ∧
    (stair A 1 <• g).matrix = !![1, 0, 2, 3; 0, 1, 2, 3] ∧
    -- What he receives and relays if `a = 1`.
    (stair A 1 <• g <• h).matrix = !![1, 3, 0, 1; 0, 0, 1, 1] ∧
    (stair A 1 <• g <• h <• g').matrix = !![1, 0, 4, 3; 0, 1, 2, 0] ∧
    -- And if `a = 0`.
    (baseCode A <• h).matrix = !![1, 0, 1, 3; 0, 1, 1, 4] ∧
    (baseCode A <• h <• g').matrix = !![1, 0, 4, 3; 0, 1, 4, 2] := by
  intro A g h g' u
  have request := Code.ofGenerator_mul (x := baseCode A) rfl g.toGL
  have moved := Code.ofGenerator_mul (x := stair A 1) rfl g.toGL
  have answer₁ := Code.ofGenerator_mul moved h.toGL
  have answer₀ := Code.ofGenerator_mul (x := baseCode A) rfl h.toGL
  exact ⟨reduces 1 rfl, reduces 1 rfl, reduces 1 rfl,
    reduces 1 request, by decide +kernel, reduces 1 (Code.ofGenerator_mul request (move u)), reduces 1 moved,
    reduces 2 answer₁, reduces 1 (Code.ofGenerator_mul answer₁ g'.toGL),
    reduces 1 answer₀, reduces 1 (Code.ofGenerator_mul answer₀ g'.toGL)⟩

end WalkingOut.Sanity
