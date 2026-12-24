import WalkingOut.Statements
import WalkingOut.ComputationalWalks
import WalkingOut.Oracle.Eve.Circuits
import WalkingOut.Oracle.WalkExists.Parameters
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# An oracle against a constant number of messages (Section 10)

**The oracle** (folders `Forest` and `Construction`) has a random forest for each length `ℓ`, in which every string is
the random name of a node. Masking or moving a string passes to a child. A move is correct with probability `p`, and
after an incorrect one the node is dead. The oracle says whether a string has height at most `t`, but the question costs
`p^(-t)`, about as much as carrying the string to the bottom by luck. For its definition read `Forest/Definitions`,
which says how it differs from the paper's, and then `Walk`, `Gates` and `AllLengths` in `Construction`.

**The walk exists** (folder `WalkExists`), because a random child looks like the top of a separate tree
(`DetachedGame`), and near the top of the staircase nobody can afford to read a height (`HighTop`).

**Short protocols are broken** (folder `Eve`). A party can read only small heights, and in one turn it cannot carry a
string far down. So the only strings that matter in the last message are near the bottom, those in the message before
are a few steps higher, and so on. Eve reads all of these heights. The other strings are no more than random names, and
she deals with them as with a random oracle, by learning those that the sender is likely to hold. For a constant number
of messages, her cost is polynomial.

Both halves are first proved on average over the oracle, even when a few of its cells are fixed. Lemma 10.4
(`Forest.advice_lemma`) turns that into a bound for almost every oracle, which is strong enough for a union bound over
all circuits. The halves end in `WalkExists/Parameters` and `Eve/Circuits`. The folder `Tools` has general facts about
queries, circuits and probability.

The attack is the longest part. The paper's five steps are in these files of `Eve`, and `OnAverage` joins them.

1. The parties are independent given Eve's view: `Ideal/GivenTheView`, about the experiment of `Ideal/Experiment`.
2. Intersection queries are rare: `Ideal/Stages` and `Ideal/Intersections`.
3. The two tapes make one random oracle: `Ideal/Repeats`, `Coupling/TwoTapes` and `Coupling/Merging`.
4. Without a drop, heights are answered truly: `Coupling/Beliefs` and `Coupling/TrueAnswers`.
5. So the ideal experiment is a real session: `Coupling/SameSession`.
-/

namespace WalkingOut
open Asymptotics Filter Oracle

/-- **Theorem 10.3 (no constant number of messages).** -/
theorem no_constant_number : Statements.NoConstantNumber := by
  intro R α κ pos steps coins moves longCoins deep
  have admissible : Admissible R α κ := ⟨pos, steps, coins, moves, longCoins, deep⟩
  -- The function `H` that does Eve's computation is chosen first, so it knows nothing of the forests `x`.
  obtain ⟨H, c, part_b⟩ := (forests R α κ).ae_broken
  -- Both parts hold almost surely, so some choice of the forests has both.
  obtain ⟨x, walk, broken⟩ := ((admissible.ae_walk H).and part_b).exists
  exact ⟨(forests R α κ).oracle x H, c, ⟨_, _, _, _, walk⟩, broken⟩

/-- A logarithm times an unbounded factor is `ω(log ℓ)`. -/
theorem superLog_log_mul {f : ℕ → ℕ} (unbounded : Tendsto f atTop atTop) :
    SuperLog fun ℓ => (Nat.log 2 ℓ + 1) * f ℓ := by
  have log : (fun ℓ : ℕ => Real.log ℓ) =O[atTop] fun ℓ => (Nat.log 2 ℓ + 1 : ℝ) := by growth
  have one : (fun _ => (1 : ℝ)) =o[atTop] fun ℓ => (f ℓ : ℝ) := by simpa [tendsto_natCast_atTop_iff] using unbounded
  simpa [SuperLog] using log.mul_isLittleO one

/-- **Many messages suffice, and no constant number does.** Take `κ = ℓ + 1` and `α = ⌊log ℓ⌋ + 1`, so that a move is
correct with probability about `1 / ℓ`. -/
theorem oracle_separation : Statements.OracleSeparation := by
  intro R pos steps unbounded
  have moves : PolyBounded fun ℓ => 2 ^ (Nat.log 2 ℓ + 1) := .const_pow 2 1 (by simp)
  have longCoins : SuperLog fun ℓ => ℓ + 1 := by unfold SuperLog; growth
  have deep : SuperLog fun ℓ => (Nat.log 2 ℓ + 1) * (R ℓ - 1) :=
    superLog_log_mul ((tendsto_sub_atTop_nat 1).comp unbounded)
  obtain ⟨O, c, ⟨_, _, _, W, walk, -⟩, broken⟩ :=
    no_constant_number R (fun ℓ => Nat.log 2 ℓ + 1) (fun ℓ => ℓ + 1) (by simpa using pos) steps (by fun_prop) moves
      longCoins deep
  exact ⟨O, ⟨_, _, _, _, W, walk⟩, computational_walks_give_agreement _ _ _ _ _ _ W walk,
    no_agreement_of_broken (c := c) broken⟩

end WalkingOut
