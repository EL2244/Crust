import WalkingOut.Definitions.Codes
import WalkingOut.Definitions.Conversation

/-! # The walk on codes (Construction 7.4) -/

noncomputable section
namespace WalkingOut
open scoped RightActions

/-- Bob's `4 (L + 1)` plans: one Read, the stops and relays of the `L = k` steps, and three of Dummy. -/
abbrev BobPlan (k : ℕ) : Type := Plan (stopsAndRelays k ++ [.dummy, .dummy, .dummy])

/-- The number of runs, `N = 256 λ (L + 1)²`. -/
def numRuns (k lam : ℕ) : ℕ := 256 * lam * (k + 1) ^ 2

variable (F : Type) [Field F] (n k : ℕ)

/-- Bob's coins in one run: the matrix `A` of the base code, his plan, his masks `g_t`, and a fair coin. -/
abbrev BobCoins : Type := Matrix (Fin k) (Fin (n - k)) F × BobPlan k × (Fin (k + 1) → Mask F n) × Bool

/-- Alice's masks `h_(t,u)` in one run. -/
abbrev AliceMasks : Type := Fin (k + 1) → MoveIndex F n → Mask F n

/-- The transcript of one run: the base code, and in each round a code and a list of codes. -/
abbrev CodeTranscript : Type := Transcript (k + 1) (Code F n k) (Code F n k) (MoveIndex F n → Code F n k)

variable [Fact (k ≤ n)]

/-- One run of the walk on codes, with rounds `t = 0, ..., L`. Bob opens with the base code. In each round he masks the
code that his strategy prescribes. Alice's list has one masked code for each move: the moved request if `a = 1`, and the
base code if `a = 0`. In Read, Bob looks for a zero column in her last answer to "stay". -/
def onCodes : Conversation (k + 1) (AliceMasks F n k) (BobCoins F n k)
    (Code F n k) (Code F n k) (MoveIndex F n → Code F n k) where
  opening := fun (A, _) => baseCode A
  request t := fun ((A, plan, g, _), answers) =>
    let relayed := answers.elim (baseCode A) fun e => e (correctIndex A (before t) (g (before t)))
    plan.strategy.sends t (stair A t) relayed (baseCode A) <• g t
  answer t := fun ((a, h), x₀, y) u => (if a then y <• move u else x₀) <• h t u
  guess := fun ((_, plan, _, coin), answers) =>
    plan.strategy.guess (if plan.strategy = .dummy then coin else answers.any fun e => hasZeroColumn (e none))

/-- **The walk on codes:** the distribution of the transcript and the two keys of a session. -/
def walk [Finite F] (lam : ℕ) : Law (Outcome (Fin (numRuns k lam) → CodeTranscript F n k × Bool)) :=
  majorityVote (onCodes F n k).run (numRuns k lam)

end WalkingOut
