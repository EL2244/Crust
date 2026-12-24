import WalkingOut.Codes.Moves
import WalkingOut.SmallMemory.Parties

/-!
# What the parties have to remember

The runs take place one after another. Each has the rounds `t = 0, ..., L` of the walk and one more, in which Bob sends
his bit `κ ⊕ s` and Alice counts its vote. In every turn the speaker is given a whole set of fresh coins, and uses only
those that the walk first needs there.

The base code and the stairs can be read from the transcript. Alice never uses a mask twice. Bob uses the mask `g_t` in
round `t`, and afterwards only through the correct index, if he relays in round `t + 1`.
-/

noncomputable section
namespace WalkingOut.InSequence
open scoped RightActions
variable (F : Type) [Field F] (n k N : ℕ)

/-- Bob keeps his key bit, his plan, and the position of one entry in Alice's list. -/
abbrev BobMemory : Type := Bool × BobPlan k × MoveIndex F n

/-- Alice keeps her bit for the present run, and the number of finished runs that voted for 1. -/
abbrev AliceMemory : Type := Bool × Fin (N + 1)

/-- The fresh coins of a turn: a key bit, and the coins of both parties for one run. -/
abbrev Fresh : Type := Bool × (Bool × AliceMasks F n k) × BobCoins F n k

/-- Every message repeats the base code, and has places for a request, a list of answers and the last bit of a run.
Places that are not in use hold the base code, or zero. -/
abbrev Message : Type := Code F n k × Code F n k × (MoveIndex F n → Code F n k) × Bool

variable {F n k N} [Fact (k ≤ n)]

/-- Bob masks the code that his strategy prescribes with `g`, and keeps only the correct index. -/
def bobAsks (t : ℕ) (κ : Bool) (A : Matrix (Fin k) (Fin (n - k)) F) (plan : BobPlan k) (relayed : Code F n k)
    (g : Mask F n) : Message F n k × BobMemory F n k :=
  let x₀ := baseCode A
  ((x₀, plan.strategy.sends t (stair A t) relayed x₀ <• g, fun _ => x₀, false), (κ, plan, correctIndex A t g))

/-- Bob's turn in round `t` of a run. In round 0 he draws the base code and his plan, and in the `first` round of all he
also draws his key bit. Later he may relay the entry whose position he has kept. At the end he sends `κ ⊕ s`. -/
def bobTurn (first : Bool) (t : ℕ) : Message F n k × BobMemory F n k × Fresh F n k → Message F n k × BobMemory F n k :=
  fun ((x₀, _, answers, _), (κ, plan, index), (κ', _, A, plan', g, coin)) =>
    if t = 0 then bobAsks 0 (if first then κ' else κ) A plan' (baseCode A) (g 0)
    else if lt : t < k + 1 then bobAsks t κ x₀.rightPart plan (answers index) (g ⟨t, lt⟩)
    else
      let s := plan.strategy.guess (if plan.strategy = .dummy then coin else hasZeroColumn (answers none))
      ((x₀, x₀, fun _ => x₀, κ ^^ s), (κ, plan, index))

/-- Alice's turn in round `t` of a run. She draws her bit in round 0, and answers each request with fresh masks. At the
end she has nothing to add to the message, and counts the vote `b ⊕ a`. -/
def aliceTurn (t : ℕ) : Message F n k × AliceMemory N × Fresh F n k → Message F n k × AliceMemory N :=
  fun ((x₀, y, blank, b), (a, votes), (_, (a', h), _)) =>
    let a := if t = 0 then a' else a
    if lt : t < k + 1 then ((x₀, y, (onCodes F n k).answer ⟨t, lt⟩ ((a, h), x₀, y), b), (a, votes))
    else ((x₀, y, blank, b), (a, .ofNat _ (votes + if b ^^ a then 1 else 0)))

variable (F n k N) in
/-- The two parties, who carry out `N` runs of `k + 2` rounds each. -/
def parties : Parties (Fresh F n k) (Message F n k) (BobMemory F n k) (AliceMemory N) where
  start :=
    let blank := (baseCode 0, baseCode 0, fun _ => baseCode 0, false)
    { messages := (blank, blank), bob := (false, 0, none), alice := (false, 0) }
  bob r := bobTurn (r = 0) (r % (k + 2))
  alice r := aliceTurn (r % (k + 2))
  bobKey := fun (κ, _) => κ
  aliceKey := fun (_, votes) => N < 2 * votes.val

end WalkingOut.InSequence
