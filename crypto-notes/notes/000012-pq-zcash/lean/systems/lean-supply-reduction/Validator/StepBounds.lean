import Validator.LoopCounts
import Validator.Statement
/-! The bounds on steps under `supply`, beyond those of `LoopCounts.lean`. -/
namespace ByteValidator.StepBounds
open ParserCount LoopCounts
section
variable (c : Cfg) (N : Str → Nat)
/-- `Chain.add`, `parse` and `moves` with the count N b in place of the length of block b. -/
def addN (ch : Chain) (b : Str) : Option Chain := do
  let (m, f) ← (return (← mints ch.len, ← forms c ch.len (N b)) : Rd _).run' (← cols b)
  return ⟨ch.len + 1, ch.mints ++ m, ch.forms ++ f⟩
def parseN (bs : List Str) : Option Chain := bs.foldlM (addN c N) ⟨0, [], []⟩
def movesN (b : Str) (t : Nat) : Rd (List (List Str × List (Str × Nat))) := do
  let cb ← leb 0 5 >>= many (get 0 52); let y := val (b.take 4)
  return (← (← forms c t (N b)).mapM (·.clear c y)) ++
    [([], named (frame 31 (2 * 2 ^ 48 + 3 * 2 ^ 40 + 52 * cb.length) cb.flatten) y cb)]
theorem parseN_length : parseN c List.length = parse c := rfl
theorem movesN_length : movesN c List.length = moves c := rfl
variable {N} (l : ∀ b, b.length ≤ N b)
include l
/-- The chain and the moves of coins that the statement reads from the bytes are the same for every larger count. -/
theorem parse_count : parseN c N = parse c := by
  have : addN c N = Chain.add c := funext₂ fun ch b => Option.bind_congr fun u h =>
    congrArg (fun z => Option.bind (Prod.fst <$> z) _) (rdBlk_count (c := c) (t := ch.len) h (l b))
  rw [funext (parseN.eq_1 c N), this]; rfl
theorem moves_count {b u t} (h : cols b = some u) : movesN c N b t u = moves c b t u := forms_after h (before (t := 0)).2.1 (l b)
end
/-- Accepted blocks that do not parse count as a loss, so a refusal of the parser cannot hide one. -/
theorem unparsed_lost {V T} {Γ : Game V} {ω : Tape T} (e : Γ.report ω ≠ none) (h : Γ.chain ω = none) : Γ.Broken ω :=
  ⟨e, fun _ m => by rw [h] at m; cases m⟩
end ByteValidator.StepBounds
open ByteValidator LoopCounts StepBounds
#print axioms rdBlk_count
#print axioms leb_more
#print axioms leb_lt
#print axioms lebE_count
#print axioms tree_count
#print axioms leaves_fit
#print axioms halvings_count
#print axioms grind_more
#print axioms parse_count
#print axioms moves_count
#print axioms unparsed_lost
