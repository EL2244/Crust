import EkexMemory.Definitions.Dialogue

/-!
# Strategies, and the short messages of a run

A strategy is a tree that says what each dialogue is about, how often Bob asks and how often Alice forces. The endings of the
dialogues lead to a leaf, where Bob decides whether to keep the run. He uses the public odds of his possible evidence to make a
right guess of 0 exactly as likely as a right guess of 1.
-/

namespace EkexMemory

/-- What Bob has privately learned. A dialogue about `v` that stays closed although he asked is evidence that Alice's bit is not
`v`. He may have no evidence, one piece or several for the bit `x`, or evidence for both bits. -/
inductive Evidence
  | nothing
  | once (x : Bool)
  | often (x : Bool)
  | both
  deriving DecidableEq, Fintype

/-- One more piece of evidence for the bit `x`. -/
def Evidence.add (x : Bool) : Evidence → Evidence
  | .nothing => .once x
  | .once y | .often y => if x = y then .often x else .both
  | .both => .both

/-- A strategy for `n` dialogues. -/
inductive Strategy : ℕ → Type
  /-- The run is discarded. -/
  | discard {n : ℕ} : Strategy n
  /-- Bob decides. `r x` says whether the leaf aims to keep runs with just one piece of evidence for `x`. -/
  | leaf (r : Bool → Bool) : Strategy 0
  /-- A dialogue, in which Bob asks with a probability that depends on his evidence. It has a subtree for each ending. -/
  | node {n : ℕ} (Q : Topic) (ask : Evidence → Chance) (closed openAsked openUnasked : Strategy n) : Strategy (n + 1)

/-! ## The public odds

Here `q` is the probability 1 / |F| that a dialogue stays closed by accident. -/

/-- The probability that a dialogue comes out open, if Alice has decoded correctly. -/
def Topic.opens (Q : Topic) (q : ℚ) (a asks : Bool) : ℚ := if a = Q.v ∧ asks then 1 - q * (1 - Q.force a) else Q.force a

/-- `w a e` is the probability of the endings so far together with the evidence `e`, if Alice's bit is `a`. -/
abbrev Odds : Type := Bool → Evidence → ℚ

namespace Odds

def initial : Odds := fun _ e => if e = .nothing then 1 else 0

def afterOpen (w : Odds) (q : ℚ) (Q : Topic) (ask : Evidence → Chance) (asked : Bool) : Odds := fun a e =>
  w a e * (if asked then (ask e).value else 1 - (ask e).value) * Q.opens q a asked

def afterClosed (w : Odds) (q : ℚ) (Q : Topic) (ask : Evidence → Chance) : Odds := fun a e =>
  w a e * (1 - (ask e).value) * (1 - Q.opens q a false) +
    (∑ e' : Evidence with e'.add (!Q.v) = e, w a e' * (ask e').value) * (1 - Q.opens q a true)

/-- The probability with which a leaf is to be reached and a right guess kept, whichever bit Alice has. -/
def target (w : Odds) (r : Bool → Bool) : ℚ :=
  let available (x : Bool) := (if r x then w x (.once x) else 0) + w x (.often x)
  min (available false) (available true)

/-- The probability that Bob keeps the run. He meets the target with repeated evidence as far as he can. -/
def keep (w : Odds) (r : Bool → Bool) : Evidence → ℚ
  | .once x => max 0 (w.target r - w x (.often x)) / w x (.once x)
  | .often x => min 1 (w.target r / w x (.often x))
  | _ => 0

end Odds

/-- The bit that the evidence points to. -/
def Evidence.guess : Evidence → Option Bool
  | .once x | .often x => some x
  | _ => none

/-! ## Playing a strategy -/

/-- How the parties hold a dialogue, given its topic and whether Bob asks. `D` is the type of its other messages. -/
abbrev Talk (D : Type) : Type := Topic → Bool → Law (D × Ending)

/-- The dialogues of a run. The ones after a discard are not held. -/
abbrev Dialogues (n : ℕ) (D : Type) : Type := Fin n → Option (D × Ending)

/-- The dialogues that a strategy prescribes, and Bob's bit, which is `none` if the run is discarded. -/
noncomputable def Strategy.play {D : Type} (q : ℚ) :
    {n : ℕ} → Strategy n → (Fin n → Talk D) → Odds → Evidence → Law (Dialogues n D × Option Bool)
  | _, .discard, _, _, _ => pure (fun _ => none, none)
  | _, .leaf r, _, w, e => (coin (w.keep r e)).map fun keep => (fun _ => none, if keep then e.guess else none)
  | _, .node Q ask closed openAsked openUnasked, talk, w, e => do
    let asks ← coin (ask e).value
    let d ← talk 0 Q asks
    let rest := match d.2 with
      | .closed => closed.play q (Fin.tail talk) (w.afterClosed q Q ask) (if asks then e.add (!Q.v) else e)
      | .opened true => openAsked.play q (Fin.tail talk) (w.afterOpen q Q ask true) e
      | .opened false => openUnasked.play q (Fin.tail talk) (w.afterOpen q Q ask false) e
      | .discard => pure (fun _ => none, none)
    rest.map fun r => (Fin.cons (some d) r.1, r.2)

/-- The eight forms of a run of `M` rounds. -/
def form (M : ℕ) (i : Fin 8) : Form := if i < 4 then ⟨M - 1, false⟩ else ⟨M, true⟩

/-- The dialogues of a run of `M` rounds, and Bob's bit. His last message says whether he has a bit. -/
noncomputable def shortMessages {F : Type} [Field F] [Fintype F] [DecidableEq F] (S : Strategy 8) (M : ℕ) (a : Bool)
    (A : Fin 8 → AliceKnows F) (B : Fin 8 → BobKnows F) : Law (Dialogues 8 (Bool × List F) × Option Bool) :=
  S.play (1 / Fintype.card F) (fun i => dialogue (form M i) a (A i) (B i)) .initial .nothing

end EkexMemory
