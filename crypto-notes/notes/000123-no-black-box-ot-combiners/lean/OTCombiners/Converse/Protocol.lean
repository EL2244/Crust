import OTCombiners.Definitions.Combiners
import OTCombiners.Converse.Scheme
import OTCombiners.Converse.Strings
/-!
# The protocol of a scheme

The runs take place in parallel, and then Bob sends the request and Alice the reply. For each run, a party's tape holds
a tape for the candidate and two more bits, from which it takes its input. A reversed run starts one message late, since
the receiver speaks first.
-/
noncomputable section
namespace OTCombiners.Converse

/-- The number of messages that carry the runs. It is even, so that Bob speaks next. -/
def rounds (s : Shape) (κ : ℕ) : ℕ := 2 * (s.messages κ + 1)

def firstTwo (l : Bitstring) : Bool × Bool := (l.getD 0 false, l.getD 1 false)

def inputLength : Party → ℕ
  | .alice => 2
  | .bob => 1

variable {m K : ℕ} {X Y : Type}

/-- From a party's view of the candidate `j`, find the sender's two bits, or the receiver's choice and output. -/
def known (O : Call m → Bitstring) (j : Fin m) (v : View) : Bool × Bool := firstTwo (v.input ++ O (j, .inr v))

@[reducible] def combinedShape (K : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (s : Shape) : Shape where
  tape κ := K * (s.tape κ + 2)
  messages κ := rounds s κ + 2
  length κ := K * s.length κ + Fintype.card X + Fintype.card Y

namespace Scheme
variable (S : Scheme m K X Y) (s : Shape) (O : Call m → Bitstring)

def start (r : Fin K) : ℕ := (S.reversed r).toNat

/-- The party's view of the run `r`, cut out of its view `V` of the whole protocol. -/
def viewOfRun (p : Party) (r : Fin K) (V : View) : View where
  κ := V.κ
  input := ((piece (s.tape V.κ + 2) r V.tape).drop (s.tape V.κ)).take (inputLength (role (S.reversed r) p))
  tape := (piece (s.tape V.κ + 2) r V.tape).take (s.tape V.κ)
  messages := ((V.messages.drop (S.start r)).take (s.messages V.κ)).map (piece (s.length V.κ) r)

def knownOfRuns (p : Party) (V : View) (r : Fin K) : Bool × Bool := known O (S.candidate r) (S.viewOfRun s p r V)

/-- The next message of the run `r`, if that run is under way. -/
def messageOfRun (p : Party) (V : View) (r : Fin K) : Bitstring :=
  if S.start r ≤ V.messages.length ∧ V.messages.length < S.start r + s.messages V.κ then
    O (S.candidate r, .inl (S.viewOfRun s p r V))
  else []

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def message (p : Party) (V : View) : Bitstring :=
  if V.messages.length < rounds s V.κ then join (s.length V.κ) (S.messageOfRun s O p V)
  else match p with
    | .bob => write (S.request (V.input.getD 0 false) (S.knownOfRuns s O .bob V))
    | .alice =>
      write (S.reply (firstTwo V.input) (S.knownOfRuns s O .alice V) (read (V.messages.getD (rounds s V.κ) [])))

/-- The combined protocol, for candidates of shape `s` that are given by the oracle `O`. -/
def protocol : OT (combinedShape K X Y s) where
  next V := fit (S.message s O (speaker V.messages.length) V)
  output V := S.output (V.input.getD 0 false) (S.knownOfRuns s O .bob V) (read (V.messages.getD (rounds s V.κ + 1) []))

end Scheme
end OTCombiners.Converse
