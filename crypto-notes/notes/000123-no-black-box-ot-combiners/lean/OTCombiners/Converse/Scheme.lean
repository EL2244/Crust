import OTCombiners.Background.Protocols
/-!
# One transfer from several random ones

The combiner first runs the candidates on uniformly random inputs, and then needs only a request from Bob and a reply
from Alice, both of constant length. A *scheme* describes this last part. It involves no security parameter and no
probability.
-/
namespace OTCombiners.Converse

/-- The inputs of one transfer: the sender's two bits and the receiver's choice. -/
abbrev Transfer := (Bool → Bool) × Bool

namespace Transfer
variable (x : Transfer)

/-- After an ideal transfer the sender knows her two bits, and the receiver knows his choice and his output. -/
def knownTo : Party → Bool × Bool
  | .alice => (x.1 false, x.1 true)
  | .bob => (x.2, x.1 x.2)

def hiddenFrom : Party → Bool
  | .alice => x.2
  | .bob => x.1 (!x.2)

/-- Flip the bit that is hidden from a party. -/
def flip : Party → Transfer
  | .alice => (x.1, !x.2)
  | .bob => (fun b => x.1 b ^^ b ^^ x.2, x.2)

/-- A party's input, as it appears in its view. -/
def input : Party → Bitstring
  | .alice => [x.1 false, x.1 true]
  | .bob => [x.2]

@[simp] theorem knownTo_flip (p : Party) : (x.flip p).knownTo p = x.knownTo p := by cases p <;> simp [flip, knownTo]
@[simp] theorem input_flip (p : Party) : (x.flip p).input p = x.input p := by cases p <;> rfl

@[simp] theorem hiddenFrom_flip (p : Party) : (x.flip p).hiddenFrom p = !x.hiddenFrom p := by
  cases p <;> simp [flip, hiddenFrom]

theorem eq_iff (p : Party) {x y : Transfer} : x = y ↔ x.knownTo p = y.knownTo p ∧ x.hiddenFrom p = y.hiddenFrom p := by
  obtain ⟨s, c⟩ := x
  obtain ⟨s', c'⟩ := y
  cases p <;> cases c <;> cases c' <;> simp [knownTo, hiddenFrom, funext_iff, and_comm]

@[simp] theorem flip_flip (p : Party) : (x.flip p).flip p = x := (eq_iff p).2 (by simp)

end Transfer

/-- A scheme with `K` runs of `m` candidates, requests in `X` and replies in `Y`. Each function is given the party's own
input and what it knows of each run. -/
structure Scheme (m K : ℕ) (X Y : Type) where
  candidate : Fin K → Fin m
  /-- In a reversed run Bob is the sender. -/
  reversed : Fin K → Bool
  request : Bool → (Fin K → Bool × Bool) → X
  reply : Bool × Bool → (Fin K → Bool × Bool) → X → Y
  output : Bool → (Fin K → Bool × Bool) → Y → Bool

/-- The part that `p` plays in a run. -/
def role (reversed : Bool) (p : Party) : Party := if reversed then p.other else p

@[simp] theorem role_role (reversed : Bool) (p : Party) : role reversed (role reversed p) = p := by
  cases reversed <;> simp [role]

namespace Scheme
variable {m K : ℕ} {X Y : Type} (S : Scheme m K X Y)

def knownTo (p : Party) (y : Fin K → Transfer) (r : Fin K) : Bool × Bool := (y r).knownTo (role (S.reversed r) p)

/-- The request and the reply, if the true inputs are `x` and those of the runs are `y`. -/
def messages (x : Transfer) (y : Fin K → Transfer) : X × Y :=
  (S.request x.2 (S.knownTo .bob y), S.reply (x.knownTo .alice) (S.knownTo .alice y) (S.request x.2 (S.knownTo .bob y)))

def IsCorrect : Prop := ∀ x y, S.output x.2 (S.knownTo .bob y) (S.messages x y).2 = x.1 x.2

/-- In each run of `T`, flip the bit that is hidden from `p`. -/
def flip (p : Party) (T : Finset (Fin K)) (y : Fin K → Transfer) (r : Fin K) : Transfer :=
  if r ∈ T then (y r).flip (role (S.reversed r) p) else y r

@[simp] theorem knownTo_flip (p : Party) (T : Finset (Fin K)) (y : Fin K → Transfer) :
    S.knownTo p (S.flip p T y) = S.knownTo p y := by
  funext r
  by_cases h : r ∈ T <;> simp [knownTo, flip, h]

theorem flip_involutive (p : Party) (T : Finset (Fin K)) : Function.Involutive (S.flip p T) := fun y => by
  funext r
  by_cases h : r ∈ T <;> simp [flip, h]

/-- The runs in `T` protect the other party against `p`: flipping their hidden bits, and that of the true inputs, leaves
the request and the reply as they are. -/
def Protects (p : Party) (T : Finset (Fin K)) : Prop := ∀ x y, S.messages (x.flip p) (S.flip p T y) = S.messages x y

end Scheme
end OTCombiners.Converse
