import SemiHonest.Short.Mass

/-!
# Eve's rules

After a message, Eve asks the points that the sender has probably queried, but she stops in time: she defers a point if the
receiver may well have queried it too, and asks it only when it has come to belong to the sender. These are the rules of
Section 9.2. The paper's rules (Input) and (Abort) are one rule here, which makes her give up if her beliefs about the receiver
drift, and a phase has a fixed number of steps, of which the last ones are usually idle.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

variable {Z I S : Type}

namespace Notes
variable (τ : Notes Z)

/-- Make `z` public, with the answer `c`. -/
def record (z : Z) (c : Bool) : Notes Z := { τ with table := τ.table.set z c }

/-- Discard the receiver's candidates that cover `z`. -/
def ban (z : Z) : Notes Z := { τ with banned := τ.banned ∪ τ.reach z }

/-- Defer `z`, with the group `K`. -/
def defer (z : Z) (K : Finset Z) : Notes Z := { τ with group := Function.update τ.group z (some K) }

end Notes

variable [Fintype Z]

/-- The features of the receiver's view that Eve watches: having a given input, and having queried a given point. -/
def Feature : I ⊕ Z → View Z I S → Prop
  | .inl y, v => v.1.1 = y
  | .inr z, v => z ∈ v.2.dom

variable [Fintype I] [Fintype S]

namespace Side
variable (A : Side Z I S) (σ : Table Z Bool) (z : Z)

/-- The weight of the candidates that have queried `z`. -/
def massAt : ℝ := A.mass σ (z ∈ ·.2.dom)

/-- The queries of a random candidate with the property `E`. -/
def sampleQueries (E : View Z I S → Prop) : Law (Finset Z) :=
  if h : 0 < A.mass σ E then
    Law.map (f := (·.2.dom)) <| .ofMass (fun u => (if E u then A.weight σ u else 0) / A.mass σ E)
      (fun u => by positivity) (by rw [← sum_div]; exact div_self h.ne')
  else .pure ∅

end Side

/-- What Eve does in one step. -/
inductive Move (Z : Type)
  | stop
  | release (z : Z)
  | query (z : Z)
  | defer (z : Z)

namespace Phase
variable (ph : Phase Z I S) (τ : Notes Z)

/-- The receiver's candidates that have not been discarded. -/
def remaining : Side Z I S := ph.receiver.without τ.banned

/-- The receiver's total weight at the start. Throughout the phase, his weights are measured against it. -/
def scale : ℝ := ph.receiver.total ph.start.table

/-- How much the weight of a feature of the receiver has grown in this phase. -/
def drift (j : I ⊕ Z) : ℝ := (ph.remaining τ).mass τ.table (Feature j) - ph.receiver.mass ph.start.table (Feature j)

def Drifted : Prop := ∃ j, ph.params.β * ph.scale < ph.drift τ j

/-- `z` is deferred, and the sender is likely to cover it. -/
def Releasable (z : Z) : Prop :=
  τ.table z = none ∧ τ.group z ≠ none ∧ ph.params.r * ph.sender.total τ.table < ph.sender.mass τ.table (τ.Covers ·.2.dom z)

/-- `z` is free, and the sender has queried it with probability above `q`. -/
def Heavy (z : Z) : Prop := τ.Free z ∧ ph.params.q * ph.sender.total τ.table < ph.sender.massAt τ.table z

/-- The receiver has probably not queried `z`, so its answer says little about him. -/
def Safe (z : Z) : Prop := (ph.remaining τ).massAt τ.table z ≤ ph.params.p * ph.scale

/-- Eve applies the first rule whose condition holds. -/
def move : Move Z :=
  if ph.Drifted τ then .stop
  else if h : ∃ z, ph.Releasable τ z then .release h.choose
  else if h : ∃ z, ph.Heavy τ z then if ph.Safe τ h.choose then .query h.choose else .defer h.choose
  else .stop

/-- The group `K(z)` of a deferred point: sample a candidate of the receiver that has queried `z`, and take those of its queries
that were free at the start of the phase. -/
def sampleGroup (z : Z) : Law (Finset Z) :=
  ((ph.remaining τ).sampleQueries τ.table (z ∈ ·.2.dom)).map (·.filter ph.start.Free)

/-- The effect of a move, when the answer at `z` is drawn from `answer z`. -/
def perform (answer : Z → Law Bool) : Move Z → Law (Notes Z)
  | .stop => .pure τ
  | .release z => (answer z).map ((τ.ban z).record z)
  | .query z => (answer z).map (τ.record z)
  | .defer z => (ph.sampleGroup τ z).map (τ.defer z)

/-- No candidate has been discarded yet. -/
def initial : Notes Z := { ph.start with banned := ∅ }

/-- Eve's notes after `n` steps. -/
def after (answer : Z → Law Bool) : ℕ → Law (Notes Z)
  | 0 => .pure ph.initial
  | n + 1 => (after answer n).bind fun τ => ph.perform τ answer (ph.move τ)

def run (answer : Z → Law Bool) : Law (Notes Z) := ph.after answer ph.params.steps

/-- The phase, with the oracle `H`. -/
def against (H : Z → Bool) : Law (Notes Z) := ph.run fun z => .pure (H z)

/-- The phase, with a coin toss for each answer. -/
def lazily : Law (Notes Z) := ph.run fun _ => unif Bool

end Phase
end SemiHonest.Short
