import PathHiding.Encoding.Obfuscation

/-!
# The view when the top of the path is simulated (Definitions 11.4 and 11.6)

Suppose that the garblings above depth `i` on the path have been simulated. Then the view is computed from three things:
the label key of the node at depth `i`, the obfuscation of its program, and the slots. The computation goes back up to the
root. It uses the sibling states, and none of the states on the path.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

namespace Setting
variable (A : Setting) {j k : ℕ}

/-- A label key, or one that is punctured at an address and stores the labels there. -/
abbrev LabelKey : Type := Punctured (Str A.N) A.Labels (A.layerBits + A.gateBits)

def labelsOf (key : A.LabelKey) (g : A.Address) : A.Labels := puncturedPrf A.G A.Labels key g

theorem labelsOf_whole (key : Str A.N) : A.labelsOf (whole key) = A.labels key :=
  funext (TreeProgram.value_whole _ key)

theorem labelsOf_dummy (key : Str A.N) (stored : A.Labels) (g g' : A.Address) :
    A.labelsOf (dummy g ((keyTree A.G A.Labels).coPath key g) stored) g' = if g' = g then stored else A.labels key g' :=
  TreeProgram.value_dummy _ key stored g g'

/-- The three things from which the view is computed. -/
abbrev Frontier : Type := A.LabelKey × Str A.O.length × A.Slots

abbrev View : Type := A.Slots × A.Foothold

/-- At the root they give the encoding. -/
def publish (x : A.Frontier) : A.View := (x.2.2, A.knownLabels x.2.2 (A.labelsOf x.1), x.2.1)

/-- An inner node that locks the messages `M` under a fresh label key. -/
def innerNode (M : A.Address → A.Messages) (e : A.Slots) : Law A.Frontier :=
  (unif (Str A.N)).bind fun key => (A.obfuscation fun g => A.lock (A.labels key g) (M g)).map fun Θ => (whole key, Θ, e)

/-- The messages of the node of depth `i` on the path, given the labels and the small garblings for its child on the path.
Its other child is real, and has the keys `other`. -/
def pathMessages (i : ℕ) (other : A.ChildKeys) (labels : A.Address → A.Labels) (shares : A.Gate → A.Shares) :
    A.Address → A.Messages :=
  A.messages (bin _ i) (fun b g => if b = A.turn i then labels g else A.labels other.1.1 g) fun b j =>
    if b = A.turn i then shares j
    else A.shares (A.garbling (bin _ (i + 1), A.siblingState i, other.1) other.2.1) other.2.2 j

/-- Writes `W` into the slots of layer `i`. -/
def setLayer (e : A.Slots) (i : ℕ) (W : A.Gate → GarbledGate A.N) : A.Slots :=
  fun g => if left g = bin _ i then W (right g) else e g

/-- The masks under which a garbling is stored in the slots. -/
def mask (key : Str A.N) (j : A.Gate) : GarbledGate A.N := prf A.G (GarbledGate A.N) key j

/-- The coins of a simulated node: those of the simulated garbling, the keys of the other child, the key of the masks and
the key of the small garblings. -/
abbrev SimulationCoins : Type := (A.Gate → GateSecret A.N) × A.ChildKeys × Str A.N × Str A.N

/-- A simulated node knows nothing of its child on the path but the labels. It decrypts every gate from the slots. -/
def simulatedMessages (i : ℕ) (c : A.SimulationCoins) (labels : A.Address → A.Labels) : A.Address → A.Messages :=
  A.pathMessages i c.2.1 labels (A.shares (fun j => A.decrypting (A.mask c.2.2.1 j)) c.2.2.2)

/-- Its layer of slots holds an encryption of a simulated garbling with the value `Θ`. -/
def simulatedSlots (i : ℕ) (c : A.SimulationCoins) (Θ : Str A.O.length) (e : A.Slots) : A.Slots :=
  A.setLayer e i (simulate A.G A.nodeObfuscator Θ c.1 + A.mask c.2.2.1)

/-- From the node of depth `i + 1` to its simulated parent. -/
def ascend (i : ℕ) (x : A.Frontier) : Law A.Frontier :=
  (unif A.SimulationCoins).bind fun c =>
    A.innerNode (A.simulatedMessages i c (A.labelsOf x.1)) (A.simulatedSlots i c x.2.1 x.2.2)

/-- The paper's context `Φ` of depth `i`. -/
def context (i : ℕ) (x : A.Frontier) : Law A.View := (countdown A.ascend i x).map A.publish

/-- The view when the node of depth `i` locks the messages `M`, and its ancestors are simulated. -/
def view (i : ℕ) (M : A.Address → A.Messages) (e : A.Slots) : Law A.View := (A.innerNode M e).bind (A.context i)

/-! ## A reduction can compute the view -/

theorem feasible_innerNode : ∃ e, ∀ (A : Setting) {X : Type} [Bits X] [Coded (Idx X)] (M : X → A.Address → A.Messages),
    (Small A.size j fun p : X × A.Address => M p.1 p.2) → AtMost A.size k (len X) →
      Feasible A.budget e fun p : X × A.Slots => A.innerNode (M p.1) p.2 :=
  ⟨_, fun A X _ _ M _ short => .fix fun key =>
    ((A.feasible_obfuscation (fun x g => A.lock (A.labels key g) (M x g)) (by small) short).comp
      (fun p : X × A.Slots => p.1) (by small)).bind
        (F := fun p Θ => .pure ((whole key, Θ, p.2) : A.Frontier)) (.pure (by small))⟩

theorem feasible_ascend : ∃ e, ∀ (A : Setting) (i : ℕ), Feasible A.budget e (A.ascend i) :=
  ⟨_, fun A i => .fix fun c =>
    (feasible_innerNode.choose_spec A (fun key => A.simulatedMessages i c (A.labelsOf key)) (by small) (by small)).comp
      (fun x : A.Frontier => (x.1, A.simulatedSlots i c x.2.1 x.2.2)) (by small)⟩

/-- Publishing after feasible steps up to the root is feasible. -/
theorem feasible_publish : ∃ e, ∀ (A : Setting) {up : ℕ → A.Frontier → Law A.Frontier}, (∀ i, Feasible A.budget j (up i)) →
    ∀ i ≤ A.d, Feasible A.budget e fun x => (countdown up i x).map A.publish :=
  ⟨_, fun A _ steps i _ =>
    (Feasible.countdown (n := i) (by small) steps).bind (F := fun _ x => .pure (A.publish x)) (.pure (by small))⟩

theorem feasible_view : ∃ e, ∀ (A : Setting), ∀ i ≤ A.d, ∀ {X : Type} [Bits X] [Coded (Idx X)]
    (M : X → A.Address → A.Messages), (Small A.size j fun p : X × A.Address => M p.1 p.2) → AtMost A.size k (len X) →
      Feasible A.budget e fun p : X × A.Slots => A.view i (M p.1) p.2 :=
  ⟨_, fun A i le X _ _ M program short => (feasible_innerNode.choose_spec A M program short).bind
    (F := fun _ => A.context i) ((feasible_publish.choose_spec A (feasible_ascend.choose_spec A) i le).comp
      (fun p : (X × A.Slots) × A.Frontier => p.2) (by small))⟩

end Setting
end PathHiding
