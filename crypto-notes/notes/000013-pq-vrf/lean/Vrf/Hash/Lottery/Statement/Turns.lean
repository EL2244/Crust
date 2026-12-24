import Vrf.Hash.Lottery.Statement.Games
/-! # Bias when keys join in different epochs and the beacons come in turn -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook
variable {X Y K B Show : Type}
/-- The owner's messages with their beacons, newest first. Its length is the number of the next epoch. -/
abbrev History (K B : Type) := List (K × B)
/-- Each message k opens an epoch. Its beacon is drawn from β, which reads k and all that came before. -/
def turns (β : History K B → K → PMF B) :
    (c : X ⊕ K) → History K B → Program X Y (Two (fun _ => Y) (fun _ => B) c × History K B)
  | .inl x, h => (·, h) <$> call x
  | .inr k, h => (fun b => (b, (k, b) :: h)) <$> sample (β h k)
def inTurn [Fintype Y] [Nonempty Y] (β : History K B → K → PMF B) (last : History K B → Show → Program X Y Prop)
    (A : Bias.Owner X Y K B Show) : ℝ := pr (random do let r ← A.serve (turns β) []; last r.2 r.1) id

namespace Terms
variable (T : Terms) (e : Point Node Node Draw ↪ X) {a k : ℕ} {N : Type}
/-- A message may name keys with their accounts for some of a seats, and carries a note, which may hold tickets. -/
abbrev Post (a : ℕ) (N : Type) := (Fin a → Option (Node × Node)) × N
/-- The first key and account named for the seat i, with the epoch that the message opens. -/
def joined : History (Post a N) Node → Fin a → Option ((Node × Node) × ℕ)
  | [], _ => none
  | c :: h, i => (joined h i).or ((c.1.1 i).map (·, h.length))
/-- The beacons so far. Epochs to come read 0. -/
def beacons : History (Post a N) Node → Beacons
  | [] => fun _ _ => 0
  | c :: h => Function.update (beacons h) h.length c.2
def pair (h : History (Post a N) Node) (i : Fin a) : Node × Node := (joined h i).elim (fun _ => 0, fun _ => 0) (·.1)
/-- Seats hold different pairs of key and account. -/
def Distinct (h : History (Post a N) Node) : Prop := ∀ i i', ∀ u ∈ joined h i, ∀ u' ∈ joined h i', u.1 = u'.1 → i = i'
/-- The seat's key was named before the first beacon of the slot's window, and the slot's beacon has come. -/
def InTime (h : History (Post a N) Node) (i : Fin a) (t : ℕ) : Prop :=
  t / T.epoch < h.length ∧ ∃ u ∈ joined h i, u.2 * T.epoch ≤ t / T.window * T.window
/-- **Bias in turn.** The owner shows k tickets, each of which ok admits. The pattern W reads seats, slots and outputs. -/
def joinsWith (ok : History (Post a N) Node → Fin a → ℕ → Prop) (χ : History (Post a N) Node → Post a N → PMF Node)
    (W : List ((Fin a × ℕ) × Node) → Prop) (k : ℕ) : Bias.Owner X Node (Post a N) Node (Fin k → Fin a × T.Claim) → ℝ :=
  inTurn χ fun h σ => (fun l => Distinct h ∧ (∀ j, ok h (σ j).1 (σ j).2.1) ∧ Bias.Holds W l) <$>
    T.accepted e (fun i => ((pair h i).1, (pair h i).2, beacons h)) σ
def joins : (History (Post a N) Node → Post a N → PMF Node) → (List ((Fin a × ℕ) × Node) → Prop) → (k : ℕ) →
    Bias.Owner X Node (Post a N) Node (Fin k → Fin a × T.Claim) → ℝ := T.joinsWith e T.InTime
/-- The chance that a ideal lotteries, one for each seat, hold the pattern among their candidates. -/
def holds (W : List ((Fin a × ℕ) × Node) → Prop) : ℝ :=
  pr (each a fun _ => T.lottery) fun L => ∃ w, W w ∧ ∀ z ∈ w, ∃ n, ⟨z.1.2, n, z.2⟩ ∈ L z.1.1
end Terms

/-- Given all messages and beacons before it, no beacon takes a value with a chance above μ. The owner sends any number of
messages. Classical calls pay μ once, and quantum calls pay it for each epoch. -/
def InTurn : Prop := ∀ (X N : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (a k : ℕ)
  (χ : History (Terms.Post a N) Node → Terms.Post a N → PMF Node) (W : List ((Fin a × ℕ) × Node) → Prop) (μ : ℝ),
  0 ≤ μ → (∀ h c b, pr (χ h c) (· = b) ≤ μ) →
  let P (b : Bool) (times : ℕ) A (q : ℕ) := Bias.Within (q + k * T.checks + a) (3 / 2 ^ 256) (times * μ) b (T.joins e χ W k A)
    (T.holds W + a * T.slots * T.slip)
  Bias.Both Sum.isLeft (P false 1) (P true (T.slots / T.epoch))
end Vrf.Hash.Lottery
