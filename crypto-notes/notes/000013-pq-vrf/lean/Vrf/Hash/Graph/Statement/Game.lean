import Common.Threshold.Statement.Votes
import Vrf.Hash.Graph.Statement.Model
/-! # Systems that are hash graphs, and the predictors

Security enters as the prediction game of Vrf.Core. Each lower bound says: the bound holds, or a named program predicts an
output that the game counts as fresh, with certainty and with the calls counted here. -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core
variable {V Val Q ι A : Type} {R : Q → Type}

/-- A history of acts, newest first, in which each act was due after those before it. -/
def Timely (due : List A → A → Prop) : List A → Prop | [] => True | a :: h => due h a ∧ Timely due h
/-- The system S is the graph G under every fixed hash g. Its public data show the nodes of key. An act a that is due is
carried out, shows the nodes of shown a and opens no slot but those that it exposes. Nothing is asked of acts that are not due.
readKey and read parse, and holds ties a state to the secrets and the history. The output of slot i, on the message in
entry i, is a program of at most cost calls on public nodes and reads i. -/
structure Plays (G : HashGraph V Val ι R) (S : System Q R) (key : Finset V) (shown : A → Finset V) (exposes : A → ι → Prop)
    (due : List A → A → Prop := fun _ _ => True) where
  (act : A → S.Act) (entry : ι → S.Entry) (readKey : S.Pub → View V Val) (read : (a : A) → S.Ans (act a) → View V Val)
  (out : ι → View V Val → Prog Q R S.Out) (cost : ℕ) (holds : ((x : Q) → R x) → (V → Val) → List A → S.Pub → S.σ → Prop)
  calls : ∀ i w, (out i w).Calls (fun _ => true) cost
  start : ∀ g, ∀ y ∈ (fixed g S.start).support, ∃ s, holds g s [] y.1 y.2 ∧ readKey y.1 = view (G.val g s) key
  step : ∀ g s h pk σ a, due h a → holds g s h pk σ → ∀ r ∈ (fixed g (S.act pk (act a) σ)).support,
    holds g s (a :: h) pk r.2 ∧ S.done _ r.1 ∧ read a r.1 = view (G.val g s) (shown a)
  output : ∀ g s h pk σ i, holds g s h pk σ → ∃ y, fixed g (S.output pk (entry i) σ) = .pure (some y) ∧
    fixed g (out i (view (G.val g s) (G.pub ∪ G.reads i))) = .pure y
  closed : ∀ h i, Timely due h → (∀ a ∈ h, ¬ exposes a i) → ¬ S.opens (h.map (act ·, true)) (entry i)

abbrev Guesser (S : System Q R) := S.Player (List (S.Entry × S.Out))
/-- The program wins the prediction game with certainty, under every fixed hash and in the random oracle model. -/
def Wins {S : System Q R} (B : Guesser S) : Prop := Threshold.Witness.FixedAndRandom fun E => S.chance E (S.predicts 1) B = 1
/-- At most q oracle calls and r requests. -/
def Costs {S : System Q R} (B : Guesser S) (q r : ℕ) : Prop := ∀ p, (B p).Calls Sum.isLeft q ∧ (B p).Calls Sum.isRight r
/-- The weakest form of security: no program within the budget predicts with certainty. -/
def Hides (S : System Q R) (E : Env Q R) (q r : ℕ) : Prop := ∀ B : Guesser S, Costs B q r → S.chance E (S.predicts 1) B < 1

/-- For each node that the output of slot i reads, one slot of J whose verifier sees that node, if there is one. -/
def HashGraph.helpers (G : HashGraph V Val ι R) (J : ι → Prop) (i : ι) : List ι :=
  (G.reads i).toList.filterMap fun v => if h : ∃ j, J j ∧ v ∈ G.proof j ∪ G.redo j then some h.choose else none
/-- The union of the sets f j over a list. -/
def union (l : List ι) (f : ι → Finset V) : Finset V := l.toFinset.biUnion f

namespace Plays
variable {G : HashGraph V Val ι R} {S : System Q R}
/-- Asks for the acts as in turn, hashes the nodes of W, and computes the output of slot i. -/
def predictor {key shown} {exposes : A → ι → Prop} {due} (P : Plays G S key shown exposes due) (as : List A) (W : Finset V) (i : ι) :
    Guesser S := fun pk => do
  let w ← as.foldlM (fun w a => (fun r : S.Ans (P.act a) => View.merge w (P.read a r)) <$>
    call (R := Two R S.Reply) (.inr (.act (P.act a)))) (P.readKey pk)
  let w ← left (G.compute W w)
  let y ← left (P.out i (w.only (G.pub ∪ G.reads i)))
  pure [(P.entry i, y)]
end Plays

/-- Proofs alone. may i j says that the opening of slot j may expose slot i. -/
abbrev Opens (G : HashGraph V Val ι R) (S : System Q R) (may : ι → ι → Prop) := Plays G S G.pub G.proof fun j i => may i j
/-- Asks for proofs that may not expose slot i, and verifies them. -/
def Opens.spy {G : HashGraph V Val ι R} {S : System Q R} {may : ι → ι → Prop} (P : Opens G S may) (i : ι) : Guesser S :=
  let js := G.helpers (fun j => ¬ may i j) i
  P.predictor js (union js G.redo) i
def Opens.Broken {G : HashGraph V Val ι R} {S : System Q R} {may : ι → ι → Prop} (P : Opens G S may) : Prop := ∃ i, Wins (P.spy i)

section Theft
variable {N U : ℕ} {G : HashGraph V Val (Fin N) R} {S : System Q R}
/-- The proof of slot j, the tick that ends period n of the owner's clock, and the theft of the state at slot t. -/
inductive Move (N : ℕ) | prove (j : Fin N) | tick (n : ℕ) | steal (t : Fin N)
def Move.shown (K : G.States U) : Move N → Finset V | .prove j => G.proof j | .tick _ => ∅ | .steal t => K.state t
/-- The proof of slot j may expose the slots up to j. A theft at slot t may expose the slots after t - w. -/
def Move.exposes (w : ℕ) : Move N → Fin N → Prop
  | .prove j, i => i ≤ j | .tick _, _ => False | .steal t, i => t.1 < i.1 + w
/-- Slot t falls in period clock t. -/
def Move.period (clock : Fin N → ℕ) : Move N → ℕ | .prove t | .steal t => clock t | .tick n => n
def ticks (h : List (Move N)) : ℕ := h.countP (· matches .tick _)
/-- Proofs, ticks and thefts, each due in its own period. A system whose acts open less, or work at more times, plays too. -/
abbrev Thefts (K : G.States U) (S : System Q R) (w : ℕ) (clock : Fin N →o ℕ) :=
  Plays G S G.pub (Move.shown K) (Move.exposes w) fun h a => ticks h = a.period clock
/-- Runs the clock to period n, and asks for the proofs of js in their periods. -/
def schedule (clock : Fin N → ℕ) (js : List (Fin N)) : (n : ℕ) → List (Move N)
  | 0 => (js.filter (clock · = 0)).map .prove
  | n + 1 => schedule clock js n ++ .tick n :: (js.filter (clock · = n + 1)).map .prove
/-- Asks for proofs before slot i, steals the state w slots after i, and makes later proofs itself. -/
def Thefts.thief {K : G.States U} {w clock} (P : Thefts K S w clock) (i : Fin N) : Guesser S :=
  let js := G.helpers (fun j => j < i ∨ i.1 + w ≤ j.1) i
  if h : i.1 + w < N then
    P.predictor (schedule clock (js.filter (· < i)) (clock ⟨_, h⟩) ++ [.steal ⟨_, h⟩])
      (union js G.redo ∪ union (js.filter (¬ · < i)) (K.work ⟨_, h⟩)) i
  else P.predictor (schedule clock js (clock i)) (union js G.redo) i
end Theft

/-- The earlier proofs come first, in their order, and then at most ρ openings. -/
def inTurn {E : Type} (earlier : List E) (ρ : ℕ) (h : List (E ⊕ ι)) : E ⊕ ι → Prop
  | .inl a => (.inl a :: h).reverse <+: earlier.map .inl
  | .inr _ => ∃ js : List ι, js.length < ρ ∧ h.reverse = earlier.map .inl ++ js.map .inr
/-- A verifier with state. G.pub is its state and ι are the next slots, in order. The earlier proof a shows the nodes seen a.
The act on the right shows the proof of slot j for a verifier in this state, and ρ such openings are asked for. -/
abbrev Follows [LinearOrder ι] {E : Type} (G : HashGraph V Val ι R) (S : System Q R) (key : Finset V) (earlier : List E)
    (seen : E → Finset V) (ρ : ℕ) :=
  Plays G S key (Sum.elim seen G.proof) (Sum.elim (fun _ _ => False) fun j i => i ≤ j) (inTurn earlier ρ)
/-- Asks for the earlier proofs, hashes kept to get the verifier's state, and goes on as the spy. -/
def Follows.spy [LinearOrder ι] {E : Type} {G : HashGraph V Val ι R} {S : System Q R} {key earlier ρ} {seen : E → Finset V}
    (P : Follows G S key earlier seen ρ) (kept : Finset V) (i : ι) : Guesser S :=
  let js := G.helpers (· < i) i
  P.predictor (earlier.map .inl ++ js.map .inr) (kept ∪ union js G.redo) i
end Vrf.Hash.Graph
