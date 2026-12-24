import Vrf.Hash.Statement.Schemes
import Vrf.Hash.Lottery.Statement.Law
/-! # Secrecy

n honest owners run the lottery. The attacker calls the oracle and supplies the beacons, one for each epoch in turn. For a slot
whose beacon is known it may ask for the output without a ticket, or have the owner claim the slot at any rate. In the ideal
game each owner holds an ideal lottery, and a simulator makes keys, hashes and tickets. It sees the candidates of a chain only up
to the latest slot for which a ticket on that chain was shown. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Core
variable {X : Type} (T : Terms) (n : ℕ)
namespace Terms
inductive Ask | beacon (b : Node) | value (i : Fin n) (t : Fin T.slots) | claim (i : Fin n) (t : Fin T.slots) (r : Rate)
abbrev Reply : T.Ask n → Type | .beacon _ => Unit | .value .. => Option Node | .claim .. => Option (Node × Ticket)
abbrev Player (X : Type) := (Fin n → Node) → Prog (X ⊕ T.Ask n) (Two (fun _ => Node) (T.Reply n)) Prop
/-- The beacons so far, oldest first. -/
def known (l : List Node) : Beacons := fun k => l.getD k fun _ => 0
def Due (l : List Node) (t : Fin T.slots) : Prop := t / T.epoch < l.length
variable {n} (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
/-- **The real game.** -/
def game : Code (Fin n → Node) (Two (fun _ : X => Node) (T.Reply n)) Prop Unit (fun _ : X => Node) Prop where
  σ := (Fin n → Node × Node) × List Node
  first _ := (fun k => (fun i => (k i).1, k, [])) <$> each n fun _ => (ChainTree.scheme e T.shape).keygen
  host
    | .inl x, s => (·, s) <$> call x
    | .inr (.beacon b), s => pure ((), s.1, s.2 ++ [b])
    | .inr (.value i t), s => if T.Due s.2 t then (fun c => (c.map (·.output), s)) <$>
        T.candidate (T.outputs (oracle e) (s.1 i).2 (s.1 i).1) (account i) (known s.2) t else pure (none, s)
    | .inr (.claim i t r), s => if T.Due s.2 t then
        (·, s) <$> T.claim (oracle e) (s.1 i).2 (s.1 i).1 (account i) (known s.2) t r else pure (none, s)
  last a _ := pure a
def real (A : T.Player n X) : ℝ := (rom X).Pr ((T.game e account).run A ())

abbrev Held (n : ℕ) := Fin n → List Candidate
/-- A simulator has private oracles, and is handed the candidates that it may see. -/
structure Sim (X : Type) (n : ℕ) where
  (σ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (start : Prog Z V ((Fin n → Node) × σ))
  (oracle : X → σ → Held n → Prog Z V (Node × σ)) (beacon : Node → σ → σ)
  (ticket : Fin n → Candidate → σ → Held n → Prog Z V (Ticket × σ))
/-- The chain that serves a slot. -/
def chain (t : ℕ) : ℕ := t / T.window / T.per
/-- The candidates in the slots below upto, which has a bound for each owner and chain. -/
def below (L : Held n) (upto : Fin n → ℕ → ℕ) : Held n := fun i => (L i).filter fun c => c.slot < upto i (T.chain c.slot)
/-- **The ideal game.** -/
def Sim.game (M : Sim X n) : Code (Fin n → Node) (Two (fun _ : X => Node) (T.Reply n)) Prop Unit M.V Prop where
  σ := M.σ × List Node × Held n × (Fin n → ℕ → ℕ)
  first _ := do let L ← sample (each n fun _ => T.lottery); (fun y => (y.1, y.2, [], L, fun _ _ => 0)) <$> M.start
  host
    | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> M.oracle x s.1 (T.below s.2.2.1 s.2.2.2)
    | .inr (.beacon b), s => pure ((), M.beacon b s.1, s.2.1 ++ [b], s.2.2)
    | .inr (.value i t), s =>
        pure (if T.Due s.2.1 t then ((s.2.2.1 i).find? (·.slot = t.val)).map (·.output) else none, s)
    | .inr (.claim i t r), s => match (s.2.2.1 i).find? (·.slot = t.val) with
      | some c => if T.Due s.2.1 t ∧ T.allows r ∧ T.admits r c.output then
          let upto j k := if j = i ∧ k = T.chain t then max (s.2.2.2 j k) (t + 1) else s.2.2.2 j k
          (fun y => (some (c.output, y.1), y.2, s.2.1, s.2.2.1, upto)) <$> M.ticket i c s.1 (T.below s.2.2.1 upto)
        else pure (none, s)
      | none => pure (none, s)
  last a _ := pure a
def Sim.ideal (M : Sim X n) (A : T.Player n X) : ℝ := (Env.random M.ν).Pr ((M.game T).run A ())
/-- The simulator answers a hash by at most k calls, with no draw and no change of state, so also in superposition. -/
def Sim.Still (M : Sim X n) (k : ℕ) : Prop := Law.Pointwise Sum.isLeft (fun _ => true) k (M.game T).host
end Terms
end Vrf.Hash.Lottery
