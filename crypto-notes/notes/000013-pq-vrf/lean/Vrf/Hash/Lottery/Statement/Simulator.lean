import Vrf.Hash.Delay.Statement.System
import Vrf.Hash.Lottery.Statement.Secret
/-! # The reduction to the chain tree, and the simulator

The lottery is a layer of code on the honest owners of chain trees. Its simulator runs the simulator M of the chain tree, and must
supply the outputs of opened positions. Where the schedule read such an output, it is drawn so as to fit the candidates. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook Vrf.Core
namespace Terms
variable {X : Type} (T : Terms) {n : ℕ} (e : Point Node Node Draw ↪ X) (account : Fin n → Node)
/-- n owners of chain trees. -/
abbrev trees (n : ℕ) := (ChainTree.scheme e T.shape).system (ChainTree.users e T.shape n)
/-- The request for the proof of a candidate's position. -/
def opening (β : Beacons) (i : Fin n) (c : Candidate) : (T.trees e n).Act := .prove i (T.input (account i) β true ⟨c.slot, c.spent⟩) ()
/-- **The reduction.** It passes hashes on, and runs the schedule on requested outputs. -/
def layer : Code (Fin n → Node) (Two (fun _ : X => Node) (T.Reply n)) Prop
    (Fin n → Node) (Two (fun _ : X => Node) (T.trees e n).Reply) Prop :=
  let out (i : Fin n) (x : T.shape.Pos × Draw) : Prog _ (Two (fun _ : X => Node) (T.trees e n).Reply) Node :=
    .ask (.inr (.output (i, x))) fun y => .ret (y.getD fun _ => 0)
  { σ := List Node, first := fun k => pure (k, []), last := fun a _ => pure a, host := fun
    | .inl x, l => (·, l) <$> .ask (.inl x) .ret
    | .inr (.beacon b), l => pure ((), l ++ [b])
    | .inr (.value i t), l => if T.Due l t then
        (fun c => (c.map (·.output), l)) <$> T.candidate (out i) (account i) (known l) t else pure (none, l)
    | .inr (.claim i t r), l => if T.Due l t then do
        match ← T.candidate (out i) (account i) (known l) t with
        | some c => if T.allows r ∧ T.admits r c.output then
            .ask (.inr (.act (T.opening e account (known l) i c))) fun π => .ret (π.1.map (c.output, ·), l) else pure (none, l)
        | none => pure (none, l)
      else pure (none, l) }

/-- A position, a purpose and an epoch. -/
abbrev Cell := T.shape.Pos × Bool × Fin (2 ^ 32)
def cell (v : Bool) (s : State) : T.Cell := (T.position (s.slot / T.window) s.spent, v, ix (s.slot / T.epoch))
/-- What the candidates l say of a cell, found by following the schedule from s: its value, or a pair (k, g) that asks for a
draw whose gap, cut at k, is g. The pair (0, 0) asks nothing. -/
def paint (l : List Candidate) (z : T.Cell) (s : State) : Node ⊕ ℕ × ℕ :=
  if s.slot < T.slots then
    let k := (s.slot / T.epoch + 1) * T.epoch - s.slot
    let g := (List.range k).findIdx fun j => l.any (·.slot = s.slot + j)
    if z = T.cell false s then .inr (k, g) else
      match l.find? (·.slot = s.slot + g) with
      | some c => if g < k ∧ z = T.cell true s then .inl c.output else paint l z (T.next s g)
      | none => paint l z (T.next s g)
  else .inr (0, 0)
termination_by T.slots - s.slot
decreasing_by all_goals exact Nat.sub_lt_sub_left ‹_› (T.lt_next ..)

variable (M : (T.trees e n).Sim)
abbrev Acts (n : ℕ) := List ((T.trees e n).Act × Bool)
/-- The oracles of M, a table of outputs, and draws that fit a gap. -/
abbrev Side := ((X ⊕ M.Z) ⊕ (T.trees e n).Entry) ⊕ Fin n × T.Cell × ℕ × ℕ
abbrev SideV : T.Side e M → Type := Two (Two (Two (fun _ => Node) M.V) fun _ => Node) fun _ => Node
/-- The input x holds its owner's account and its epoch's beacon, and was not open when that beacon came. -/
def Timely (b : List (Node × T.Acts e n)) (x : (T.trees e n).Entry) : Prop :=
  x.2.2.account = account x.1 ∧ ∃ l, b[x.2.2.epoch.val]? = some (x.2.2.beacon, l) ∧ ¬ System.Opened l x
variable {α : Type}
/-- The code of M after the acts l and the beacons b, each noted with the acts before it. -/
def under (l : T.Acts e n) (b : List (Node × T.Acts e n)) (L : Held n) (p : (T.trees e n).Reads M.V α) :
    Prog (T.Side e M) (T.SideV e M) α := p.via fun
  | .inl z => .ask (.inl (.inl z)) .ret
  | .inr x => if System.Opened l x then
      if T.Timely e account b x then let z := (x.2.1, x.2.2.value, x.2.2.epoch)
        (T.paint (L x.1) z (T.start 0)).elim (fun y => .ret (some y)) fun u => .ask (.inr (x.1, z, u)) fun y => .ret (some y)
      else .ask (.inl (.inr x)) fun y => .ret (some y)
    else .ret none
/-- **The simulator.** -/
def sim : Sim X n where
  σ := M.τ × T.Acts e n × List (Node × T.Acts e n)
  Z := T.Side e M
  V := T.SideV e M
  ν | .inl (.inl (.inl _)) => unif Node | .inl (.inl (.inr z)) => M.ν z | .inl (.inr _) => unif Node
    | .inr (_, _, k, g) => given (unif Node) fun y => min (T.gap y) k = g
  start := (fun y => (y.1, y.2, [], [])) <$> T.under e account M [] [] (fun _ => []) M.start
  oracle x s L := (fun r => (r.1, r.2, s.2)) <$> T.under e account M s.2.1 s.2.2 L (M.oracle x s.1)
  beacon b s := (s.1, s.2.1, s.2.2 ++ [(b, s.2.1)])
  ticket i c s L := let a := T.opening e account (known (s.2.2.map Prod.fst)) i c; let l := (a, true) :: s.2.1
    (fun r => (r.1.1.getD (fun _ => 0, []), r.2, l, s.2.2)) <$> T.under e account M l s.2.2 L (M.act a true s.1)
/-- M has no gaps and refuses no proof. -/
def Total : Prop := (∀ x t, M.defined x t = pure true) ∧ ∀ i x t, M.agrees (.prove i x ()) t = pure (true, t)
end Terms

/-- **Secrecy from that of the chain tree.** The layer keeps the attacker's counts. If the chain trees are close to their
ideal for the layer's player, then the lottery is as close to its own, up to one slip for each slot and owner. -/
def Secret : Prop := ∀ (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node) (A : T.Player n X),
  (∀ q d h, Delay.Plays Sum.isLeft q d h A → Delay.Plays Sum.isLeft q d h ((T.layer e account).run A)) ∧
  ∀ M : (T.trees e n).Sim, T.Total e M → (∀ k, M.Still (fun _ => unif Node) k → (T.sim e account M).Still T k) ∧
    ∀ x ε, 0 ≤ x → 0 ≤ ε → Delay.Ideal M ((T.layer e account).run A) x ε →
      Close (T.real e account A) ((T.sim e account M).ideal T A) x (ε + n * T.slots * T.slip)
end Vrf.Hash.Lottery
