import Common.Hops.Game
import Vrf.Core.Statement.Work
/-! # Honest parties, and the games on their secrets

A system is all that honest parties do: owners of keys, members of a committee or a ring, one side of a link. An *entry* names
one output, such as a user and an input. The attacker calls the oracles, asks for outputs, and has the parties *act*:
prove, vote, run a setup, fall to corruption. It sees the answer to an act whole, with refusals and leakage. The history of acts says
which entries are *open*, and the games below ask that all other entries stay secret. Requests are classical, apart
from peeks (`mark`). -/
noncomputable section
namespace Vrf.Core
open Classical Common Quantum
variable {Q α J : Type} {R : Q → Type}

/-- Some member of the list passes the test. -/
def anyOf (l : List α) (f : α → Prog Q R Prop) : Prog Q R Prop :=
  l.foldr (fun a w => do let u ← f a; let w ← w; pure (u ∨ w)) (pure False)
/-- The attacker's list has at most `n` members. A bound counts the calls that verify them. -/
def Short (n : ℕ) (A : Unit → Prog Q R (List α)) : Prop := Leaves (·.length ≤ n) (A ())
/-- The outer hash at the point named `j` and the value `v`, if there is a value. -/
def outer {V : Type} (Y : Type) (j : Prog Q R J) (v : Prog Q R (Option V)) : Prog (Q ⊕ J × V) (Two R fun _ => Y) (Option Y) := do
  (← left v).elim (pure none) fun v => do some <$> right (call (R := fun _ => Y) (← left j, v))

/-- `done` tells from an answer whether the act counts as carried out. `opens` reads the acts so far, newest first. A *peek* is
an oracle that reads the parties' secrets and leaves no trace, such as a test of a guess. Most systems have none. -/
structure System (Q : Type) (R : Q → Type) where
  (Pub σ Entry Out Act : Type) (Ans : Act → Type) (start : Prog Q R (Pub × σ))
  (output : Pub → Entry → σ → Prog Q R (Option Out)) (act : Pub → (a : Act) → σ → Prog Q R (Ans a × σ))
  (done : (a : Act) → Ans a → Bool) (opens : List (Act × Bool) → Entry → Prop)
  Peek : Type := Empty
  Seen : Peek → Type := fun _ => Unit
  peek : Pub → (p : Peek) → σ → Prog Q R (Seen p) := by exact fun _ p => Empty.elim p
/-- Requests and their answers depend on a system's types alone, so that one attacker plays systems with other code. -/
inductive Asks (Entry Act Peek : Type) | output (e : Entry) | act (a : Act) | peek (p : Peek)
abbrev Asks.Reply {En A P : Type} (Out : Type) (Ans : A → Type) (Seen : P → Type) : Asks En A P → Type
  | .output _ => Option Out | .act a => Ans a | .peek p => Seen p
namespace System
variable (S : System Q R)
abbrev Ask := Asks S.Entry S.Act S.Peek
abbrev Reply : S.Ask → Type := Asks.Reply S.Out S.Ans S.Seen
/-- The outputs and acts with their answers, newest first. -/
abbrev Log := List ((c : S.Ask) × S.Reply c)
/-- An attacker gets the public data, calls the oracles and makes requests. A count of oracle calls
leaves requests free (`Sends` bounds them). -/
abbrev Player (α : Type) := S.Pub → Prog (Q ⊕ S.Ask) (Two R S.Reply) α
/-- The calls that may be made in superposition: oracles and peeks. With no peeks `Sum.isLeft` serves as well. -/
def mark : Q ⊕ S.Ask → Bool | .inl _ | .inr (.peek _) => true | _ => false
variable {S}
def acts (l : S.Log) : List (S.Act × Bool) := l.filterMap fun | ⟨.act a, r⟩ => some (a, S.done a r) | _ => none
/-- An entry stays open once it is. -/
def Opened (l : List (S.Act × Bool)) (e : S.Entry) : Prop := ∃ l', l' <:+ l ∧ S.opens l' e
/-- The entry is not open, and its output was not asked for. -/
def Fresh (l : S.Log) (e : S.Entry) : Prop := ¬ Opened (acts l) e ∧ ∀ r, ⟨.output e, r⟩ ∉ l
variable (S)

/-! ## The real game -/
abbrev State := S.Pub × S.σ × S.Log
def host : (c : Q ⊕ S.Ask) → S.State → Prog Q R (Two R S.Reply c × S.State)
  | .inl x, s => (·, s) <$> call x
  | .inr (.output e), s => (fun r => (r, s.1, s.2.1, ⟨.output e, r⟩ :: s.2.2)) <$> S.output s.1 e s.2.1
  | .inr (.act a), s => (fun r => (r.1, s.1, r.2, ⟨.act a, r.1⟩ :: s.2.2)) <$> S.act s.1 a s.2.1
  | .inr (.peek p), s => (·, s) <$> S.peek s.1 p s.2.1
/-- A goal judges the attacker's last word and the last state. -/
abbrev Goal (α : Type) := α → S.State → Prog Q R Prop
def game (win : S.Goal α) : Code S.Pub (Two R S.Reply) α Unit R Prop :=
  ⟨S.State, fun _ => (fun y => (y.1, y.1, y.2, [])) <$> S.start, S.host, win⟩
variable (E : Env Q R)
/-- The chance that `A` reaches the goal. -/
def chance (win : S.Goal α) (A : S.Player α) : ℝ := E.Pr ((S.game win).run A ())
/-- The real game with no log, in which outputs too may be asked in superposition if they draw nothing. -/
def bare : Code S.Pub (Two R S.Reply) Prop Unit R Prop := ⟨S.Pub × S.σ, fun _ => (fun y => (y.1, y)) <$> S.start, fun
  | .inl x, s => (·, s) <$> call x
  | .inr (.output e), s => (·, s) <$> S.output s.1 e s.2
  | .inr (.act a), s => (fun r => (r.1, s.1, r.2)) <$> S.act s.1 a s.2
  | .inr (.peek p), s => (·, s) <$> S.peek s.1 p s.2, fun a _ => pure a⟩
/-- The chance that `A` says yes in the real game. -/
def real (A : S.Player Prop) : ℝ := E.Pr (S.bare.run A ())
/-- **Prediction:** one of the first `n` guesses is the output, at the last state, of an entry that is fresh
at the end. A gap has no right guess. -/
def predicts (n : ℕ) : S.Goal (List (S.Entry × S.Out)) := fun l s =>
  anyOf (l.take n) fun g => (fun y => Fresh s.2.2 g.1 ∧ y = some g.2) <$> S.output s.1 g.1 s.2.1

/-! ## Pseudorandomness, with any number of challenges -/
/-- A tester may also name entries as challenges. -/
abbrev Tests : Q ⊕ S.Ask ⊕ S.Entry → Type := Two R (Two S.Reply fun _ => Option S.Out)
abbrev Tester := S.Pub → Prog (Q ⊕ S.Ask ⊕ S.Entry) S.Tests Prop
def markTest : Q ⊕ S.Ask ⊕ S.Entry → Bool | .inl _ | .inr (.inl (.peek _)) => true | _ => false
/-- The challenged entries, and the outputs drawn for them. -/
abbrev Drawn := Set S.Entry × (S.Entry → Option S.Out)
/-- A challenge gets the true output, or one drawn from `μ` and kept. A gap shows in both worlds. -/
def tested (μ : S.Entry → PMF S.Out) (real : Bool) :
    (c : Q ⊕ S.Ask ⊕ S.Entry) → S.State × S.Drawn → Prog Q R (S.Tests c × S.State × S.Drawn)
  | .inl x, s => (·, s) <$> call x
  | .inr (.inl c), s => (fun r => (r.1, r.2, s.2)) <$> S.host (.inr c) s.1
  | .inr (.inr e), s => do
    let y ← S.output s.1.1 e s.1.2.1
    if real ∨ y = none then pure (y, s.1, insert e s.2.1, s.2.2) else
      (fun u => (some u, s.1, insert e s.2.1, Function.update s.2.2 e (some u))) <$> (s.2.2 e).elim (sample (μ e)) pure
/-- A yes counts only if every challenged entry is fresh at the end. -/
def test (μ : S.Entry → PMF S.Out) (real : Bool) : Code S.Pub S.Tests Prop Unit R Prop :=
  ⟨_, fun _ => (fun y => (y.1, (y.1, y.2, []), ∅, fun _ => none)) <$> S.start, S.tested μ real,
    fun a s => pure (a ∧ ∀ e ∈ s.2.1, Fresh s.1.2.2 e)⟩
/-- The signed advantage against **pseudorandomness**: a difference of two chances, twice the excess over 1/2 in guessing the world. -/
def pseudorandom (μ : S.Entry → PMF S.Out) (A : S.Tester) : ℝ :=
  E.Pr ((S.test μ true).run A ()) - E.Pr ((S.test μ false).run A ())

/-! ## Ideal games -/
/-- Code that calls the oracles, private oracles `Z` and the table of outputs, which answers at open entries alone. -/
abbrev Reads {Z : Type} (V : Z → Type) := Prog ((Q ⊕ Z) ⊕ S.Entry) (Two (Two R V) fun _ => Option S.Out)
/-- A simulator answers oracle calls and acts. It first says whether it carries the act out, may then read what the act opens,
and keeps its word. Of a request for an output it says only whether there is a gap, and keeps no trace. -/
structure Sim where
  (τ Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (start : S.Reads V (S.Pub × τ))
  (oracle : (x : Q) → τ → S.Reads V (R x × τ)) (defined : S.Entry → τ → S.Reads V Bool)
  (agrees : S.Act → τ → S.Reads V (Bool × τ)) (act : (a : S.Act) → Bool → τ → S.Reads V (S.Ans a × τ))
  peek : (p : S.Peek) → τ → S.Reads V (S.Seen p) := by exact fun p => Empty.elim p
  keeps : ∀ a t, Leaves (fun b => Leaves (fun r => S.done a r.1 = b.1) (act a b.1 b.2)) (agrees a t)
variable {S}
abbrev Sim.Below (M : S.Sim) := Prog (Q ⊕ M.Z ⊕ S.Entry) (Two R (Two M.V fun _ => S.Out))
/-- The simulator's code after the acts `l`. -/
def Sim.under (M : S.Sim) (l : List (S.Act × Bool)) (p : S.Reads M.V α) : M.Below α := p.via fun
  | .inl (.inl x) => call (R := Two R (Two M.V fun _ => S.Out)) (.inl x)
  | .inl (.inr z) => call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inl z))
  | .inr e => if Opened l e then some <$> call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inr e)) else pure none
/-- **The ideal game.** Outputs are the entries of a table of independent draws from `μ`. -/
def Sim.game (M : S.Sim) (μ : S.Entry → PMF S.Out) : Layer S.Pub (Two R S.Reply) Prop Unit R Prop where
  σ := M.τ × List (S.Act × Bool)
  Z := M.Z ⊕ S.Entry
  V := Two M.V fun _ => S.Out
  ν | .inl z => M.ν z | .inr e => μ e
  first _ := (fun y => (y.1, y.2, [])) <$> M.under [] M.start
  host
    | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> M.under s.2 (M.oracle x s.1)
    | .inr (.output e), s => do
      if ← M.under s.2 (M.defined e s.1) then
        (fun y => (some y, s)) <$> call (R := Two R (Two M.V fun _ => S.Out)) (.inr (.inr e))
      else pure (none, s)
    | .inr (.act a), s => do
      let b ← M.under s.2 (M.agrees a s.1); let r ← M.under ((a, b.1) :: s.2) (M.act a b.1 b.2)
      pure (r.1, r.2, (a, b.1) :: s.2)
    | .inr (.peek p), s => (·, s) <$> M.under s.2 (M.peek p s.1)
  last a _ := pure a
/-- The advantage δ in telling the real game from the ideal game of `M`. A claim names `M` before the attacker, and at a shadow
it also states `Still`. This is the game of the normal form. -/
def Sim.delta (M : S.Sim) (μ : S.Entry → PMF S.Out) (A : S.Player Prop) : ℝ := |S.real E A - E.Pr ((M.game μ).run A ())|

/-- The ideal game answers the marked calls from at most `k` values, with no draw and no trace, so they may be in superposition. -/
def Sim.Still (M : S.Sim) (μ : S.Entry → PMF S.Out) (k : ℕ) : Prop := Law.Pointwise S.mark (fun _ => true) k (M.game μ).host

/-! ## Values and outputs -/
variable (S)
/-- **The outer hash of the normal form.** The outputs of `S` are *values*. A new entry `e`, such as a slot with a message, has the
output `H′(name e, v)` for the value `v` of `cell e`. -/
@[reducible] def hashed (Y : Type) {En : Type} (cell : En → S.Entry) (name : S.Pub → En → Prog Q R J) :
    System (Q ⊕ J × S.Out) (Two R fun _ => Y) := { S with
  Entry := En, Out := Y, start := left S.start, output := fun k e s => outer Y (name k e) (S.output k (cell e) s),
  act := fun k a s => left (S.act k a s), opens := fun l e => S.opens l (cell e), peek := fun k p s => left (S.peek k p s) }
/-- The system with an oracle that tests a guess at an output, in place of its peeks. -/
@[reducible] def checked : System Q R := { S with
  Peek := S.Entry × S.Out, Seen := fun _ => Bool, peek := fun k p s => (decide <| · = some p.2) <$> S.output k p.1 s }
/-- The system in which a guess is an act with no answer, which opens nothing. -/
@[reducible] def guessing : System Q R := { S with
  Act := S.Act ⊕ S.Entry × S.Out, Ans := Two S.Ans fun _ => Unit,
  act := fun k => fun | .inl a, s => S.act k a s | .inr _, s => pure ((), s),
  done := fun | .inl a, r => S.done a r | .inr _, _ => true,
  opens := fun l => S.opens (l.filterMap fun a => a.1.getLeft?.map (·, a.2)) }
/-- **Prediction in time:** some guess at an entry that was fresh when it was made is the output at the last state. -/
def foretells : S.guessing.Goal Unit := fun _ s => anyOf s.2.2.tails fun
  | ⟨.act (.inr g), _⟩ :: l => (fun y => Fresh l g.1 ∧ y = some g.2) <$> S.output s.1 g.1 s.2.1
  | _ => pure False
end System
end Vrf.Core
