import Vrf.Core.Statement.PinsScheme
import Vrf.Core.Statement.PinsGroup
import Vrf.Core.Statement.Reductions
/-! # Pins on arguments: which key, member, ring, message and cell each game reads -/
noncomputable section
namespace Vrf.Core.Pins
open Classical Common Quantum

/-- True outputs and tags are hashed with their own key. -/
def HashedKeys : Prop := ∀ (g : (z : Empty ⊕ (ℕ × ℕ) × ℕ) → Two Nothing (fun _ => ℕ) z) k x, let H v := g (.inr ((k, x), v))
  fixed g (((truth fun k x => some (k + x)).hashed ℕ).at' k x) = .pure (some (H (k + x))) ∧
  fixed g ((pad.hashed ℕ).eval k 1 3) = .pure (some (g (.inr ((k, 3), 4))))
/-- `Spread` bounds every value, a test of a guess refuses a gap, and a refused act stays refused beside guesses. -/
def Measures : Prop := (∀ (a : Bool) ε, Spread (.pure a) ε ↔ 1 ≤ ε) ∧
  toy.checked.real .closed (fun _ => (· = false) <$> req toy.checked (.peek (0, 0))) = 1 ∧
  toy.guessing.chance .closed toy.foretells (asks toy.guessing [.act (.inl 9), .act (.inr (9, 9)), .act (.inl 1), .act (.inl 2)] ()) = 1
/-- The gap at `true` shows the output at `false`. -/
@[reducible] def gappy : System Empty Nothing :=
  { leaky false with Entry := Bool, output := fun _ e s => pure (if e ∧ s then none else some s), opens := fun _ _ => False }
/-- No simulator reads a closed entry when it decides on a gap. -/
def GapsBlind : Prop := ∀ M : gappy.Sim, 1 / 2 ≤ M.delta .closed (fun _ => bit) fun _ => do
  let u ← req gappy (.output true); let y ← req gappy (.output false); pure (y = some (decide (u = none)))
/-- A request for the output does not excuse mauling or framing. A proof for one ring does not excuse framing on another, the
empty ring counts, and verdicts read the message. -/
def Excuses : Prop :=
  (let U := two true false; (counter.system U).chance .closed (Scheme.mauls U) (asks _ [.output (0, 3)] (0, 3, 3)) = 1) ∧
  (let S := circle.system 2 true;
    S.chance .closed circle.frames (asks S [.output (0, 3)] (0, 3, [1], 3, 5, 3)) = 1 ∧
    S.chance .closed circle.frames (asks S [.act (.prove 0 [1, 2] 3 5 false)] (0, 3, [1], 3, 5, 3)) = 1 ∧
    S.chance .closed circle.forges (asks S [] ([], 3, 5, 3)) = 1 ∧
    S.chance .closed circle.forges (asks S [.act (.prove 0 [1] 3 5 true)] ([1], 3, 5, 3)) = 1) ∧
  ∀ (Q : Type) (R : Q → Type) (S : Ring Q R) l x m p, S.check (l, x, m, p) = S.verify l x m p
/-- Theft reads the inputs proved before the corruption, and not those proved after it. -/
def Theft : Prop :=
  let S := counter.system { two true false with theft := fun X => {_x | 5 ∈ X} }
  let w (l : List (counter.Act 2)) := S.chance .closed (S.predicts 1) (asks S (l.map .act) [((0, 3), 3)])
  w [.prove 0 5 false, .corrupt 0] = 0 ∧ w [.corrupt 0, .prove 0 5 false] = 1
/-- Owners of tags draw their keys apart. -/
def TagKeys : Prop :=
  let T : Tag Empty Nothing := { pad with keygen := (fun b => (b.toNat, 0)) <$> sample bit }
  (T.system 2).real .closed (fun k => pure (k 0 = k 1)) = 1 / 2
/-- Votes are checked under their member's name: here those of member 1 are refused. -/
def Names : Prop :=
  let T : Threshold Empty Nothing 3 := { panel with valid := fun _ _ i _ _ => pure (i != 1) }
  let ρ : T.Rules := ⟨fun _ _ x => pure (some x), Threshold.atLeast 2, fun _ _ => False, Threshold.adaptive 1⟩
  let w {α : Type} (win : (Threshold.system ρ).Goal α) g :=
      (Threshold.system ρ).chance .closed win (asks _ [.act (.send 0 5), .act (.send 1 5)] g)
  w (Threshold.mutes ρ fun _ _ => True) (0, 3) = 0 ∧ w (Threshold.mutes ρ fun _ _ => True) (1, 3) = 1 ∧
  w (Threshold.stalls ρ fun _ => True) (5, 3, ![some 3, none, none]) = 1 ∧
      w (Threshold.stalls ρ fun _ => True) (5, 3, ![none, some 3, none]) = 0
/-- A simulator that answers a peek, or a blind one that answers an oracle call, with a trace or a draw is not still. -/
def Stills : Prop :=
  (∀ k, ¬ System.Sim.Still (S := leaky true) { copies false with peek := fun _ _ => sample bit } (fun _ => bit) k) ∧
  let S : Ring Unit fun _ => Bool := ⟨Unit, Unit, Unit, Unit, Unit, Unit, Unit, Unit, pure ((), ()), fun _ _ => pure none,
    fun _ _ _ _ _ => pure (none, ()), fun _ _ _ _ => pure none⟩
  let M : S.Blind 1 := ⟨Bool, Empty, Nothing, fun _ => .pure (), pure (fun _ => (), false), fun _ t => pure (t, !t),
    fun _ _ _ _ _ t => pure (((), ()), t)⟩
  (∀ k, ¬ M.Still (.pure ()) k) ∧
    (Env.fixed fun _ => false).Pr ((M.game (.pure ())).run (fun _ => do pure ((← left (call ())) ≠ (← left (call ())))) ()) = 1
/-- At one value for each call, `Played` with a pointwise host is what note 000001 asks of a game in the quantum random oracle model. -/
def PlayedOne : Prop := ∀ (I Q G α : Type) (R : Q → Type) (RG : G → Type) (c : Code I R α Unit RG Prop) o,
  PlayedBy (c.run · ()) o c ↔ Law.Pointwise o (fun _ => true) 1 c.host ∧ Played c o 1
/-- Both values of δ are needed to bound pseudorandomness: for each world, a tester has an advantage while δ there is 0. The simulator
answers a peek with `true`. A number above 1 is no game. -/
def NeedsBoth : Prop :=
  (let S := leaky true; let M : S.Sim := { copies false with peek := fun _ _ => pure true }; let μ := fun _ : Unit => bit
    let A (P : Option Bool → Bool → Prop) : S.Tester := fun _ => do
      let y ← right (right (call ())); P y <$> call (R := S.Tests) (.inr (.inl (.peek ())))
    let w P b := M.delta .closed μ ((S.answers μ b).run (A P))
    (let P y u := y = some true ∧ u = false; S.pseudorandom .closed μ (A P) = -(1 / 4) ∧ w P true = 0) ∧
    let P y u := y = some u; S.pseudorandom .closed μ (A P) = 1 / 2 ∧ w P false = 0) ∧
  ¬ Judged fun (_ : Env Empty Nothing) (_ : Unit → Common.Closed Unit) => 2
end Vrf.Core.Pins
