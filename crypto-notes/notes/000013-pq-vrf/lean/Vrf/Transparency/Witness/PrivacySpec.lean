import Vrf.Transparency.Statement.Privacy
import Vrf.Nizk.Witness.Spec
/-! # A small directory: the premises of Theorem 2 hold, honest runs are served, and weaker games are lost -/
noncomputable section
namespace Vrf.Transparency.Toy
open Classical Common Vrf.Nizk Vrf.Core

/-- Keys, inputs and labels are bits, and a label is the input plus the key. A public key says only whether it is real. -/
def lab : Labelling (G := Empty) (fun _ => Unit) Bool Bool Bool Bool where
  keygen _ := (·, true) <$> sample (unif Bool)
  opens p _ := p = true
  label k _ u := xor k u
  fits _ _ := True
  honest _ _ := ⟨rfl, trivial⟩
  fake _ := pure false
  next _ _ := unif Bool
/-- Proofs are a fixed bit, and the verifier decides the statement. -/
def mute {S W Z : Type} (rel : S → W → Prop) (V : Z → Type) : System rel V Bool W where
  prove _ _ := pure (some false)
  verify s _ := pure (∃ w, rel s w)
  once := False
  σ := Unit
  start := ()
  set _ _ := none
  simulate _ u := pure (some false, u)
  secret := id
  guess _ _ := []
  extract _ s _ := Witness.solve rel s
abbrev Sys := System lab.rel (fun _ : Empty => Unit) Bool (Bool × Bool)
abbrev Att := Prog (Call ((Empty ⊕ Bool) ⊕ Empty) Bool 2) (Call.Reply (Hashes (fun _ => Unit) Bool Bool fun _ => Unit) Bool Bool Bool Bool)
abbrev Fr := Front (fun _ : Empty => Unit) Bool Bool Bool Bool Bool (fun _ : Empty => Unit) Bool (Says Bool Bool Bool) 2
def chance (Γ : Sys) (F : Fr Prop) : ℝ := (world .closed .pure fun _ => .pure ()).Pr (lab.real Γ F)
/-- The game with two generations and one shard. -/
def game (A : Att Prop) (b : Bool) : Fr Prop := Prod.fst <$> run (fun l => [l]) b A
/-- The game in which the front's books pass through `f c` before the call `c`. -/
def lax (f : Call ((Empty ⊕ Bool) ⊕ Empty) Bool 2 → Books Bool Bool Bool 2 → Books Bool Bool Bool 2) (A : Att Prop) (b : Bool) : Fr Prop := do
  let p : Bool ← call (Back.pub 0 false)
  Prod.fst <$> A.serve (fun c t => front (fun l => [l]) b c (f c t)) ⟨0, false, p, [], [], [], [], none⟩
/-- All labels are made with the first key. -/
def stuck (F : Fr Prop) : Fr Prop := F.via fun | .label _ l x => call (Back.label 0 l x) | c => call c
def Wins (Γ : Sys) (F : Bool → Fr Prop) : Prop := chance Γ (F true) = 1 ∧ chance Γ (F false) = 0
def Even (A : Att Prop) : Prop := chance (mute _ _) (game A true) = chance (mute _ _) (game A false)

/-- Insert, look up, rotate, look up again. All is served, the labels agree, and the rotation's statement is true. -/
def honest : Att Prop := do
  let y : Option Bool ← call (Call.insert true)
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true, false])
  let r : Option (Bool × List (Bool × Bool) × List (Option Bool)) ← call Call.rotate
  let c : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true])
  pure (∃ v v', y = some v ∧ a = some (true, [v, !v], some false) ∧ r = some (true, [(v, v')], [some false]) ∧
    c = some (true, [v'], some false) ∧ ∃ w, lab.rel (.rotate true true [(v, v')]) w)
def Premises : Prop := let Γ : Sys := mute _ _; let ν : (z : Empty) → PMF Unit := fun _ => .pure ()
  ¬ Γ.once ∧ Γ.Lawful 0 0 0 0 ∧ Γ.Hides ν (fun _ _ => 0) ∧ (∀ w, id (Γ.secret w) = w) ∧ lab.Stray 0 ∧
  Γ.Complete ν (fun _ => 0) ∧ Γ.Sound ν (fun _ => 0) ∧ ∀ b, (run (fun l => [l]) b honest).Fits 0 3 ∧ chance Γ (game honest b) = 1

/-- What the game allows: a theft and lookups before the generation of the challenge, and a theft of an old key after it. -/
def before : Att Prop := do
  let k : Option Bool ← call (Call.steal 0)
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true, false])
  let r : Option (Bool × List (Bool × Bool) × List (Option Bool)) ← call Call.rotate
  let y : Option Bool ← call (Call.challenge false true)
  let k' : Option Bool ← call (Call.steal 0)
  let r' : Option (Bool × List (Bool × Bool) × List (Option Bool)) ← call Call.rotate
  pure (k.isSome ∧ a.isSome ∧ r.isSome ∧ y.isSome ∧ k' = k ∧ r' = none)
/-- The challenged entry goes through a rotation with its proof. -/
def carried : Att Prop := do
  let y : Option Bool ← call (Call.challenge false true)
  let r : Option (Bool × List (Bool × Bool) × List (Option Bool)) ← call Call.rotate
  pure (∃ v v', y = some v ∧ r = some (true, [(v, v')], [some false]))
def Allowed : Prop := ∀ b, chance (mute _ _) (game before b) = 1 ∧ chance (mute _ _) (game carried b) = 1

def lookAfter : Att Prop := do
  let y : Option Bool ← call (Call.challenge false true)
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true])
  pure (a.map (·.2.1) = y.map ([·]))
def lookBefore : Att Prop := do
  let a : Option (Bool × List Bool × Option Bool) ← call (Call.lookup [true])
  let y : Option Bool ← call (Call.challenge false true)
  pure (a.map (·.2.1) = y.map ([·]))
def insertAfter : Att Prop := do
  let _ ← call (Call.challenge false true)
  let y : Option Bool ← call (Call.insert true)
  pure (y = none)
def insertBefore : Att Prop := do
  let y : Option Bool ← call (Call.insert true)
  let y' : Option Bool ← call (Call.challenge false true)
  pure (y = y')
def again : Att Prop := do
  let _ ← call (Call.challenge false true)
  let y : Option Bool ← call (Call.challenge true true)
  pure (y = none)
def stealBefore : Att Prop := do
  let k : Option Bool ← call (Call.steal 0)
  let y : Option Bool ← call (Call.challenge false true)
  pure (y = k.map not)
def stealAfter : Att Prop := do
  let y : Option Bool ← call (Call.challenge false true)
  let k : Option Bool ← call (Call.steal 0)
  pure (y = k.map not)
def stealRotate : Att Prop := do
  let k : Option Bool ← call (Call.steal 0)
  let _ ← call Call.rotate
  let y : Option Bool ← call (Call.challenge false true)
  pure (y = k.map not)
def readProof : Att Prop := do
  let r : Option (Bool × List (Bool × Bool) × List (Option Bool)) ← call Call.rotate
  let y : Option Bool ← call (Call.challenge false true)
  pure (r.map (·.2.2) = some [y.map not])
/-- Each attack gains nothing in the game, and wins for certain if one bar is lifted or one part is broken. -/
def Broken : Prop :=
  (Even lookAfter ∧ Wins (mute _ _) (lax (fun | .lookup _, t => { t with barred := [] } | _, t => t) lookAfter)) ∧
  (Even lookBefore ∧ Wins (mute _ _) (lax (fun | .challenge .., t => { t with looked := [] } | _, t => t) lookBefore)) ∧
  (Even insertAfter ∧ Wins (mute _ _) (lax (fun | .insert _, t => { t with barred := [] } | _, t => t) insertAfter)) ∧
  (Even insertBefore ∧ Wins (mute _ _) (lax (fun | .challenge .., t => { t with entries := [] } | _, t => t) insertBefore)) ∧
  (Even again ∧ Wins (mute _ _) (lax (fun | .challenge .., t => { t with barred := [] } | _, t => t) again)) ∧
  (Even stealBefore ∧ Wins (mute _ _) (lax (fun | .challenge .., t => { t with stolen := [] } | _, t => t) stealBefore)) ∧
  (Even stealAfter ∧ Wins (mute _ _) (lax (fun | .steal _, t => { t with first := none } | _, t => t) stealAfter)) ∧
  (Even stealRotate ∧ Wins (mute _ _) fun b => stuck (game stealRotate b)) ∧
  (Even readProof ∧ Wins (Witness.sending (mute _ _) (·.2)) (game readProof))

/-- Queries to the oracles of the proofs and proofs are counted, and other calls are free. -/
def Budget : Prop := ∀ q n, let F : Front (fun _ : Unit => Unit) Unit Unit Unit Unit Unit (fun _ : Unit => Unit) Unit Unit 1 _ := do
    let _ ← call (Back.pass (.inl (.inl ()))); let _ ← call (Back.pass (.inl (.inr ()))); let _ ← call (Back.pass (.inr ()))
    let _ ← call (Back.pub 0 false); let _ ← call (Back.label 0 false ()); let _ ← call (Back.key 0)
    call (Back.prove () 0 0 false)
  F.Fits q n ↔ 1 ≤ q ∧ 1 ≤ n
/-- One generation: a distinguisher that reads the public key tells it from an ideal one, one that compares two labels gains
a half, and one that reads a single label gains nothing. A labelling whose ideal keys are opened is not `Stray`. -/
def OneGeneration : Prop := let W := world (V := fun _ : Empty => Unit) .closed PMF.pure fun _ => .pure ()
  lab.fresh W 0 ((· = true) <$> call Tell.pub) = 1 ∧ lab.fresh W 0 ((· = true) <$> call (Tell.label true)) = 0 ∧
  lab.fresh W 0 (do let y : Bool ← call (Tell.label true); let y' : Bool ← call (Tell.label false); pure (y ≠ y')) = 1 / 2 ∧
  lab.fresh W 0 (do let y : Bool ← call (Tell.label true); let y' : Bool ← call (Tell.label true); pure (y = y')) = 0 ∧
  ∀ ε < 1, ¬ Labelling.Stray { lab with fake := fun _ => pure true } ε
end Vrf.Transparency.Toy
