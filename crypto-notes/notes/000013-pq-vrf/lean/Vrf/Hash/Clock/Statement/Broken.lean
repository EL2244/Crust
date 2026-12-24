import Vrf.Hash.Clock.Statement
/-! # Owners that break a rule lose the game -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common
variable {s : Shape} {X Msg Msg' : Type} (H : Point s Msg' → Calls X Node) (T : Mount s X Msg Msg')

/-- **Release before the tick.** The owner puts off the tick that follows a signature until the next request. -/
@[reducible] def late : Evolving X (fun _ => Node) Msg :=
  let due (u : State s × Bool) := if u.2 then tick H u.1 else pure u.1
  { clocked H T with
    St := State s × Bool
    keygen := (fun k => (k.1, k.2, false)) <$> (clocked H T).keygen
    tick := fun u => do pure (← tick H (← due u), false)
    sign := fun p u m => do
      let u ← due u; let r ← spend H u (T.label p.1 m) u.keys; pure (r.1, { u with keys := r.2 }, r.1.isSome) }
/-- **Rollback.** The clocks tick, but the count of spent keys returns to its value before the signature. -/
@[reducible] def rolled : Evolving X (fun _ => Node) Msg :=
  { clocked H T with
    sign := fun p u m => do
      let r ← spend H u (T.label p.1 m) u.keys; (r.1, ·) <$> if r.1.isSome then tick H u else pure u }
/-- All keys of a run read the clock of the first. -/
def share : Point s Msg' → Point s Msg'
  | .clock x _ => .clock x 0
  | .tick k j x => .tick (s.key (k / s.m) 0) j x
  | p => p
/-- **A shared clock.** -/
@[reducible] def shared : Evolving X (fun _ => Node) Msg := clocked (H ∘ share) T
/-- Some classical thief with 2^15 queries forges almost always. -/
def Loses (S : Evolving X (fun _ => Node) Msg) : Prop :=
  ∃ A : S.Thief, (∀ i, Law.Calls Sum.isLeft (A i) (2 ^ 15)) ∧ 1 - 1 / 2 ^ 14 ≤ S.forges (rom X) A
def Broken : Prop := ∀ (X : Type) (e : Point (eights 13) (Unit × Bool) ↪ X),
  let T : Mount _ X Bool _ := .listed (pure ()) fun _ => ()
  Loses (late (oracle e) T) ∧ Loses (rolled (oracle e) T) ∧ Loses (shared (oracle e) T)
/-- The count of queries matters: 2^144 classical queries wind a clock back and break the scheme itself. -/
def Needs : Prop := ∀ (X : Type) (e : Point (eights 13) (Unit × Bool) ↪ X),
  let S := clocked (oracle e) (.listed (Msg := Bool) (pure ()) fun _ => ())
  ∃ A : S.Thief, (∀ i, Law.Calls Sum.isLeft (A i) (2 ^ 144)) ∧ 1 - 1 / 2 ^ 14 ≤ S.forges (rom X) A
end Vrf.Hash.Clock
