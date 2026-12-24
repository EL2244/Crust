import Vrf.Qrom.Statement.Until
import Vrf.Qrom.Witness.Needs
/-! # Controls for Until -/
noncomputable section
namespace Vrf.Qrom.Witness
open Classical Common Quantum
variable {Q Z : Type} {R : Q → Type} {V : Z → Type}

/-- The games with another second host, as in Until. -/
def swapped (G : Games R V) (host : (x : Q) → G.σ → Prog Z V (R x × G.σ)) : Games R V :=
  { G with host := fun b => if b then G.host true else host }
abbrev never : Q → Bool := fun _ => false
/-- Two messages. -/
def twice : Prog Unit (fun _ => Unit) Unit := .ask () fun _ => .ask () .ret
/-- The state is a flag that no host of the game sets, and hit is the event. -/
abbrev flagged (hit : Bool → Prog Z V Prop) : Games (fun _ : Unit => Unit) V :=
  ⟨Bool, pure false, fun _ _ s => pure ((), s), fun s _ => hit s⟩
/-- The hosts must agree before the event. A host that sets the flag brings the event. -/
def UntilSame : Prop := let G : Games _ Nothing := flagged fun s => pure (s = true)
  (∀ s x, NoDraw (G.hit s x)) ∧ G.event .closed never twice = 0 ∧
  (swapped G fun _ _ => pure ((), true)).event .closed never twice = 1
/-- The event must not be drawn. A coin is never surely false, so the premise on the hosts holds for each host. -/
def UntilNoDraw : Prop := let G : Games _ Nothing := flagged fun s => .draw (unif Bool) fun c => .ret (s = true ∨ c = true)
  (∀ g x s, fixed g (G.hit s x) ≠ .pure False) ∧ G.event .closed never twice = 3 / 4 ∧
  (swapped G fun _ _ => pure ((), true)).event .closed never twice = 1
/-- The world must be a mixture of tables. A host that makes one more call agrees on each table, and the counter sees it. -/
def UntilTabled : Prop := let G : Games _ Count := flagged fun _ => .ask (.inr ()) fun n => .ret (n = 1)
  let host (_ : Unit) (s : Bool) : Prog _ Count (Unit × Bool) := .ask (.inl ()) fun _ => .ret ((), s)
  (∀ s x, NoDraw (G.hit s x)) ∧ (∀ g x s, fixed g (G.host false x s) = fixed g (host x s)) ∧
  G.event counter never twice = 0 ∧ (swapped G host).event counter never twice = 1
def UntilClaim : Prop := UntilSame ∧ UntilNoDraw ∧ UntilTabled

theorem untilClaim : UntilClaim := by
  refine ⟨⟨fun _ _ => trivial, ?_, ?_⟩, ⟨fun g x s h => ?_, ?_, ?_⟩, fun _ _ _ => trivial, fun _ _ _ => rfl, ?_, ?_⟩
  iterate 2 simp [Games.event, Games.watch, swapped, twice, Env.Pr, Env.closed, Env.law_fixed, fixed, bind, Prog.bind, Prog.serve, pure]
  · have := congrFun (congrArg DFunLike.coe h) True
    cases s <;> simp [fixed] at this
  · simp [Games.event, Games.watch, twice, Env.Pr, Env.closed, Env.law_fixed, fixed, bind, Prog.bind, Prog.serve, pure]
    norm_num [ENNReal.toReal_add, ENNReal.mul_eq_top]
  · simp [Games.event, Games.watch, swapped, twice, Env.Pr, Env.closed, Env.law_fixed, fixed, bind, Prog.bind, Prog.serve, pure]
  all_goals simp [Games.event, Games.watch, swapped, twice, Env.Pr, Env.law, counter, LiftWitness.counting, bind, Prog.bind, Prog.serve, lawWith, pure, PMF.pure_map]
end Vrf.Qrom.Witness
