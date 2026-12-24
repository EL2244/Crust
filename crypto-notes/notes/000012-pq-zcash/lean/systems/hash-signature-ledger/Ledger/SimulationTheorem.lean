import PrunedLedger.BaseSimulation
import Ledger.PlaySizeBounds
import Ledger.ToyRuns
/-! Beside the simulation theorem -/
namespace PrunedLedger.LedgerResults
open Hide
variable {P : Params} {S : Scheme Nat} {U N Q Z : Nat}
/-- every play on terms, with a lazily sampled oracle on both sides, has such a theorem -/
theorem leak_sim_generic {τ} [DecidableEq τ] (hN : 0 < N) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none) :
    |pr N true (real p) (fun _ => none) - pr N true (ideal p .init) (fun _ => none)| ≤ Q * Z / N := sound hN p hb
/-- the code on terms, evaluated, is the real game, for every function ω -/
theorem leak_sim_reading (hP : P.Ok) (hS : S.Correct) (A : Adv U) (ω) :
    (play P S A).run ω = gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ := play_eq hP hS A
/-- Bad (a drawn word was seen, or an answer of H is a drawn word) costs at most QZ/N in the ideal game -/
theorem leak_sim_bad {τ} [DecidableEq τ] (hN : 0 < N) (b) (p : Play τ) (hb : Bounded N Q Z (ideal p .init) fun _ => none)
    (hc : Counted N Q (ideal p .init) fun _ => none) :
    pr N b (ideal p .init) (fun _ => none) ≤ prg N b (ideal p .init) (fun _ => none) + Q * Z / N :=
  (pr_le_prg hN b _ _ hb hc).trans (add_le_add le_rfl (bad_le hN p))

/-- deposit one note, release, open it, hand out both jobs, corrupt, steal, and test the opened cm against H -/
def walk : Adv 1 :=
  .move (.address 0 0) fun _ => .move (.plan 0 ⟨[], [(.addr 0 1, 30)], .addr 0 2, 5, 3, -35, 77, [4], 9, [9]⟩ (.fresh 0)) fun _ =>
  .move (.release 0 [] 0 1) fun r => .move (.opn (.out 0 0)) fun o => .move (.list 0 1 (.out 0 0) 3) fun _ =>
  .move (.job 0 0) fun _ => .move (.jobS 0 0) fun _ => .move (.corrupt 0) fun _ => .move (.steal 0) fun _ =>
  match r, o with
  | .form Y _, .words [pk, v, ψ, rcm] => .ask (.own, [rcm, pk]) fun κ => .ask (.cm, [κ, ψ, v]) fun cm =>
      .look fun B => .out (Y.pairs = [(cm, ψ)] ∧ B.v.length = 1 ∧ B.s.length = 1)
  | _, _ => .out false
open Lean Elab Tactic Meta in
/-- builds one step of the proof term; the kernel checks it at the end -/
elab "kstep" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars (← g.getType)))
  if t.isConstOf ``True then g.assign (mkConst ``True.intro); replaceMainGoal [] else
  let a := t.appFn!.appArg!; let m ← mkFreshExprSyntheticOpaqueMVar t.appArg!
  g.assign (mkApp4 (mkConst ``And.intro) a t.appArg!
    (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a.appFn!.appArg! a.appArg! (← mkEqRefl (mkConst ``true))) m)
  replaceMainGoal [(← m.mvarId!.intro1).2]
set_option maxRecDepth 100000 in
theorem walk_small : Small (play ToySizeRuns.P ToySizeRuns.S walk) 99999 := by repeat kstep
/-- the premise of simulation_game is met with Q = Z = 100000, for any N -/
theorem leak_sim_example : Bounded N 100000 100000 (ideal (play ToySizeRuns.P ToySizeRuns.S walk) .init) fun _ => none :=
  (small_bounded _ _ walk_small).1
theorem leak_sim_run : gameR ToySizeRuns.P ToySizeRuns.S (envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a) walk
    ⟨[], [], []⟩ ⟨[], []⟩ = true := by decide +kernel
end PrunedLedger.LedgerResults
