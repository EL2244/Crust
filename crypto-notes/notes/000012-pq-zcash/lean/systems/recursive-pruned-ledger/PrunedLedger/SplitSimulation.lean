import PrunedLedger.PlayIsRealGame
import PrunedLedger.DecodedNodes
import Ledger.PlaySizeBounds
import PrunedLedger.HidingCorollary
/-! The simulation theorem with Leak and Sim as two machines -/
namespace PrunedLedger.LedgerResults
open Hide Guard
variable {P : Rows} {S : Setup} {U : Nat}
/-- **Simulation.** The real hiding game against Sim with Leak, two machines joined by Leak's messages. -/
theorem privacy_simulation (hP : P.Ok) (hS : S.Correct) {N Q Z : Nat} (hN : 0 < N) (A : Adv U)
    (hb : Bounded N Q Z (ideal (playG P S A) .init) fun _ => none) : ∃ s₀, ∀ s, s₀ ⊆ s →
      |Ex N s (fun ω => if gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0)
        - pr N true (simulated P S A) (fun _ => none)| ≤ Q * Z / N :=
  ⟨_, fun s hs => by
    have := sound_eager hN _ hb s hs
    simp only [playG_eq hP hS] at this; rw [← er_all, Split.pr_er]; exact this⟩
/-- the game whose counters are read is the simulated one, with notes and flags added -/
theorem privacy_counters_sim (A : Adv U) : Split.er (ideal (playG P S A) .init) = simulated P S A := er_all A
/-- in a move Leak reads the values of mask and order coins only -/
theorem privacy_leak_decodes (rs μ) (h : Hon U T) (m) : (Split.moveL P (envT S rs) μ h m).Decodes
    fun x => ∃ K q z, x = coin .h K q z 7 0 ∨ ∃ i, x = coin .h K q z 0 i := Split.move_dec _ μ h m
/-- all moves but Credit, for a 2-of-3 account, in branch b; the opened cm is tested against H -/
def walk (b : Nat) : Adv 2 :=
  .move (.address 0 0) fun _ => .move (.plan 1 ⟨[], [(.addr 0 1, 30)], .addr 0 2, 5, 3, -35, 77, [b], 9, [9]⟩ (.fresh 0)) fun _ =>
  .move (.release 0 [] 0 1) fun r => .move (.opn (.out 0 0)) fun o => .move (.list 0 1 (.out 0 0) 3) fun _ =>
  .move (.cache 0 1 (.out 0 0)) fun _ => .move (.view 1) fun _ => .move (.job 0 0) fun _ => .move (.jobS 0 0) fun _ =>
  .move (.press 0) fun _ => .move (.corrupt 1) fun _ => .move (.steal 0) fun _ =>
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
theorem walk_small : Small (playG rows (toy .Eo 2) (walk 0)) 9999999 ∧ Small (playG rows (toy .Q 2) (walk 0)) 9999999 := by
  constructor <;> repeat kstep
/-- the premises are met, under Eo and Q, and the real game runs to its end -/
theorem privacy_example {N} : rows.Ok ∧ ToySizeRuns.S.Correct ∧ ∀ f ∈ [M.File.Eo, .Q],
    (Bounded N 10000000 10000000 (ideal (playG rows (toy f 2) (walk 0)) .init) fun _ => none) ∧
    gameR rows (toy f 2) (PrunedLedger.envR (toy f 2) fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a) (walk 0)
      ⟨[], [], []⟩ ⟨[], [], []⟩ = true :=
  ⟨rows_ok, ToySizeRuns.S_ok, List.forall_mem_cons.2 ⟨⟨(small_bounded _ _ walk_small.1).1,
    by decide +kernel⟩, List.forall_mem_singleton.2 ⟨(small_bounded _ _ walk_small.2).1, by decide +kernel⟩⟩⟩
end PrunedLedger.LedgerResults
