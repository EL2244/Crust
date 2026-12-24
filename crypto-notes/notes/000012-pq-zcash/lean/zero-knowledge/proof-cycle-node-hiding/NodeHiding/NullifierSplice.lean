import NodeHiding.LedgerPrivacyInstance
/-! The premise on splices is needed for listed nullifiers too. -/
noncomputable section
namespace NodeHiding.HidingResults
open PrunedLedger NodeHiding World
/-- the chain holds the release and a foreign form with the listed nullifier of the change; side 0 tests the
change, side 1 the output -/
def nfSpliced : Adv2 2 := start false fun Y nf =>
  .move (.credit fun s => if s then (1, 3, .out 0 0, [[Y], [foreign nf]]) else (1, 5, .change 0 1, [[Y], [foreign nf]])) fun
    | .words [1] => .out true
    | _ => .out false
variable {Q : ℕ} {Tau Td Ξ St In X Str Os D₁ D₂ Pt Rc Ob : Type}
  (w : World 2 (Q + 5) Tau Td Ξ Unit St In X Str Os D₁ D₂ Pt Rc Ob) (τ : Tau) (ξ : Ξ) (hc : ∀ m, w.chk τ m ())
include hc in
theorem nullifier_wins (a s) : (w.byte PrunedLedger.ToySizeRuns.P PrunedLedger.ToySizeRuns.S never s (some true) τ ξ toyE (lift nfSpliced)
    ⟨[], [], [], [], [], []⟩ ⟨[], [], []⟩ ⟨[], []⟩ 0).eval id a = s ∧ (twoRuns nfSpliced s).1 = false := by
  have r : ∀ s, twoRuns nfSpliced s = (false, s) := by decide +kernel
  have m : Moves nfSpliced 5 := moves_start _ _ fun _ _ => ⟨by omega, fun r => by dsimp only; split <;> trivial⟩
  refine ⟨?_, by rw [r]⟩
  rw [byte_eval, run_lift _ _ w hc _ 5 _ _ _ _ m (by omega), show gameR _ _ _ _ _ _ = s from congrArg Prod.snd (r s)]
  cases s <;> rfl
end NodeHiding.HidingResults
