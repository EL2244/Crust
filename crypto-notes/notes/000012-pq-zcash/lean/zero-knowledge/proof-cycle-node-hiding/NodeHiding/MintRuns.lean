import NodeHiding.ToyLedgerTests
/-! Mints on the ledger's rule, run by the kernel on the toy ledger. -/
namespace NodeHiding.HidingResults
open PrunedLedger NodeHiding
def mintOf (cm : ℕ) : Form := ⟨⟨0, 0, 6, [], [], []⟩, 0, 0, [], 0, cm⟩
/-- show an address, mint to it, test credit of the written note; true iff the wallet finds it -/
def minted : Adv2 2 := .move (.address fun s => (if s then 1 else 0, 4)) fun
  | .words [pk] => .ask (.own, [7, pk]) fun κ => .ask (.cm, [κ, 8, 9]) fun cm =>
    .boxV ⟨0, 0, 0, cm, cm, [], none, none⟩ default [(.cm, [κ, 8, 9])] <|
    .move (.credit fun s => (if s then 1 else 0, 4, .plain ⟨pk, 9, 8, 7⟩, [[mintOf cm]])) fun
      | .words [1] => .out true
      | _ => .out false
  | _ => .out false
/-- a mint is credited on both sides; an entry without actions that holds a handle stops the game, one that
holds a new word does not -/
theorem mint_runs : ∀ s, let run := fun A : Adv2 2 => gameR ToySizeRuns.P ToySizeRuns.S toyE (A.side ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩
    run minted = true ∧ run (goesOn false fun Y _ => mintOf Y.cms) = false ∧ run (goesOn false fun _ _ => mintOf 12) = true := by
  decide +kernel
end NodeHiding.HidingResults
