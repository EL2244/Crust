import RecursiveGate.Ends
/-! The test recAll with its parts run side by side. -/
namespace RecursiveGate
open LedgerRules.BackendDecider CompiledCircuits CompiledCircuits.DerivationTables RecursiveGate.RootCheck
def Gt.okP (g : Gt) : Bool := (g.S.all fun s => g.X.lo s.id = s.r0 ∧ g.X.hi s.id = s.r1 ∧ g.X.dom s.id = s.e[6]! / 2 ^ 32) && okR g.key g.k g.S g.kids && (blkEq g.k && CarryBlocks.wideEq g.k) &&
  let t := (g.S.toList.map (·.e)).eraseDups.map fun a => (a, shOf a); let R := Rg.of g.key g.k g.S g.kids (memo t shOf); (par (g.one R) R.ids.reverse.toArray).all id
theorem Gt.okP_eq (g : Gt) : g.okP = g.ok := by simp only [okP, ok, par_eq, List.map_toArray, List.all_toArray, List.all_map, List.all_reverse, Function.id_comp]
variable [S : Shp] (c : CompiledCircuits.Cfg) (z : DerivationTables.Fs) (ct : ℕ → CarryBlocks.Ct) (a : ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC) (key : LedgerRules.ChainCircuits.W4)
def recP : Bool := let x := Task.spawn (prio := .dedicated) fun _ => recWide c z ct key; let y := Task.spawn (prio := .dedicated) fun _ => (gtH c z ct a key).okP
  (x.get && fitB && y.get) && (rootB key z.k (reg z.b) 65 11 7 && CompiledCircuits.MaskedVerifierText.firstOk (HiddenChild.text (HiddenChild.SP c.chid)) rung(62, 82))
theorem recP_eq : recP c z ct a key = recAll c z ct a key := by rw [recAll, ← Gt.okP_eq]; rfl
#print axioms recP_eq
end RecursiveGate
