import PlainWords.ChainTest
import PlainWords.BranchTable
import PlainWords.BytesToStatements
/-! If the test of chain_safe returns true on the test network, the hypotheses of fin hold for each block proof of the chain that has the size that fin names. -/
set_option maxRecDepth 20000
namespace CompiledCircuits.Cfg
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.Safe.Fam List LedgerRules.ChainCircuits.TransparentLane LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory CompiledCircuits.FrameRows TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes CompiledCircuits.DerivationTables
open RecursiveGate hiding Asg Rg
open LedgerRules (Bytes)
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {sh : Rgy} {ex : Ex} {m : PS W4} {cap cbLn : ℕ} {L : Lim} {S : Shp} {z : Fs} {ct : ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct} {sv : AdQ}
  {ad : ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC} {st : Bytes → Bytes} {ln v0 sub : ℕ} {raw : List Raw}
  {n : ℕ} {Fl : ℕ → Fil} {E : Array Cx} {find : UInt64 → ℕ} {ix : TowerField.K → ℕ} {P : List HistoryLog.Pf} {P' : List ServiceLog.Pf} {J : ℕ × Pack W4 × Bytes → ℕ}
  {f : Cs W4 → (Array (Call W4) × (Call W4 → ℕ)) × (W4 → Option (Call W4)) × (W4 → Option (Call W4))} {N : List (LedgerRules.Safe.HN W4 × Quo W4)}
/-- A block proof's check and name do not read the size of mergeable proofs. -/
theorem pool_free (g : Gt) (r : Rgy) (x o P p e) : nodeR o P {r with pool := x} true e g.Vf p = nodeR o P r true e g.Vf p ∧ g.nm {r with pool := x} o P p e = g.nm r o P p e := ⟨rfl, rfl⟩
open PlainRecursion Kit in
attribute [local irreducible] forW rootW kidsB shutB tabX treeW Gt.ok Gt.Loc Gt.nm Gt.Vf AllK AllSK recWide recAll fitB RootCheck.rootB mixX chainParts chainOf kA Check in
/-- On the test network, the hypotheses of fin hold for each block proof of the chain, given that it has the 59,840 bytes of the 81 kB variant. -/
theorem fin_met {a : Ln3 σ τ ρ} {key} (t : (chainParts (testRow a key) sh ex m cap cbLn L shpBuilt z ct sv ad st ln v0 sub raw n Fl E find ix P P' J f N).all (·.get) = true) :
    letI := shpBuilt; let g := gtH testCfg z ct ad key; let Cs := Calls (treeW g.R Fl) E find
    recAll testCfg z ct ad key = true ∧ ∃ k, ∃ y ∈ chainOf (testRow a key) sh ex L shpBuilt z ct ad st ln v0 sub raw k, ∀ q ∈ y.2.2.2.2, let e := (st q.2.2).tail; e.length = 59840 →
      let M := g.nm (rg key) testOps testCfg.P q.2.1 e; Check key g.Vf q.2.1 e ∧ g.Loc (g.Blocks Cs) (WB realC Cs) M.2 M.1 := by
  obtain ⟨k, y, c, ⟨i, o⟩, -, -, w, -⟩ := chain_met t
  obtain ⟨_, -, u, -⟩ := rec_chainP o
  refine ⟨(u 0 i).2.1, k, y, c, fun q v => ?_⟩
  intro e l; obtain ⟨w, x⟩ := w q v
  have d : [sh.n, sh.rk + 2, sh.top] = [175, 3, 65] := by
    simp only [mixAll, mixS, mixK, all_cons, all_nil, i, Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.and_true, decide_eq_true_eq] at o; exact o.1.1.2.2
  have s : sh.blk = 59840 := by
    simp only [nodeR, form, Bool.and_eq_true, beq_iff_eq, if_true] at w; exact w.1.2.2.symm.trans l
  have r : rgy (fun _ => sh) (testRow a key).2.1.pin = {rg key with pool := sh.pool} := by
    simp only [cons.injEq, and_true] at d; obtain ⟨_, _, _, _, _, _, _⟩ := sh; obtain ⟨rfl, d, rfl⟩ := d; obtain rfl := Nat.add_right_cancel (m := 2) (k := 1) d; cases s; rfl
  rw [r, (pool_free ..).1, show (I0 (tab_ex k)).o = testOps from oe] at w; rw [r, (pool_free ..).2, show (I0 (tab_ex k)).o = testOps from oe] at x
  exact ⟨(check_iff (o := testOps) rfl).1 w, x⟩
#print axioms fin_met
end CompiledCircuits.Cfg
