import LedgerRules.RegistryIds
import SignerRows.ParameterSets
/-! The numbers of a pinned shape, from the rows that its key hashes. -/
namespace CompiledCircuits.DerivationTables
open LedgerRules.BackendDecider
/-- S = rows with their files; x = mw, one, lh, lv, lb, sn, sd -/
def shpOf (S : Array Sp) (x : ℕ → ℕ) : Option Shp := let r := fun i => (S.find? (·.id = i)).getD ⟨0, 0, 0, 0, 0, #[], .empty⟩; let c := (Array.range 66).map fun i => wd (r i).b 2 - wd (r i).b 1
  let ic := (r 1).ib; let ip := (r 5).ib; let nc := nbOf S ic; let np := nbOf S ip; let hc := 58 + 6 * nc + 3 * ic; let hp := 58 + 6 * np + 3 * ip; let kw := (r 16).ch; let kc := (r 17).ch
  if h : (16 < hc ∧ 16 < hp) ∧ c.getD 1 0 = c.getD 5 0 ∧ x 4 < 2 ^ 20 ∧ (kw ≤ 98 ∧ kc ≤ 98) ∧ 0 < kc ∧ 0 < x 5 then some ⟨fun i => (r i).e, (c.getD · 0), fun i => (r i).r0, hc, hp, nc, ic, np, ip, x 0, x 1, x 2, x 3, x 4, kw, kc, x 5, x 6, h, shpBuilt.g, 2, false, shpBuilt.G⟩ else none
/-- the numbers S with the row text of set P for the chain id word net -/
@[reducible] def sig (P : List TowerField.K → VerifierRows.Par) (net : LedgerRules.ChainCircuits.W4) (S : Shp) : Shp := { S with G := VerifierRows.stm (P (LedgerRules.ChainCircuits.encW net).l) realC }
end CompiledCircuits.DerivationTables
