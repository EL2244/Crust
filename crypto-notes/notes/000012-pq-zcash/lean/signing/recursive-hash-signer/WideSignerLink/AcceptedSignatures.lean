import RecursiveNode.JoinedDerivation
import LedgerRules.GlueRowOpening
import LedgerRules.SpreadFill
import LedgerRules.GroundSigSound
/-! A table that passes the test at the set WordSigSet.std gives signatures that WordSigSet.verify accepts, in both back ends (row_vf: with true calls and short of a collision). -/
namespace WideSignerLink
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe CompiledCircuits CompiledCircuits.FrameRows
theorem metWords (ctx) {a u : W4} {σ} (h : (WordSigSet.stm (WordSigSet.Set.of realC ctx WordSigSet.std)).Met realC ((encW a).l ++ (encW u).l) σ) :
    WordSigSet.verify realC (WordSigSet.Set.of realC ctx WordSigSet.std) (encW a) (encW u) (WordSigSet.sigOf (WordSigSet.Set.of realC ctx WordSigSet.std) realC σ) = true :=
  WordSigSet.met_verify _ (show 84 < 2 ^ 64 by decide) (show 77 ≤ 80 by decide) h
/-- recursive: the pair (a, u) that a step opens (rl_app2, g_app2) has an accepted signature, read off the table, short of a collision of the two openings -/
theorem row_vf {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} (s : x.Sat Lg) (ctx) {D j p L g} {a u : W4}
    (c : rowR.checkCL I.cv [WordSigSet.stm (WordSigSet.Set.of realC ctx WordSigSet.std)] x.1.b x.1.cap j false p L [g] = true)
    (e : ((grp ((p.port.map (·.2)).map x.2)).map decW).head? = some (I.o.H 1033 [a, u])) (nc : NC I.o.H (zero I.o) D)
    (h : (1033, [a, u]) ∈ D) (b : (1033, [(wit L decW x.2).w 0, (wit L decW x.2).w 1]) ∈ D) :
    WordSigSet.verify realC (WordSigSet.Set.of realC ctx WordSigSet.std) (encW a) (encW u) (WordSigSet.sigOf (WordSigSet.Set.of realC ctx WordSigSet.std) realC fun i => ev x.2 (g.2.var i)) = true := by
  have r := row_met hL s c
  have := List.cons.inj (nc.args h b (Option.some.inj (e.symm.trans r.1))).2
  rw [this.1, (List.cons.inj this.2).1]
  exact metWords ctx r.2.1
open TowerProofs.SliceQuantum in
/-- spread back end: a table that passes the test meets the spread checks, with an accepted signature, read off the table, at each port -/
theorem spread_vf {I : Inst} {P : LedgerRules.ChainCircuits.Par} {Hs : Hist} {r d : Nat} {ex : ByteArray} {n id : Nat} {p : Prog} {L : Lay} (ctx) {gs y w}
    (k : (sRS P r d).checkG I.cv (WordSigSet.stm (WordSigSet.Set.of realC ctx WordSigSet.std)) ex n p L gs = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) :
    let i := Tr.sin.ofVars (.blank P (spreadAu P.C r d)) (wit L decW w)
    itemS (val I.o) i.1 = decW y ∧ ∃ l, RS I.o P Hs r d 1 (.s i.1) (.s i.2) = some l ∧
      ∀ z ∈ l, ∃ σ ∈ sigs gs w, WordSigSet.verify realC (WordSigSet.Set.of realC ctx WordSigSet.std) (encW z.1) (encW z.2) (WordSigSet.sigOf (WordSigSet.Set.of realC ctx WordSigSet.std) realC σ) = true :=
  have ⟨a, l, b, c⟩ := sS_ok (Hs := Hs) k t
  ⟨a, l, b, fun z m => have ⟨σ, n, q⟩ := c z m; ⟨σ, n, metWords ctx q⟩⟩
end WideSignerLink
#print axioms WideSignerLink.row_vf
#print axioms WideSignerLink.spread_vf
#print axioms CompiledCircuits.FrameRows.rl_app2
#print axioms CompiledCircuits.FrameRows.g_app2
#print axioms CompiledCircuits.sS_fills
