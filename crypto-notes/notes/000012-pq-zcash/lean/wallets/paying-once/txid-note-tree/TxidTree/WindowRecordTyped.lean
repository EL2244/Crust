import TxidTree.WindowRecord
/-! On a run of the base window, a record accepted on the first n blocks for a closed epoch f extends the base chain of records of the whole run. No premise on the filed set but 'no all-ones word'. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.TxidNoteTree
open Safe PrunedWindows
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {D : List (Call W)} {f : U}
theorem record_runB (hP : P.Ok) (od : Gap.Ord o.lt) (hn : NumInj o) (nc : NC o.H (zero o) D) {Q vs w} (r : Run o P (hGap P false Q) vs w) {bs : List (List (Mem W))}
    (v : vs.map View.pairs = bs.map pairsOf) {n dB dE x L M l s t u z rd} {p : Path W Bool} (shut : (f.toNat + 1) * 2^P.lgE ≤ n) (m : 2 ^ P.dF ≤ M) (n1 : one o ∉ setOf P false vs f.toNat) :
    let ep := (bs.drop (f.toNat * 2^P.lgE)).take (2^P.lgE)
    rc o (P.lgE + dE) ((bs.take n).map (blkR o P dB)) ⊆ D → nodeCalls o P dB P.lgE ep ⊆ D → (∀ b ∈ ep, Wf o dB b) → p.length = dE → ofBits (p.map (·.1)) = f.toNat →
    climbCalls o DomainTagNumber.nd x p ⊆ D → (val o).climb DomainTagNumber.nd x p = rtB o P dB (P.lgE + dE) (bs.take n) → CovB o D false f dB P.lgE x L →
    s.calls o ++ t.calls o ++ u.calls o ++ z.calls o ⊆ D → (∀ g ∈ L, rdCalls (rd g) ⊆ D) → top o no M l s t u z L rd = true →
    linkQuad (val o) (chQuad o false (setOf P false vs) f.toNat) (.ofNat f.toNat) (.ofNat f.toNat) [s.word o, t.word o, u.word o, z.word o] = chQuad o false (setOf P false vs) (f.toNat + 1) := by
  intro ep a N wf lp ix c e h ct cq k
  have i := run_inv o false hP r
  have E : ((bs.take n).drop (f.toNat * 2^P.lgE)).take (2^P.lgE) = ep := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by rw [Nat.succ_mul] at shut; omega)]
  exact rec_link (recordB_sound od nc (fun _ _ _ _ e => (hn.pk e).1) a (E ▸ N) (E ▸ wf) lp ix c e (E ▸ set_filed hP i v) (set_nodup i _) n1
    (Nat.lt_of_lt_of_le (set_lt o false hP i _) m) h ct cq k)
end LedgerRules.ChainCircuits.TxidNoteTree
#print axioms LedgerRules.ChainCircuits.TxidNoteTree.record_runB
