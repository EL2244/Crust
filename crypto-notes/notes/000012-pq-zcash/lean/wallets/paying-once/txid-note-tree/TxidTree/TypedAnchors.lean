import TxidTree.ShadowLedger
import LedgerRules.SafeLink
/-! With typed paths and no sparse root, the base anchors and lifts serve as they are: they read block roots as opaque words. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TxidNoteTree List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D : List (Call W)}
theorem anc_T (c : Cx o P D) {bs : List (List (TxidNoteTree.Mem W))} {dB vs as t y ls} {v : VWit W U Bool} (A : Ancs o P Hs vs as) (rm : vs.length < 2 ^ P.dH) (aD : ancsC o P as ⊆ D)
    (rt : vs.map (·.root) = bs.map (blkR o P dB)) (b : BodyOk o P Hs as t y) (le : y.2.1 ≤ t) (u : unlift o P y.2.2 ls = some (ancOf (val o) P v.e v.rt v.hr v.sp))
    (c1 : liftC o ls ⊆ D) (m : ancC o v.e v.rt v.hr v.sp ∈ D) : ∃ n ≤ t, n ≤ vs.length ∧ P.x n = v.e.toNat ∧ v.rt = rtX o P false dB P.dH (bs.take n) ∧
      ∃ sn, Run o P Hs (vs.take n) sn ∧ v.hr = Hs.root o sn := by
  obtain ⟨an, e, q⟩ := b.known
  obtain ⟨n, ln, an', e', q'⟩ := unlift_sound c.ok c.nc A aD (c.nz ⟨_, m, ancOf_eq c.ok ..⟩) c1 e (q ▸ u)
  obtain ⟨e1, e2, e3, _⟩ := c.anc m (aD (mem_flatMap.2 ⟨an', mem_of_getElem? e', .head _⟩)) q'
  obtain ⟨o1, o2, ⟨sn, o3, o4⟩, _⟩ := A.opn n an' e'
  refine ⟨n, by omega, A.le e', ?_, ?_, sn, o3, e3.trans o4⟩
  · have := A.le e'; have : P.x n ≤ n - 1 - P.lag := Nat.div_le_self ..
    have : 2 ^ P.dH ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := c.ok.d; omega)
    rw [e1, o1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  · rw [e2, o2, map_take, rt, ← map_take]; rfl
end LedgerRules.Safe
#print axioms LedgerRules.Safe.anc_T
