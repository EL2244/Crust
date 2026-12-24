import FeeChannel.ListWitness
import FeeChannel.ViewerBytes
/-! Non-vacuity of exactV, kernel-checked, on the trace with fake blocks: a copy of a true row in a FAKE block (a double spend), a hidden print, the true list, the fork. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.FeePay List
set_option maxRecDepth 100000
def ikB := fb.ik kF.o (vr 2)
def pkB (j : Nat) := (fb.pub kF.o (au 2) (vr 2) j).pk kF.o kF.P
def fakeRows := (rows taleF.ch).take 3 ++ (((rows taleF.ch).drop 2).take 1).map fun b => (3, b.2)
def vK := fb.indexL kF.o kF.P 1 dgX 4 fakeRows []
def gv := fb.syncV kF.o kF.P (HS kF) ikB pkB dgX
def u1 := gv { vK with pl := fun w => if w = 2 then some [] else vK.pl w } ([fb.lists kF.o kF.P 1 fakeRows 0].map ({ lst := · }))
def u2 := gv vK u1
def seenV (a : List (Bv Nat)) := (a.flatMap (·.got)).map fun y => (y.1.1, y.2.v.toNat)
theorem viewX : (seenV u1, seenV u2, seenV (backV 3 u2)) = ([(3, 20), (1, 30)], [(2, 20), (1, 30)], [(2, 20), (1, 30)]) ∧
    (∀ y, y ∈ (gv (tru taleF) (backV 3 u2)).flatMap (·.got) ↔ y ∈ fb.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows taleF.ch)) ∧
    (fb.got kF.o kF.P (HS kF) (au 2) (vr 2) (rows taleF.ch)).map (·.2.v) = [30, 20, 10] := by
  obtain ⟨Z, c, H, er, sb, _⟩ := wit_of (s := taleF) (B := moreF) (t := tF) taleF_bare tF_ok
  have T := tdV (ik := ikB) (pkOf := pkB) (X := fb) c H er fun _ u => (append_subset.1 (append_subset.1 sb).2).2
    (mem_append_left _ (let ⟨x, a, b⟩ := mem_flatMap.1 u; mem_flatMap.2 ⟨x, mem_append_left _ a, b⟩))
  have st : StoredV kF.o kF.P (HS kF) fb ikB pkB dgX (rows taleF.ch) (backV 3 u2) :=
    .fork (vs := fakeRows) (.sess (.sess (.born _ (by tale_decide [fakeRows])) (fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1) fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1)
      (fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1) fun _ _ _ e => (mem_filter.1 (mem_of_getElem? e)).1) (by tale_decide [fakeRows])
  refine ⟨by tale_decide [u2, u1, vK, fakeRows], (exactV c.ok.on st T).resolve_right fun ⟨e, r, u, n, _⟩ => n ?_, by rw [taleF_eq]; decide +kernel⟩
  have k : (backV 3 u2).reverse.zipIdx.all (fun y => y.1.lst == fb.lists kF.o kF.P 1 (rows taleF.ch) y.2) = true := by tale_decide [u2, u1, vK, fakeRows]
  obtain ⟨p, q⟩ := u
  exact beq_iff_eq.1 (all_eq_true.1 k (e, r.length) (mem_zipIdx_iff_getElem?.2 (by rw [← q]; simp)))
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.viewX
