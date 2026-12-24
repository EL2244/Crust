import SharedAccounts.ReadyRule
import SharedAccounts.HostsExample
/-! ready_show on an example chain: seed 12's host saw F, seed 11's device shows address 3. Deletion: two sittings under one name. -/
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
def Sc.x2 (s : Sc) : Card Nat := (s.iss 12).headD s.x
def Sc.rt2 (s : Sc) := AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P0.dH P0.dI ((leaves o P0 s.ch).take 2)
def Sc.ER (s : Sc) : List (Call Nat) := shwC FF 2 12 s.x2 s.vf s.mk0 s.e s.pt
def tbr : BT Nat := eval% ((scene 0 0).map fun s => BT.of kk (s.D ++ s.ER)).getD .nil
def Sc.rdy (s : Sc) : Bool := s.x2 ∈ s.iss 12 && sawF o P0 HS s.x2 s.vf s.mk0 s.e s.pt s.rt2
theorem sr_ok : (scene 0 0).any (fun s => s.pre2 && tbr.ok kk (s.D ++ s.ER) && (shwPlain o P0 2 11 s.x s.en 3 == some s.n.pk && Small s.x && ¬ TagForged o 2 s.iss 11 s.x) &&
    (s.rdy && s.x2.avk o 2 12 == s.x.avk o 2 11 && s.x2 != s.x) && s.Z.any fun z => z.b.leaves.contains (s.n.cm o)) = true := by decide +kernel
/-- both sittings are joined and pressed on one label and name; a member holds back the second F; seed 11's host shows that card; any payer pays -/
def twice : Option (Sc × Card Nat) := do
  let s ← scene 0 7
  let x ← (s.iss 11).find? (· != s.x); let c3 := [] :: s.ch.drop 2; let kF := pakV o (avkF o P0 2 s.w.t s.w.lv s.w.vf) s.w.vf
  let p0 ← plan [] hot (pay kk [] [((kF 0).pk o P0, 10), ((kF 1).pk o P0, 11), ((hot 1).pk o P0, 60), ((hot 2).pk o P0, 9)] (-100) 10 ((hot 0).pk o P0) 2)
  let pk ← shwPlain o P0 2 11 x (x.tag o 2 11) 3
  let p3 ← plan c3 hot (pay kk [(1, ← p0.dr.outs[2]?)] [(pk, 50)] 0 10 ((hot 0).pk o P0) 0)
  let r3 ← prv c3 hot p3 (Au.sign o 1 1)
  pure ({ s with ch := [r3.1] :: c3, X := s.X ++ r3.2, n := ← p3.dr.outs[0]? }, x)
/-- DELETION of 'same': Ready is truly said, label and lz are equal, avk is not; the payment is mined and no restore sweeps it. Index 2^20, a bad tag: refused. -/
theorem del_name : twice.any (fun y => y.1.pre2 && y.1.rdy && (y.2.label == y.1.x2.label && y.2.lz == y.1.x2.lz && y.2.avk o 2 11 != y.1.x2.avk o 2 12) &&
    y.1.Z.any (·.b.leaves.contains (y.1.n.cm o)) && y.1.sweep.isNone && (shwPlain o P0 2 11 y.2 (y.2.tag o 2 11) (2 ^ 20)).isNone && (shwPlain o P0 2 11 y.2 0 3).isNone) = true := by decide +kernel
/-- DELETION of Ready: F withheld, no host can say it, Show passes, paid, lost -/
theorem del_ready : (scene 223 223).any (fun s => s.valid && !s.rdy && shwPlain o P0 2 11 s.x s.en 3 == some s.n.pk && s.sweep.isNone) = true := by decide +kernel
attribute [local irreducible] mix Rdy
theorem inst_ready : ∃ s : Sc, (∃ z ∈ s.Z, s.n.cm o ∈ z.b.leaves) ∧ Rdy FF (s.D ++ s.ER) 3 2 xm KL s.Z s.iss (· ∈ s.bad) s.Lf 11 s.x s.n.pk 2 := by
  obtain ⟨s, e, h⟩ := (Option.any_eq_true _ _).mp sr_ok
  simp only [Sc.rdy, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, contains_iff_mem] at h
  obtain ⟨⟨⟨⟨p, nc⟩, ⟨sh, sm⟩, n0⟩, ⟨⟨mi, sw⟩, av⟩, _⟩, pd⟩ := h
  have bD : s.B ⊆ s.D ++ s.ER := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨_, b5⟩, _⟩, _⟩ := bD
  exact ⟨s, pd, ready_show (world p nc) sh ⟨fun _ a => b5 (.tail _ (mem_append_left _ (mem_append_left _ a))), sm⟩ n0 mi av sw fun _ a => mem_append_right _ a⟩
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.SetupScenes.inst_ready
#print axioms LedgerRules.Safe.SetupScenes.del_name
#print axioms LedgerRules.Safe.SetupScenes.del_ready
