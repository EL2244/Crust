import SharedAccounts.NameWord
import SharedAccounts.GateScene
import SharedAccounts.ReadyExample
/-! ready_word on an example chain: seeds 11 and 12 join under the name 70 on the word held; 12's host saw F; 11's device shows. -/
namespace LedgerRules.Safe.GateInstances
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo LedgerRules.Safe.SetupScenes List
set_option maxRecDepth 100000
def cardOf {E : Firm Nat} : Rep E → Option (Card Nat × Nat) | .card x => some x | _ => none
theorem cardOf_eq {E : Firm Nat} {y : Option (Rep E)} {x} (h : y.bind cardOf = some x) : y = some (.card x) := by
  obtain ⟨r, rfl, e⟩ := Option.bind_eq_some_iff.1 h; cases r <;> cases e; rfl
def jw (s : Sc) (J : Jn Nat) (d : Nat) := wordRelease o (E0 d) 2 (fun _ => s.x.avk o 2 11) d (aJ s d) 1 (.join (Jd J d) tx0)
def tbw : BT Nat := eval% (s3.map fun s => BT.of kk (s.1.D ++ s.1.ER)).getD .nil
theorem sw_ok : s3.any (fun y => let s := y.1; s.pre2 && tbw.ok kk (s.D ++ s.ER) && ((jw s y.2.1 11).bind cardOf == some (s.x, s.en) && (jw s y.2.1 12).bind cardOf == some (s.x2, s.x2.tag o 2 12)) &&
    (shwPlain o P0 2 11 s.x s.en (adr 1 2 15) == some s.n.pk && Small s.x && ¬ TagForged o 2 s.iss 11 s.x) && s.rdy) = true := by decide +kernel
attribute [local irreducible] mix Rdy wordRelease
theorem inst_word : ∃ s : Sc, Rdy FF (s.D ++ s.ER) 3 2 xm KL s.Z s.iss (· ∈ s.bad) s.Lf 11 s.x s.n.pk 2 := by
  obtain ⟨⟨s, J, f⟩, -, h⟩ := (Option.any_eq_true _ _).mp sw_ok
  simp only [Sc.rdy, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨p, nc⟩, j1, j2⟩, ⟨sh, sm⟩, n0⟩, mi, sw⟩ := h
  have bD : s.B ⊆ s.D ++ s.ER := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨_, b5⟩, _⟩, _⟩ := bD
  exact ⟨s, ready_word (world p nc) ⟨rfl, rfl⟩ ⟨rows 11, rows 12⟩ (cardOf_eq j1) rfl (cardOf_eq j2) rfl sh ⟨fun _ a => b5 (.tail _ (mem_append_left _ (mem_append_left _ a))), sm⟩ n0 mi sw fun _ a => mem_append_right _ a⟩
end LedgerRules.Safe.GateInstances
#print axioms LedgerRules.Safe.GateInstances.inst_word
