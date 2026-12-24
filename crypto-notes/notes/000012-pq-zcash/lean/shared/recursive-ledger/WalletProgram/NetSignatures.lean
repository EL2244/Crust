import LedgerRules.BuiltLaneNode
import LedgerRules.SpreadNodePlans
import LedgerRules.LaneNetworkRun
/-! Signatures by the block that holds the txid (AtTx, SgT), the calls of spread rows (spU), and runs of the net's lane (net_run). -/
namespace LedgerRules.Safe.StandaloneCircuits
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.Safe.Fam List
variable {o : LedgerRules.Ops W4} {P : Par} {Hs : Hist} {F : Fam o P Hs} {ch : List (Blk W4 × List (Mt W4))} {D D2 : List (Call W4)} {S : Nat → W4 × W4 → Prop}
variable (o P ch) in
/-- a block holds a body with txid m, and Q holds of the length of the chain below it -/
def AtTx (m : W4) (Q : Nat → Prop) : Prop := ∃ l r, l :: r <:+ ch ∧ (∃ y ∈ l.1.flatten, y.1.m o P = m) ∧ Q r.length
variable (o P ch D S) in
def SgT (x : W4 × W4) : Prop := ∃ m lo hi, (DomainTagNumber.msg, [m, (val o).n2 lo hi]) ∈ D ∧ x.2 = msgOf (val o) P m lo hi ∧ AtTx o P ch m (S · x)
theorem wit_imp {A B} (i : ∀ x, A x → B x) (w : WitClean F A ch D D2) : WitClean F B ch D D2 := w.imp fun _ ⟨c, Z, e, H, L⟩ =>
  ⟨c, Z, e, { H with body := fun z m => ⟨{ (H.body z m).1 with s := fun k l => ((H.body z m).1.s k l).imp_right (.imp_right (i _)) }, (H.body z m).2⟩ }, L⟩
theorem bc (l : Blk W4 × List (Mt W4)) (r) : bodies ((l :: r).map (·.1)) = bodies (r.map (·.1)) ++ l.1.flatten.map (·.1) := by simp [bodies]
theorem inb {l r y} (s : l :: r <:+ ch) (m : y ∈ l.1.flatten) : y.1 ∈ bodies (ch.map (·.1)) := by
  have : l ∈ ch := s.subset (.head _)
  simp only [bodies, mem_flatMap, mem_reverse, mem_map]; exact ⟨l.1, ⟨l, this, rfl⟩, y, m, rfl⟩
theorem pin {Q} (nd : ((bodies (ch.map (·.1))).map (·.m o P)).Nodup) {l r y} (s : l :: r <:+ ch) (m : y ∈ l.1.flatten) (a : AtTx o P ch (y.1.m o P) Q) : Q r.length := by
  obtain ⟨l', r', s', ⟨y', m', e⟩, q⟩ := a
  induction ch with
  | nil => exact nomatch eq_nil_of_suffix_nil s
  | cons c t ih =>
    rw [bc, map_append, nodup_append] at nd
    obtain u | u := suffix_cons_iff.1 s <;> obtain v | v := suffix_cons_iff.1 s'
    · cases u; cases v; exact q
    · cases u; exact absurd e (nd.2.2 _ (mem_map_of_mem (inb v m')) _ (mem_map_of_mem (mem_map_of_mem m)))
    · cases v; exact absurd e.symm (nd.2.2 _ (mem_map_of_mem (inb u m)) _ (mem_map_of_mem (mem_map_of_mem m')))
    · exact ih nd.1 u v
def spU (o : LedgerRules.Ops W4) (P : Par) (r d : Nat) : Fact W4 × Wit W4 → List (Call W4) | (.s x, .s w) => spC o P r d 1 x w | _ => []
theorem net_run {o P net} {q : TransparentLane.Cf W4 LedgerRules.Bytes} (l h z) (a : LaneRun o P (laneNet net o q) l h z) : LaneRun o P (laneBuilt o q) (l.map fun b => (cutG b).1) h z.1 := by
  induction a with
  | nil => exact .nil
  | cons _ a ih =>
    simp only [laneNet, laneG, Except.bind] at a
    split at a; · cases a
    split at a <;> cases a
    exact .cons ih ‹block o q _ _ _ _ _ = _›
end LedgerRules.Safe.StandaloneCircuits
