import GenericNodeText.NodeEnd
import RecursiveGate.ChildVerifier
import RecursiveGate.RegistryJoin
import RecursiveVerifier.CompressLevelOk
/-! NODE: the test of a node's rows with its hash calls and all verifiers, for any registry, and its form for a fixed registry. -/
namespace RecursiveGate
open TowerField RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren GenericNodeText CompiledCircuits.DerivationTables
open CompiledCircuits (realC real_graph)
/-- stock keyed BLAKE3 on blocks; the verifier of each kind of shape -/
def tv : Tv := ⟨hpC, fun s d o rk => verX s d fun _ => hpC o (twP (NodeText.sp (Sx.s s) d) rk), fun s => decide (Sz s)⟩
theorem tv_ok {R : Rg} (o : R.Ok) : tv.Ok R := fun _ _ => ⟨fun _ t => ⟨hpOk (fun _ h => ⟨rfl, h⟩) t⟩, fun j m f _ _ _ => ver_x R (fun _ => hpOk (fun _ h => ⟨rfl, h⟩) _) (o.2.2 j m).2.1 (of_decide_eq_true f)⟩
variable (R : Rg) (X : Fx) (z : Fs) (a : ℕ → S → GenericNodeText.AdC)
def oneN (i : ℕ) : Bool := nodeOk tv R X i (LedgerRules.BackendDecider.WideChildrenModel.ren (if wide i then z.d.xb i else fun _ => false)) (cap i) (pc (z.d.f i)) (a i)
/-- THE TEST of all node texts; ports are those of the node's frames -/
def nodesOk : Bool := R.ids.all (oneN R X z a)
def hdH (i : ℕ) (w : Asg) : List K := hd tv R X i (a i) realC w
noncomputable def kdH (i : ℕ) (w : Asg) : List Nm := kd tv R X i (a i) realC w (On (Blk (cap i) w))
variable {R X z a} (t : nodesOk R X z a = true) (o : R.Ok) (f : RecursiveGate.Fit R z) {i : ℕ} (m : i ∈ R.ids) {w : Asg} (r : Rows z.b z.d.xb i w)
include f m r in
theorem rows_ren : ∀ q ∈ CompiledCircuits.tableC (R.C i), (LedgerRules.BackendDecider.WideChildrenModel.ren (if wide i then z.d.xb i else fun _ => false) q).Holds w := by
  have := r.2.2; rw [(f.2 i m).2.1]; split_ifs at this ⊢; exacts [this, ren_no this]
include t o f
/-- the node property, as the join takes it -/
theorem nodes : ∀ i ∈ R.ids, ∀ w, Rows z.b z.d.xb i w → R.Node (WB realC (On (Blk (cap i) w))) i (kdH R X a i w) (pc (z.d.f i)) w (hdH R X a i w) := fun i m _ r =>
  node_end (tv_ok o) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) (List.all_eq_true.1 t i m) r.1 (blk_bk r.2.1) (rows_ren f m r)
include m r
/-- the frame besides: id, band, header keys, ranks and ids of the children, root or trapdoor call, public words -/
theorem frames : let ρ := env tv R X i (a i) realC w; let y := (txt tv R X i).1
    GenericNodeText.NodeOk ρ (On (Blk (cap i) w)) R i (GenericNodeText.nd tv R X i) y.1 y.2 ∧ (Leaf.d4 w 169 = V4 ρ y.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ vk ρ (GenericNodeText.ports y.2) = (pc (z.d.f i)).map w :=
  node_ok (tv_ok o) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) (List.all_eq_true.1 t i m) r.1 (blk_bk r.2.1) (rows_ren f m r)
/-- the frame data of the hash-signer registry; dom = domain numbers of the shapes -/
def fxH (c : CompiledCircuits.Cfg) : Fx := let q := fun s => LedgerRules.ChainCircuits.encW (LedgerRules.BackendDecider.of4 (LedgerRules.BackendDecider.dk ("pq shielded test" ++ s) #[]))
  ⟨rk, rk, fun i => (shape i)[6]! / 2 ^ 32, fun i => (fr c i).tp, CompiledCircuits.FrameRows.kA, q "fp", q "fc", CompiledCircuits.FrameRows.kT, CompiledCircuits.FrameRows.trap c.nt c.chid 0, CompiledCircuits.FrameRows.trap c.nt c.chid 4⟩
#print axioms nodes
#print axioms frames
end RecursiveGate
