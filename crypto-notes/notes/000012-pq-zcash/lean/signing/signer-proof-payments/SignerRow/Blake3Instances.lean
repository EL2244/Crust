import SignerRow.NativeVerifierProgram
import CellCircuit.RealBlake3World
import LedgerRules.JoinedDerivation
/-! INSTANCES on real BLAKE3: a row that Ver accepts is a record on the log of its own real calls. -/
namespace CompiledCircuits.BlakeRowVerifier
open TowerField Leaf TowerProofs.SqueezeOracle LedgerRules.ChainCircuits List
def fR (z : TowerProofs.SqueezeOracle.In) : TowerProofs.SqueezeOracle.Out := realC z.1 LF z.2.1 z.2.2.1 z.2.2.2
noncomputable def logR (l : List TowerProofs.SqueezeOracle.In) : Finset Ent := open Classical in (ents fR l).toFinset
theorem mem_logR {l e} : e ∈ logR l ↔ ∃ z ∈ l, (z, SQ.cell fR z) = e := by simp only [logR, mem_toFinset, ents, mem_map]
theorem logR_gr {l} : ∀ e ∈ logR l, SQ.cell fR e.1 = e.2 := fun _ m => by obtain ⟨_, -, rfl⟩ := mem_logR.1 m; rfl
instance {w} {r : RowChecker.Row} : Decidable (r.Holds w) := inferInstanceAs (Decidable (_ = _))
def ptsW (cap : ℕ) (w : ℕ → K) : List TowerProofs.SqueezeOracle.In := (range cap).map fun j => let z := RowChecker.blk w j; (z 166, d4 z 176, d4 z 168, d4 z 172)
theorem gate_hy {cap w l} (s : ptsW cap w ⊆ l) : ∀ j < cap, Gate RealLg (RowChecker.blk w j) → Gate (Hy (logR l)) (RowChecker.blk w j) := fun j n g o => (g o).imp fun _ => .imp_left fun e => by
  unfold Hy; split
  · next x => rw [x.1] at e; exact ⟨_, mem_logR.2 ⟨_, s (mem_map_of_mem (mem_range.2 n)), rfl⟩, Prod.ext e.1.symm e.2.symm⟩
  · exact Prod.ext e.1.symm e.2.symm
variable {c : Par} {net chw m φ G j F D}
theorem inst_ver {l u b} (o : c.ok = true) (g : j < G ∧ φ j = (F, F.1)) (h : ver fR (c.at F) l u b = true) : ∃ y, RecU c net chw m φ G (logR (verC fR (c.at F) l u b)) D l u y := ver_ok o g h fun z n => mem_logR.2 ⟨z, n, rfl⟩
#print axioms inst_ver
end CompiledCircuits.BlakeRowVerifier
