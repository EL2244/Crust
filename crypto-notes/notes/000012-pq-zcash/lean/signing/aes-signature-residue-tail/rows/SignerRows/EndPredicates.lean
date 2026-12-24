import SignerRows.RowFileText
import RecursiveGate.RegistryTestEnd
import RecursiveGate.PoolCheck
import LedgerRules.PinNumbers
/-! The predicate of the ends (rec_chainP, poolS) at the row text. -/
namespace VerifierRows
open CompiledCircuits CompiledCircuits.DerivationTables LedgerRules.ChainCircuits
/-- a seat that passes VerO under the text of set P with g seats: the g relaxed verifiers and the appendix hold in plain values on real calls, and the seat shows (key, message) -/
theorem verO_says {S : Shp} {P v y} (e : S.G = stm P realC) (h : VerO (S := S) v y) : ∃ r, @Says ⟨realC⟩ (@rows ⟨realC⟩ P v.1) r v.2.2 ∧ (r.drop (8 * v.2.1)).take 8 = (encW y.1).l ++ (encW y.2).l :=
  seat_says (e ▸ h)
theorem port8 (c : CompiledCircuits.Cfg) : c.G.port.length = 8 := by unfold Cfg.G; split_ifs <;> rfl
/-- the recursive design's signer is the case of one seat -/
theorem verO_hash {S : Shp} {c : CompiledCircuits.Cfg} {σ y} (e : S.G 1 = c.G) (h : VerO (S := S) (1, 0, σ) y) : c.Ver σ y := by
  have l := port8 c
  obtain ⟨_, u, z⟩ := Cfg.ver (c := c) (sg := [σ]) (y := y) (List.forall_mem_singleton.2 ⟨σ, .head _, e ▸ h.1, by have := h.2; simpa only [e, Stm.seat, Nat.mul_zero, List.drop_zero, List.take_of_length_le l.le] using this⟩)
  exact List.mem_singleton.1 u ▸ z
section
open CompiledCircuits.Cfg TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes LedgerRules.RecursiveRows
attribute [-instance] CompiledCircuits.DerivationTables.shpBuilt
variable {σ τ ρ : Type} {b : Ln3 σ τ ρ} {l : List (Ln3 σ τ ρ)} {g : TowerProofs.Rows.D → Option Crt} {sh : TowerProofs.Rows.D → Rgy} {ex : TowerProofs.Rows.D → Ex} {m : PS W4} {cap cbLn : ℕ} {L : Lim} {z : TowerProofs.Rows.D → Fs} {ct : TowerProofs.Rows.D → ℕ → LedgerRules.BackendDecider.CarryBlocks.Ct} {sv : TowerProofs.Rows.D → AdQ} {ad : TowerProofs.Rows.D → ℕ → RecursiveVerifier.NodeText.S → GenericNodeText.AdC}
/-- the statement of rec_chainP -/
def Chain {S : TowerProofs.Rows.D → Shp} (o : mixAll b l g sh ex m cap cbLn L S z ct sv ad = true) : Prop := type_of% (rec_chainP o)
theorem chain {S : TowerProofs.Rows.D → Shp} (o : mixAll b l g sh ex m cap cbLn L S z ct sv ad = true) : Chain o := rec_chainP o
variable (S : TowerProofs.Rows.D → Shp)
attribute [local irreducible] Chain mixAll stm rows Says VerO in
/-- P free: rec_chainP with the row text of set P for the chain id word net in every row, and what its predicate says -/
theorem rec_ls (P net) (o : mixAll b l g sh ex m cap cbLn L (fun p => sig P net (S p)) z ct sv ad = true) : Chain o ∧
    ∀ p v y, VerO (S := sig P net (S p)) v y → ∃ r, @Says ⟨realC⟩ (@rows ⟨realC⟩ (P (encW net).l) v.1) r v.2.2 ∧ (r.drop (8 * v.2.1)).take 8 = (encW y.1).l ++ (encW y.2).l := ⟨chain o, fun p _ _ => verO_says (S := sig P net (S p)) rfl⟩
/-- the end theorem for rows of the recursive design, with the fast set and the configuration's chain id -/
theorem rec_fast (o : mixAll b l g sh ex m cap cbLn L (fun p => sig fast b.2.1.c.chid (S p)) z ct sv ad = true) : type_of% (rec_ls S _ _ o) := rec_ls S _ _ o
attribute [local irreducible] Chain mixAll VerO Cfg.Ver Cfg.G in
/-- the recursive design's end: the hash signer of c, one seat a file -/
theorem rec_hash (c : CompiledCircuits.Cfg) (o : mixAll b l g sh ex m cap cbLn L (fun p => { S p with G := fun _ => c.G, g := fun _ => 1 }) z ct sv ad = true) : Chain o ∧
    ∀ p σ y, VerO (S := { S p with G := fun _ => c.G, g := fun _ => 1 }) (1, 0, σ) y → c.Ver σ y := ⟨chain o, fun p _ _ => verO_hash (S := { S p with G := fun _ => c.G, g := fun _ => 1 }) rfl⟩
attribute [local irreducible] stm rows Says VerO RecursiveGate.recAll in
/-- the same for poolS -/
theorem pool_fast (S : Shp) {c z key ct a sv} (t : RecursiveGate.recAll (S := sig fast c.chid S) c z ct a key = true) (o : svOk (S := sig fast c.chid S) c z sv = true) (n : c.ts = 1) {G} (k : Cfg.AllK c.chid G) (ks : Cfg.AllSK c.chid G) :
    (∀ v y, VerO (S := sig fast c.chid S) v y → ∃ r, @Says ⟨realC⟩ (@rows ⟨realC⟩ (fast (encW c.chid).l) v.1) r v.2.2 ∧ (r.drop (8 * v.2.1)).take 8 = (encW y.1).l ++ (encW y.2).l) ∧ type_of% (poolS (S := sig fast c.chid S) t o n k ks) :=
  ⟨fun _ _ => verO_says (S := sig fast c.chid S) rfl, poolS (S := sig fast c.chid S) t o n k ks⟩
end
#print axioms pool_fast
#print axioms rec_hash
#print axioms rec_fast
#print axioms verO_hash
#print axioms verO_says
end VerifierRows
