import RecursiveGate.RegistryGate
import CommitFirst.RecordCompletenessFromRelation
import CommitFirst.CarryHalfClosure
/-! Completeness from the table: Gt.Rows to an accepted record. -/
set_option autoImplicit false
namespace CommitFirst
open TowerField CompiledCircuits LayoutChecks ByteVerifier UniformProbability
/-- **a table with Gt.Rows i, its id and rank, has a prover**; gateF, carOk, cgOk, backOk are tests of the dump and the file -/
theorem rows_honest {g : RecursiveGate.Gt} {i rk k : ℕ} {m : Img} {h : Back.Ad} {own P pa w} (ok : m.Ok) (H : m.s.hon k) (t1 : gateF m.b (parseF m.b).d = true)
    (t2 : carOk m.b (parseF m.b).d = true) (t3 : cgOk m.b h.car own (parseF m.b) (cnOf m.l) P pa = true) (t4 : Back.backOk h i rk m.b (parseF m.b) (cnOf m.l) (g.R.C i) = true)
    (u : g.wd i = false) (c : CompiledCircuits.wd (g.R.C i) 2 ≤ g.cap i) (R : g.Rows i w) (pb : w 173 = .ofNat 64 i ∧ w 174 = .ofNat 64 rk ∧ w 175 = 0#64) (cid) :
    ∃ p : OP (Option Rec), (p.bind (chkR m.s cid m.b)).Dep (m.s.callsP k) ∧ Pr (fun G => p.run G = none) ≤ m.s.del k ∧
    ∀ G R, p.run G = some R → (chkR m.s cid m.b (some R)).run G = 0 ∧ ByteVerifier.d4 R.M[0]! 0 = ⟨⟨w 169⟩, ⟨w 170⟩, ⟨w 171⟩, ⟨w 172⟩⟩ :=
  (Back.back_ok t4 t1 (car_ok t1 t2 t3) R.1 (fun j l => R.2.1 j (l.trans_le c)) ((if_neg (by simp [u])).mp R.2.2) pb).elim fun _ r => honest_rel ok H r cid
end CommitFirst
#print axioms CommitFirst.rows_honest
