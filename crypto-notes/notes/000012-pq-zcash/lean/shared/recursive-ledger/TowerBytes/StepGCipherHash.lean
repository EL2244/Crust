import TowerBytes.EndTheorem
import TowerProofs.OnePointKey
/-! Step G with the cipher inside the hash: G(z) is a part of E_z(p), E uniform and open in both directions. Same bound. -/
open Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs
open Rows (In Out)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
theorem GSeal.up_log {β} (ω) (A : OP In Out β) : ∀ D e, e ∈ GSeal.ideal.log ω (GSeal.up A) D ↔ e ∈ D ∨ ∃ z ∈ (A.calls (GSeal.gv ω)).map (·.1), GSeal.ideal.ans ω z = e := by
  induction A with
  | ret => simp [GSeal.up, Ideal.log, OP.calls]
  | ask z k ih => intro D e; refine (ih _ _ e).trans ?_; simp only [Finset.mem_insert, OP.calls, List.map_cons, List.exists_mem_cons_iff, eq_comm (a := e)]; exact or_assoc.trans or_left_comm
/-- the cells of the keys l under some filling ω of G have P -/
def GSeal.At (P : Finset (In × GSeal.Cell) → Prop) (G : In → Out) (l : List In) : Prop := ∃ ω D, GSeal.gv ω = G ∧ (∀ e, e ∈ D ↔ ∃ z ∈ l, GSeal.ideal.ans ω z = e) ∧ P D
theorem GSeal.cipher {W R β : Type} [Fintype W] [Fintype R] (p : W) (φ : W ≃ Out × R) {P Q b} (b0 : 0 ≤ b) (h : ∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ P (GSeal.ideal.log ω A ∅)) ≤ b)
    (A : OP (In × (W ⊕ W)) W β) (a : ∀ E, (A.calls (cq E)).length ≤ Q) : PrU (fun E : In → Equiv.Perm W => ¬ GSeal.At P (fun z => (φ (E z p)).1) ((A.calls (cq E)).map (·.1.1))) ≤ b :=
  one_point p φ (Bad := fun G l => ¬ GSeal.At P G l) b0 (fun A a => (PrU_le GSeal.ideal GSeal.gv_unif _).trans ((Ideal.Pr_mono _ fun ω => mt fun d => ⟨ω, _, rfl, fun e => (GSeal.up_log ω A ∅ e).trans (or_iff_right (Finset.notMem_empty _)), d⟩).trans
    (h (GSeal.up A) fun ω => (GSeal.up_ok ω A).1 ▸ a _))) A a
theorem ByteImages.FTwoLanes.FinC {σ τ ρ W R β : Type} [Fintype W] [Fintype R] (p : W) (φ : W ≃ Out × R) {Q : ℕ} (A : OP (In × (W ⊕ W)) W β) (a : ∀ E, (A.calls (cq E)).length ≤ Q) :
    PrU (fun E : In → Equiv.Perm W => ¬ GSeal.At (ByteImages.FTwoLanes.DownAImage σ τ ρ) (fun z => (φ (E z p)).1) ((A.calls (cq E)).map (·.1.1))) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257 :=
  GSeal.cipher p φ (by positivity) (fun A a => (Ideal.Pr_mono _ fun _ => mt ByteImages.FTwoLanes.downAFam).trans (SliceQuantum.Fam.stepG _ A a)) A a
#print axioms ByteImages.FTwoLanes.FinC
end TowerProofs
