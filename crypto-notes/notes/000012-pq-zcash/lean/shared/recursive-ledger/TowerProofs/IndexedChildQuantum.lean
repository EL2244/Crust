import TowerProofs.IndexedChildLayout
import TowerProofs.QuantumDecodeSteps
import TowerProofs.SearchMassBound
/-! The child's step against quantum callers of a random function on its cells (a step and its squeezes are one cell); the error of a round is a parameter. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.ChildLayoutSteps
open TowerField Rows HashProofs.CompressedOracleModel
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
theorem knowHB {N : HF} {α} {p : IOP (List K) Cell (List K) α} {Φ} {ε : ℝ} (s : p.Safe ε Φ []) (e0 : 0 ≤ ε) (T : ℕ) : QB T (fun D => ¬ N.Know p Φ (db ∅ D)) ε (T / 2 ^ 256) :=
  QB.imp (by simpa [div_eq_mul_inv] using rb_qb (T := T) N.wt e0 fun B x => N.fmt.bad_density (fun _ => norm p default) (fun _ => Φ) e0 B x)
    fun D c => by_contra fun n => c fun a t => (t.acc (fun _ _ _ => db_fun) [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (norm_safe _ s) k⟩
theorem knowHQ {N : HF} {α} {p : IOP (List K) Cell (List K) α} {Φ} {ε : ℝ} (s : p.Safe ε Φ []) (e0 : 0 ≤ ε) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs] {q u T : ℕ} {Ψ : HashProofs.CompressedOracleModel.St In Cell Hs}
    (r : HashProofs.CompressedOracleModel.Reach q u Ψ) (hT : q + u ≤ T) : mass (fun D => ¬ N.Know p Φ (db ∅ D)) Ψ ≤ 8 * T ^ 2 * (ε + T / 2 ^ 256) := (knowHB s e0 T).1 Hs _ _ Ψ r hT
#print axioms knowHB
end TowerProofs.ChildLayoutSteps
