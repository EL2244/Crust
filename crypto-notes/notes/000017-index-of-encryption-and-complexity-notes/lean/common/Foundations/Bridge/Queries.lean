import Foundations.Bridge.Oracle
import Foundations.Prob.Queries

/-! The queries made by an oracle circuit of `Notions`. -/

noncomputable section

namespace Pke

variable {ι κ Q R : Type} [Finite ι] [Finite κ] [Finite Q] [Finite R]

/-- Each gate's query is read from wires of the previous gates, and all gate values are determined by the
answers to these queries. -/
private theorem exists_queries {s : ℕ} (C : Notions.OracleCircuit ι Q R s) :
    ∃ q : ℕ → ((Q → F2) → R → F2) → (ι → F2) → Q → F2, (∀ j, OracleCirc (q j) s) ∧
      ∀ O O' x, (∀ j < s, O (q j O' x) = O' (q j O' x)) → C.gates O x = C.gates O' x := by
  induction C with
  | nil => exact ⟨fun _ _ _ => 0, fun _ => (IsProj.const 0).hasCirc.oracleCirc, fun _ _ _ _ => rfl⟩
  | gate C op a b ih =>
    obtain ⟨q, hq, determined⟩ := ih
    refine ⟨q, fun j => (hq j).mono (Nat.le_succ _), fun O O' x same => ?_⟩
    simp only [Notions.OracleCircuit.gates, determined O O' x fun j hj => same j (Nat.lt_succ_of_lt hj)]
  | @query s C w k ih =>
    obtain ⟨q, hq, determined⟩ := ih
    refine ⟨fun j => if j < s then q j else fun O x i => (w i).val x (C.gates O x), fun j => ?_,
      fun O O' x same => ?_⟩
    · dsimp only
      split
      · exact (hq j).mono s.le_succ
      · exact ((oracleCirc_gates C).share
          ((IsProj.pi fun i => isProj_wire (w i) IsProj.id.fst IsProj.id.snd).hasCirc (s := 0))).mono s.le_succ
    · have earlier := determined O O' x fun j hj => by simpa only [ite_eq_left hj] using same j (Nat.lt_succ_of_lt hj)
      have last := same s s.lt_succ_self
      simp only [ite_eq_right s.lt_irrefl] at last
      simp only [Notions.OracleCircuit.gates, earlier, last]

theorem queryCirc_of_hasOracleCircuit {A : ((Q → F2) → R → F2) → (ι → F2) → κ → F2} {S : ℕ}
    (h : Notions.HasOracleCircuit A S) : QueryCirc A S := by
  refine ⟨oracleCirc_of_hasOracleCircuit h, ?_⟩
  obtain ⟨s, hs, C, out, e⟩ := h
  obtain ⟨q, hq, determined⟩ := exists_queries C
  refine ⟨fun j => q j, fun j => (hq j).mono hs, fun O O' x same => funext fun k => ?_⟩
  rw [e, e, determined O O' x fun j hj => same ⟨j, hj.trans_le hs⟩]

end Pke
