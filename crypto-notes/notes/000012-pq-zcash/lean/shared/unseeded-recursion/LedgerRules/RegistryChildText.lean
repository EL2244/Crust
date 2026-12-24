import LedgerRules.RegistryTests
/-! The registry: rows give the text of child verifiers and fold, on the frame's header words. -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open LedgerRules.BackendDecider List
variable {b : ℕ → ByteArray} {d : AdP} {i : ℕ} {w : CompiledCircuits.Cfg.Asg}
attribute [local irreducible] WideChildrenModel.check WideChildrenModel.checkW WideChildrenModel.stm WideChildrenModel.stmW WideChildrenModel.Met tableC glueC in
theorem txt_rows (t : txOk b d i = true) (n : kids i ≠ [] ∧ pinned = true) (r : Rows b d.xb i w) : WideChildrenModel.Met (txt i) w fun j => CompiledCircuits.ev w ((lay d i).var j) := by
  obtain ⟨o, k, r⟩ := r; replace t := (Bool.or_eq_true_iff.1 t).resolve_left (by simpa using n); unfold txt
  by_cases u : wide i = true ∨ i = 19
  · rw [if_pos u] at t ⊢; split at t
    · next e => exact WideChildrenModel.wide_rows o k t ((if_pos e).mp r)
    · next e => exact WideChildrenModel.imp_rows o k t ((if_neg e).mp r)
  · rw [if_neg u] at t ⊢; rw [lay, if_neg u]; exact WideChildrenModel.narrow_rows o k t ((if_neg fun e => u (.inl e)).mp r)
/-- own header below 1000, child n from 1000 (n + 1) on -/
theorem lay_head (m : i ∈ ids) {j} (l : j < 1000 * ((kids i).length + 1)) : (lay d i).var j = (d.f i).2.var j := by
  have : ∀ i ∈ ids, (kids i).length ≤ if wide i = true ∨ i = 19 then 98 else 2 := by simp [ids, kids, wide, S.ok.2.2.2.1]
  have := this i m; unfold lay; split <;> simp only [*, ite_true, ite_false] at this <;> exact if_pos (by omega)
#print axioms txt_rows
#print axioms lay_head
end CompiledCircuits.DerivationTables
