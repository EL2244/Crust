import RecursiveGate.RegistryGate
import RecursiveGate.FreshCipherCalls
/-! FIRST under the gate's test. The key is the hash of the files with no region digest (okR), shapes have one lane (shB), V has no lane round. -/
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep
variable {g : Gt} (t : g.ok = true)
include t
theorem nk_le {i} (m : i ∈ g.R.ids) : g.R.nk i ≤ 120 := by
  have o : g.R.Ok := okR_ok (sp t).1; obtain ⟨s, n, rfl, -⟩ := row t m; obtain ⟨⟨-, p, -, -, -, q⟩, -⟩ := okB_id (okR_b (sp t).1) n
  exact Rg.nk_le (o.2.2 _ m).2.1 fun _ u => shB_nk q (p.symm.trans u)
/-- FIRST on any ordered log without a late digest -/
theorem first {n l v} (f : Fresh l) (x : g.R.Named (· ∈ l) n v) : g.R.Early l n v := Rg.first_end (okR_ok (sp t).1) (sp t).2.1.1 (sp t).2.1.2 (nk_le t x.mem) f x
/-- FIRST in STEP's world, in the time of the run -/
theorem first_run {α} (A : CipherLift.Adv α) {Q : ℕ} (a : ∀ ω, (A.calls (CipherLift.bun.ideal.ans ω)).length ≤ Q) : CipherLift.bun.ideal.PrC ∅ (fun ω => ∃ n v, g.R.Named (· ∈ CipherLift.seen A ω) n v ∧ ¬ g.R.Early (CipherLift.seen A ω) n v) ≤ BlakeCipher.ρ * (Q / 2 ^ 152 + 2053 / 2 ^ 256 * (Q ^ 2 / 2)) :=
  (Ideal.PrC_mono _ fun _ _ ⟨_, _, x, y⟩ f => y (first t f x)).trans (CipherLift.fresh_time A a)
#print axioms first
#print axioms first_run
end RecursiveGate.Gt
