import Ledger.ProveEvidence
import PrunedLedger.HidingMoves
/-! model_wallet for the model wallets: no witness of the chain is used. -/
namespace WalkPrivacy.WalkResults
open PrunedLedger
variable {U : ℕ} {P : Params} {S : Scheme ℕ}
/-- On any chain that meets the public rules, if the host's tests on values pass (leaf found, nullifiers absent and not 0,
epoch, fee, number of reads), the device accepts and the form has witnesses of every condition it must meet. -/
theorem model_wallet (hP : P.Ok) (hS : S.Correct) (H : Hash ℕ) (sk : ℕ) {q : Req ℕ} (z memo) (ok : q.Ok P H (keys H S sk))
    {c : Chain} (hc : RulesM P c) {fee} : let p := plan P H (keys H S sk) q z id memo
    let Y := build P H p (S.sign (sigKey H sk) (p.run.msg H)) c fee
    ep P c.length ≤ q.eb → fee ≤ q.cap → (∀ x ∈ p.cells, (∀ N ∈ x.ins, Found P H c N) ∧
      (x.ins.map fun N => ep P c.length - born c (N.cm H) / P.E).sum ≤ P.K) →
    p.run.Ok P H ∧ Y.WitV P H (anchor P H c) ∧ Y.WitS P H S :=
  fun a b d => ⟨plan_device hP ok, (build_iff hP hc ok).2 ⟨a, b, d⟩, build_S hS rfl rfl⟩
end WalkPrivacy.WalkResults
