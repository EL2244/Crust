import Validator.ValidatorProofs.LedgerAccepts
import Validator.ValidatorParts.Setup
/-! The clear side: unspent coins, all mints, less all that left the pool, are covered by the subsidy. -/
namespace ByteValidator.ExecLedger
theorem split_sum (d n : ℕ) : ∀ l : List Mint, ((l.filter (·.t + d < n)).map (·.v)).sum + ((l.filter (n ≤ ·.t + d)).map (·.v)).sum = (l.map (·.v)).sum
  | [] => rfl
  | m :: l => by
    have := split_sum d n l
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
end ByteValidator.ExecLedger
namespace ByteValidator
/-- The money part of Always (proved as ByteValidator.money). -/
def Money : Prop := ∀ c net g bs s ks, c.Sane → c.b0.t0 = 0 → capsOk c → ledgerV c net g bs = some (s, ks) → ∀ ch ∈ parse c bs,
  ∃ u ∈ ch.purse, let y := fun h => ∑ t ∈ Finset.range h, (c.br t).sub
  let p := ch.pool c + (((ch.mints.filter (ch.len ≤ ·.t + c.delay)).map (·.v)).sum : ℕ); bs.foldlM (announce c) 0 ≠ none ∧
  (0 ≤ p ∧ u + p ≤ (min c.cap (c.flow * bs.length) : ℕ)) ∧ u + p ≤ (y ch.len : ℕ) ∧ y (max ch.len (min c.stop (2 ^ 32))) ≤ c.cap
end ByteValidator
