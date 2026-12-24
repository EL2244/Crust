import Acceptance.AcceptanceProofs.PaymentTaken
import Acceptance.AcceptanceProofs.WalletWitness
/-! Two lemmas. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator.LedgerBytes
open ExecLedger CallFormat
attribute [local irreducible] H hc block name fmd ByteValidator.dig zidQ digQ LS.step more
theorem tn_one {lf : ℕ → Str} {p y} (h : ∀ q, lf q = if q = p then y else zero 64) : ∀ d q,
    tn 23 lf d q = if q = p / 2 ^ d then climb 23 (fun h => (p.testBit h, emp h)) y d else emp d
  | 0, q => by simpa [tn, climb, emp] using h q
  | d + 1, q => by
    rw [tn, tn_one h d, tn_one h d, climb, pairOf, Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul, emp]
    generalize p / 2 ^ d = r
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
variable {c : Cfg}
theorem parse_snoc {bs b ch ch'} (h : parse c bs = some ch) (a : ch.add c b = some ch') : parse c (bs ++ [b]) = some ch' := by
  rw [parse] at h ⊢; rw [List.foldlM_append, h]; simpa using a
end LedgerBytes
end ByteValidator
