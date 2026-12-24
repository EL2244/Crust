import Acceptance.WalletRows.PaymentStatement
import Acceptance.AcceptanceProofs.JoinWords
/-! What the ledger's tree gives; ByteValidator.ledBack, wal_ok and wal_paid are proved from it. -/
namespace ByteValidator
variable (W : Wal) (c : Cfg)
structure Wal.Has (hm : Str) (x : Stmt) : Prop where
  rel : RelFull c hm x (W.po c hm) (W.wit c) (W.seat c) (W.more c)
  tie : Tie (fun _ => True) x (portsOf (W.po c hm)) ∧ W.po c hm < 2 ^ 14464 ∧ (x.p ≠ 1 → x.n10 = zero 32 ∧ x.n11 = zero 32)
def LedBack : Prop := ∀ c (nf : Nets Lib) (W : Wal) L hm g ms, W.Ok c nf L → (W.led c nf.net).Goes Sa (fun z h _ => W.Has c hm z.1 ∧ Shape c nf.k0 z.1 ∧
  ∃ ch : Chain, (ch.mints = [W.mint c] ∧ ch.forms = [W.form c]) ∧ ∀ k, h.Le k → Blocks c nf L ch z.1 z.2 k) (2 ^ 30) g ms 0
end ByteValidator
