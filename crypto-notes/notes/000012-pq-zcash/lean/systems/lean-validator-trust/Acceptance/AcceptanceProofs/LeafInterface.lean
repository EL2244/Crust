import Acceptance.AcceptanceProofs.LedgerTree
import Authority.ApprovalTables.Validator
/-! What the proof of Takes needs from the honest wallet proof. In Leaf.lean, item_goes proves ItemG and needs_of proves NeedsG bitOf. -/
namespace ByteValidator
def ItemG : Prop := ∀ {β : Type} (f : Str × Str × GS → β) c (fl : Files Lib) x bit po (z tn : Wd 32) L (q : Req 1) g ms,
  (fl.tb.ok ∧ fl.tb.nO ≤ 160 ∧ fl.tb.NPW = 113 ∧ fl.x.ap.test fl.x.ap.hm) → Needs fl x bit po z q.k → Shape c fl x → New Sq g → (q.ty = fl.aty ∧ q.m = x.m ∧ q.g = 0) →
  ((grpQ fl.tb x bit po).bind fun u => press fl.x.ap.dev 0 fl.x.ap.hm z tn (vk z) L q fun y => .done (f u, y)).Goes (·[0]! < 32) (fun r h _ => ∃ u o i e, r.1 = f u ∧
    let as := asOf (lk fl.x.ap.hm q.k (vk z)) x r.2; (u.1.length = 420 ∧ as.length = 180) ∧ octet h [x.fill u.1 as] 0 = some o ∧ fl.tb.coins 0 o.ans = some u.2.1 ∧
    mkItem c fl h 0 u.2.1 (x.fill u.1 as) = some i ∧ MadeBy fl i u.2.2 e ∧ r.2 = e.reply (apPlaces (i.ac.drop 1232))) (2 ^ 31) g ms (1 / 8)
def NeedsG (bitOf : Cfg → Files Lib → Wal → Stmt → ℕ → ℕ → ℕ → Bool) : Prop := ∀ c fl (W : Wal) x z, fl.tb.full fl.x.ap.hm → W.Has c fl.x.ap.hm x → Shape c fl x →
  W.Y = vk z → z.length = 32 → Needs fl x (bitOf c fl W x) (W.po c fl.x.ap.hm) z W.k
end ByteValidator
