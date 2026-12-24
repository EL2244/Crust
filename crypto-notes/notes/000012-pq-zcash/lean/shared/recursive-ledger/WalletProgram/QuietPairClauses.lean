import WalletGames.Game
/-! QUIET's pair clauses, read on the world at the end. -/
namespace LedgerRules.HushGames
variable {N : Net} {P : Prog N} (w : World P)
def Shape : Prop := ∀ a ∈ w.forms, ∀ b ∈ w.forms, a.1 ≠ none → a.1 = b.1 → N.shape a.2 = N.shape b.2
def Coins : Prop := ∀ a ∈ w.forms, ∀ b ∈ w.forms, (N.txid (N.tx a.2) ≠ N.txid (N.tx b.2) → ∀ x ∈ N.coins a.2, x ∉ N.coins b.2) ∧ ∀ x ∈ N.salt a.2, ∀ y ∈ N.salt b.2, x.1 = y.1 → x.2 = y.2
/-- s: a request for a payment; r: any record -/
def Picks : Prop := ∀ s ∈ w.recs, ∀ r ∈ w.recs, s.use = true → s.key ≠ none → r.key = s.key → r.id = s.id → r.know = s.know → (P.ins r.q).Perm (P.ins s.q)
def Twins : Prop := ∀ a ∈ w.snaps, ∀ b ∈ w.snaps, (a.ln.mix || a.ln.edit) = false → (b.ln.mix || b.ln.edit) = false → a.ln.pub = b.ln.pub → a.ln.said = b.ln.said
end LedgerRules.HushGames
