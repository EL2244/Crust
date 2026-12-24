import FeeChannel.PayerSide
/-! The last sentence of Theorem 2. -/
namespace LedgerRules.ChainCircuits.FeePay
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {X : FeePay W} {k : Nat} {au vr : W} {bs : List (Rwf W)} {ms : Ms W} {Lg : List (SReq W)}
/-- If every request of the log that is mined up to b has id != 0 or an input that the record holds, then the record holds the change, the fee note and the short payment of b.
    bytes_heads gives MineH for the log of the account's own requests (logAt). -/
theorem MineH.honest {b q dp ls} (h : MineH o P Hs X k au vr bs ms Lg b dp ls) (mb : b ∈ bs) (mq : q ∈ Lg) (hd : q.hd = b.2.toHd) (ei : dp.ins = q.acts true)
    (all : ∀ y ∈ bs, y.1 ≤ b.1 → ∀ q ∈ Lg, q.hd = y.2.toHd → y.2.coin ≠ 0 ∨ ∃ t n, RcH o P Hs X au vr k bs ms (.hld t n) ∧ n.2 ∈ q.acts true) : let R := RcH o P Hs X au vr k bs ms
    (∀ n, dp.chg = some n → ∃ y, R (.hld b.1 (y, atFee n b.2.fee.toNat))) ∧
    ∀ x ∈ dp.outs.zip ls, x.2.fp = zero o ∧ (∃ y, R (.hld b.1 (y, x.1))) ∨ ∃ g, x.2 = X.face o (some g) ∧ x.1 = X.note o g ∧
      ((g.fat = true → (X.ents o b.2.toHd).length ≤ k) → R (.snt b.1 (b.2.A o) { g with j := 0 })) := by
  have no {l} : ¬ Gift o P Hs X k au vr bs ms Lg l b.1 := fun ⟨y, my, lo, q, mq, hd, z, n, _⟩ => (all y my (Nat.le_of_lt lo) q mq hd).elim (· z) fun ⟨t, u, r, i⟩ => n t u r i
  obtain ⟨_, a, c⟩ := h (ei ▸ all b mb (Nat.le_refl _) q mq hd)
  exact ⟨fun n e => (a n e).resolve_right fun ⟨_, _, _, _, _, g⟩ => no g,
    fun x m => (c x m).imp_right fun ⟨g, u, v, w⟩ => ⟨g, u, v, fun z => (w z).resolve_right fun t => no t.2⟩⟩
end LedgerRules.ChainCircuits.FeePay
#print axioms LedgerRules.ChainCircuits.FeePay.MineH.honest
