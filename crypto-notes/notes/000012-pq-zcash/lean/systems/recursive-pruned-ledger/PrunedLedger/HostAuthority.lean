import PrunedLedger.SafeAccountRuns
import PrunedLedger.ChainSupply
/-! Authority claims with runs under a host's key. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (Q : Kem)
include hT
theorem owners_theft_bound_host (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (ch ev runs) (seen : List Press) (lost os) :
    UpTo H (LinkedOwners.honCalls T H ch ev runs os [] ++ seen.flatMap (·.calls T H)) (ForeignSpendSeen T H S G ch ev runs seen lost os) :=
  upTo_iff.2 (foreign_spend_seen hT hl)
theorem owners_seen_tx_host (ch) (R : Press) : UpTo H (M.calls T H ch ++ R.calls T H) (TxMatchSeen T H ch R) :=
  upTo_iff.2 (tx_match_seen hT)
theorem owners_one_name_host (ch) (R R' : Press) : UpTo H (M.calls T H ch ++ R.calls T H ++ R'.calls T H ++ R.nameCalls H ++
    R'.nameCalls H) (OwnersNoDoubleSeen T H ch R R') := upTo_iff.2 (owners_no_double_seen hT)
/-- one-time keys: nothing is spent, and the id stands in for a last case -/
theorem authority_one_time_keys (r') (X Y : WForm) (R : Press) :
    UpTo H (Y.callsV (T.parOf Y.eff) H ++ R.calls T H ++ X.callsV (T.par r') H) (RingB T H Y → R.Seen T H →
      R.eff.tx H = Y.eff.tx H → (Truth H R.toRun Y ∧ Obeys (T.parOf Y.eff) H R.toRun Y ∧ R.lo = 0 ∧ R.hi = Y.eff.c) ∧
      (R.avk ≠ (R.pol H).avk H → Y.ins = [] ∧ (M.Ring T H (T.rowOf Y.eff) Y → r' ∈ T.rows → M.Ring T H r' X →
        (∃ a ∈ Y.eff.A, a ∈ X.eff.A) → Y.eff.id ≠ 0 ∧ Y.eff.id = X.eff.id))) := upTo_iff.2 fun C r o e => by
  have ef := eff_eq (P := T.parOf R.eff) (P' := T.parOf Y.eff) C (by intro; simp [Press.calls]; tauto) (by intro; simp; tauto) e
  obtain ⟨t, b⟩ := upTo_iff.1 (approval_run_weak (hT.parOf r.1) H 0 Y R.toRun)
    (C.mono (by intro; simp [Press.calls, ef]; tauto)) r.2 ⟨ef ▸ o.run, e⟩
  have hi : R.hi = Y.eff.c := ef ▸ o.2.2.2.1.2.1
  refine ⟨⟨t, b, o.2.2.2.1.1, hi⟩, fun n => ?_⟩
  have i := (b.2 o.2.2.2.1.1 hi).2.1
  rw [List.filter_eq_nil_iff.2 fun a m => by simp [o.2.1.resolve_left n a m], List.map_nil, List.map_eq_nil_iff] at i
  exact ⟨i, fun y m x a => (upTo_iff.1 (supply_ring_overlap hT H _ r' Y X) (C.mono (by intro; simp [Table.parOf]; tauto))
    r.1.mem.1 m y x (.inr (.inl a))).2.resolve_left (by simp [i])⟩
/-- delivery_accept_scan for mints; and a mint to the hashed index and rcm is listed -/
theorem delivery_mint_listed (ch : WChain) (a : Acct) (par w κ id v h k N) :
    UpTo H (M.calls T H ch ++ ((a.keys H).full H k N).calls H (epochs T.P ch)) (M.Wd T H ch →
      (h, mint H κ id v) ∈ forms ch → scanMint H a par w κ id v = some (k, N) →
      (Accept T.P H (a.keys H) ch.pub k N ↔ (a.keys H).full H k N ∉ spent ch)) ∧
    (κ = H .own [M.G H 17 [par, a.xk H par, w], a.pk H (M.G H 16 [par, a.xk H par, w])] →
      (scanMint H a par w κ id v).isSome) := ⟨upTo_iff.2 (mint_accept hT), fun e => by simp [scanMint, Note.tri, e]⟩
end PrunedLedger.LedgerResults
