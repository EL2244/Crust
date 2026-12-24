import PrunedLedger.LinkedHonestLocality
import PrunedLedger.SpendAuthority
/-! Quorums under Eo, and authority and safe accounts in all four modes -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} {P : Params} (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (cid : Nat)
theorem quorum_eo (x) (e : LinkedMode.Ev) (A : Roster) (j) : Clean H (e.calls H cid x ++ A.calls H) → LinkedMode.Pass P H G cid x e →
    j < x.c → (e.k j).a.avk H = A.avk H → (A.Has (max 1 A.thr) fun _ => LinkedMode.Backs H G x e j) ∧ (e.k j).c = x.c := fun c p hj a =>
  let ⟨_, i, g⟩ := transfer c
  have l := LinkedMode.loc (P := P) (G := G) (ag_append.1 g).1
  let ⟨⟨u, nd, ln, q⟩, r⟩ := LinkedMode.quorum_backs i (l.2.1 p) hj (A := A) (by rw [(l.2.2 j hj).1, Roster.loc (ag_append.1 g).2, a])
  ⟨⟨u, nd, ln, fun π m => let ⟨k, b, d⟩ := q π m; ⟨k, b, (l.2.2 j hj).2 k d⟩⟩, r⟩
/-- under Eo every cell has a γ of the range (0, c) -/
theorem quorum_eo_range (x) (e : LinkedMode.Ev) : Clean H (e.calls H cid x) → LinkedMode.Pass P H G cid x e →
    ∀ j < x.c, (e.k j).a.γ = H .rng [(e.k j).a.ζ, 0, x.c] := fun c p j hj => by
  have := c.1 (.cc, _) (.head _) (.cc, _) (.tail _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨j, List.mem_range.2 hj, .head _⟩))) (p.2 j hj).1
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at this
  rw [this.2.2]; exact (p.2 j hj).2.2.1
theorem authority_eo (hT : T.Ok) (Y : WForm) (e : LinkedMode.Ev) (runs : List Press) (lost) (A : Roster) (β N f f' j) :
    UpTo H (Y.callsV (T.parOf Y.eff) H ++ e.calls H cid Y.eff ++ runs.flatMap (·.calls T H) ++ A.calls H ++
      Own.calls H (N, A.avk H, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f']))
      (LinkedMode.AuthorityBacks H G cid e T Y runs lost A β N f f' j) := upTo_iff.2 <|
  lift (C := (LinkedMode.AuthorityBacks · G cid e T Y runs lost A β N f f' j)) (fun _ i => LinkedMode.linked_authority hT i _ _ _ _ _ _ _ _ _ _) fun _ a _ => LinkedMode.loc_authority_backs a
variable (hT : T.Ok) (hl : ∀ r ∈ T.rows, 1 ≤ r.lam)
include hT hl
/-- **Spend authority, in all four modes.** If cell j spends a note of A, or has a descriptor of a run under A's avk, then
max(1, thr) seats of A have a lost key, or a run under avk on this effecting data with j in its range. -/
theorem authority_seats (Y : WForm) (e : LinkedOwners.Ev) (runs : List Press) (lost) (A : Roster) (β) (N : Full Nat) (f f' j) :
    UpTo H (Y.callsV (T.parOf Y.eff) H ++ LinkedOwners.evCalls T H Y.eff e ++ runs.flatMap (·.calls T H) ++ A.calls H ++
      Own.calls H (N, A.avk H, β) [f] ++ (Y.v j).ins.flatMap (·.calls H [f']))
    (RingB T H Y → LinkedOwners.Files T H S G Y.eff e → (∀ R ∈ runs, R.Ok T H) →
      LinkedOwners.NoForg T H S G runs lost A Y.eff e → j < Y.eff.c →
      ((N.Of H (A.avk H) β ∧ ∃ N' ∈ (Y.v j).ins, N'.pk H = N.pk H ∨ N'.cm H = N.cm H ∨ N'.nf H f' = N.nf H f) ∨
        ∃ R ∈ runs, R.avk = A.avk H ∧ ∃ c ∈ R.cells, (R.opening (T.parOf R.eff) H c).desc H = Y.eff.a j) →
      A.Has (max 1 A.thr) fun _ k => lost k ∨ ∃ R ∈ runs,
        (T.rowOf Y.eff).file.reads R.key = (T.rowOf Y.eff).file.reads k ∧ R.eff = Y.eff ∧ R.avk = A.avk H ∧
        R.lo ≤ j ∧ j < R.hi) := upTo_iff.2 fun C r p ok nf hj h => by
  have rg : ∀ R ∈ runs, R.eff = Y.eff → R.lo ≤ j ∧ j < R.hi := fun R m e =>
    have d := (ok R m).2.2.2.1; ⟨d.1.le.trans (Nat.zero_le _), by rw [d.2.1, e]; exact hj⟩
  unfold LinkedOwners.Files LinkedOwners.NoForg LinkedOwners.evCalls at *
  by_cases u : (T.rowOf Y.eff).file = .Eo <;> simp only [u, if_true, if_false] at p nf C
  · obtain ⟨l, a, b, c⟩ := upTo_iff.1 (authority_eo H G _ hT Y e.2 runs lost A β N f f' j) C r p ok (nf j hj) hj h
    exact ⟨l, a, b, fun π m => (c π m).imp fun _ k => ⟨k.1, k.2.imp_right fun ⟨R, m, x, y, z⟩ =>
      ⟨R, m, by simpa [File.reads, u] using x, y, z, rg R m y⟩⟩⟩
  · obtain ⟨l, a, b, c⟩ := upTo_iff.1 (authority_spend H S G hT hl Y e.1 runs lost A β N f f' j) C r p ok nf hj h
    exact ⟨l, a, b, fun π m => (c π m).imp fun _ k => ⟨k.1, k.2.imp_right fun ⟨R, m, x, y, z⟩ => ⟨R, m, x, y, z, rg R m y⟩⟩⟩
theorem owners_spend_form (ch ev runs lost os r ℓ Y) : UpTo H (LinkedOwners.honCalls T H ch ev runs os (epochs T.P ch) ++
    formCalls T H (T.par r) ch.pub Y) (LinkedOwners.SpendApproved T H S G ch ev runs lost os r ℓ Y) := upTo_iff.2 <|
  lift (C := (LinkedOwners.SpendApproved T · S G ch ev runs lost os r ℓ Y)) (fun _ i => LinkedOwners.spend_approved hT hl i) fun _ a i => LinkedOwners.loc_spend_approved hT i a
theorem owners_theft_bound (ch ev runs lost os) : UpTo H (LinkedOwners.honCalls T H ch ev runs os [])
    (LinkedOwners.ForeignSpend T H S G ch ev runs lost os) := upTo_iff.2 <|
  lift (C := (LinkedOwners.ForeignSpend T · S G ch ev runs lost os)) (fun _ i => LinkedOwners.foreign_spend hT hl i) fun _ a _ => LinkedOwners.loc_foreign_spend hT a
theorem owners_safe_account (ch ev runs lost o f) : UpTo H (LinkedOwners.honCalls T H ch ev runs [o] [f])
    (LinkedOwners.NfListed T H S G ch ev runs lost o f) := upTo_iff.2 <|
  lift (C := (LinkedOwners.NfListed T · S G ch ev runs lost o f)) (fun _ i => LinkedOwners.nf_listed hT hl i) fun _ a _ => LinkedOwners.loc_nf_listed hT a
end PrunedLedger.LedgerResults
