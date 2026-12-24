import PrunedLedger.PaidPlaces
import PrunedLedger.RowsMintToy
/-! Well-formed chains and the claims over M.Wd. H is any function. Across rows only C is read (supply_rows_fix). -/
namespace PrunedLedger.LedgerResults
open M (Table Row Lift an anCalls liftTo formCalls)
variable {T : Table} (hT : T.Ok) (H : Hash Nat)
theorem lift_lands_below (ch : Chain) (l : Lift) (ℓ) : Clean H (l.calls H ++ anCalls T H ch) → ℓ ≤ ch.length →
    l.π.length = T.lg + 2 → l.lo ≠ 0 → l.hi H = an T H ch ℓ → ∃ ℓ' < ℓ, l.lo = an T H ch ℓ' := M.lift_sound
/-- across rows: B fixes C, the α and α* -/
theorem supply_rows_fix (P P' : Params) (αs αs' : List Nat) (s s' : Nat) (l : αs.length ≤ P.C) (l' : αs'.length ≤ P'.C)
    (z : 0 ∉ αs) (z' : 0 ∉ αs') (c : Clean H [(.acts, bArgs P αs s), (.acts, bArgs P' αs' s')])
    (e : H .acts (bArgs P αs s) = H .acts (bArgs P' αs' s')) : P.C = P'.C ∧ αs = αs' ∧ s = s' := by
  have e := (Prod.mk.inj (c.1 _ (.head _) _ (.tail _ (.head _)) e)).2
  have k : P.C = P'.C := by have := congrArg List.length e; simp [bArgs] at this; omega
  exact ⟨k, bArgs_inj (P := P) (fun _ h n => z (n ▸ h)) (fun _ h n => z' (n ▸ h)) (e.trans (by rw [bArgs, ← k]; rfl))⟩
theorem pruned_check_rows (t) (ch : Chain) (b) (v : M.Valid T H t ch) :
    M.Valid T H t (ch ++ [b]) ↔ M.check T t (M.summary T H ch) b := M.prune_check b v
/-- two rows, mints, cells at two anchors pass; wrong row, expiry and a second spend do not -/
theorem supply_example : open M.ToyAnchors in M.ToyAnchors.T.Ok ∧ M.Wd M.ToyAnchors.T ToySizeRuns.H c2 ∧ pool c2.pub = 37 ∧
    ¬ M.Wd M.ToyAnchors.T ToySizeRuns.H (c1 ++ [[pf r0 q1 2 c1 5]]) ∧ ¬ M.Wd M.ToyAnchors.T ToySizeRuns.H (c0 ++ [[], [], [pf r1 q0 1 c0 1]]) ∧
    ¬ M.Wd M.ToyAnchors.T ToySizeRuns.H (c2 ++ [[pf r1 q1 3 c2 6]]) := ⟨M.ToyAnchors.T_ok, M.ToyAnchors.good⟩
theorem supply_example_clean : type_of% M.ToyAnchors.clean ∧ type_of% M.ToyAnchors.bad_clean := ⟨M.ToyAnchors.clean, M.ToyAnchors.bad_clean⟩
/-- without ℓ ≤ h a note is spent before its birth and again after it -/
theorem supply_bound_needed : open M.ToyAnchors in Loose d1 ∧ ¬ (spent d1).Nodup ∧ ¬ M.Wd M.ToyAnchors.T ToySizeRuns.H d1 := M.ToyAnchors.bad
include hT
theorem lift_exists_near (ch : Chain) (i ℓ) (lt : i < ℓ) (le : ep T.P ℓ ≤ ep T.P i + 1) :
    M.Lifts T H (an T H ch i) [liftTo T H ch i ℓ] (an T H ch ℓ) := M.lift_exists hT lt le
theorem sweep_read_fresh (ch ℓ q f r) :
    UpTo H (M.calls T H ch ++ M.AnchorClaims.calls H r)
      (M.ReadFresh T H ch ℓ q f r) := upTo_iff.2 <|
  lift (C := (M.ReadFresh T · ch ℓ q f r)) (fun _ i => M.read_fresh hT i ch ℓ q f r) fun _ a i => M.loc_read_fresh a
theorem supply_ring_balance (r) (Y : WForm) :
    UpTo H (Y.callsV (T.par r) H)
      (M.RingBalance T H r Y) := upTo_iff.2 <|
  lift (C := (M.RingBalance T · r Y)) (fun _ i => M.ring_balance hT i r Y) fun _ a i => M.loc_ring_balance a
theorem supply_ring_overlap (r r') (X Y : WForm) :
    UpTo H (X.callsV (T.par r) H ++ Y.callsV (T.par r') H)
      (M.RingOverlap T H r r' X Y) := upTo_iff.2 <|
  lift (C := (M.RingOverlap T · r r' X Y)) (fun _ i => M.ring_overlap hT i r r' X Y) fun _ a i => M.loc_ring_overlap a
theorem supply_anchor_spends (r ch ℓ) (x : Inst) (w : Wit) (sp) :
    UpTo H (M.calls T H ch ++ (.an, [x.e, w.rt, w.hist, sp]) :: (.pub, [x.id]) :: w.calls (T.par r) H x)
      (M.AnchorSpends T H r ch ℓ x w sp) := upTo_iff.2 <|
  lift (C := (M.AnchorSpends T · r ch ℓ x w sp)) (fun _ i => M.anchor_spends hT i r ch ℓ x w sp) fun _ a i => M.loc_anchor_spends a
theorem supply_leaf_made (ch) (t : Tri Nat) :
    UpTo H (M.calls T H ch ++ t.calls)
      (M.LeafMade T H ch t) := upTo_iff.2 <|
  lift (C := (M.LeafMade T · ch t)) (fun _ i => M.leaf_made_form hT i ch t) fun _ a i => M.loc_leaf_made a
theorem supply_spend_once (ch) :
    UpTo H (M.calls T H ch)
      (M.SpendOnce T H ch) := upTo_iff.2 <|
  lift (C := (M.SpendOnce T · ch)) (fun _ i => M.spend_once hT i ch) fun _ a i => M.loc_spend_once a
theorem supply_balance_rows (ch) (Ns : List (Full Nat)) :
    UpTo H (M.calls T H ch ++ Ns.flatMap (·.calls H (epochs T.P ch)))
      (M.SupplyBalance T H ch Ns) := upTo_iff.2 <|
  lift (C := (M.SupplyBalance T · ch Ns)) (fun _ i => M.balance_form hT i ch Ns) fun _ a i => M.loc_supply_balance hT i a
theorem supply_cover_weak (ch) (Ns : List (Full Nat)) :
    UpTo H (M.calls T H ch ++ Ns.flatMap (·.calls H (epochs T.P ch)))
      (M.CoversWeak T H ch Ns) := upTo_iff.2 <|
  lift (C := (M.CoversWeak T · ch Ns)) (fun _ i => M.covers_weak hT i ch Ns) fun _ a i => M.loc_covers_weak hT i a
theorem supply_nf_distinct (ch) (N N' : Full Nat) (f f') :
    UpTo H (M.calls T H ch ++ N.calls H [f] ++ N'.calls H [f'])
      (M.NfDistinct T H ch N N' f f') := upTo_iff.2 <|
  lift (C := (M.NfDistinct T · ch N N' f f')) (fun _ i => M.nf_distinct hT i ch N N' f f') fun _ a i => M.loc_nf_distinct a
theorem supply_nf_spend_only (ch) (N : Full Nat) (f) :
    UpTo H (M.calls T H ch ++ N.calls H [f])
      (M.NfSpendOnly T H ch N f) := upTo_iff.2 <|
  lift (C := (M.NfSpendOnly T · ch N f)) (fun _ i => M.nf_spend_only hT i ch N f) fun _ a i => M.loc_nf_spend_only a
theorem supply_meet_shared_input (r) (ch : WChain) (ℓ Y) :
    UpTo H (M.calls T H ch ++ formCalls T H (T.par r) ch.pub Y)
      (M.MeetSharedInput T H r ch ℓ Y) := upTo_iff.2 <|
  lift (C := (M.MeetSharedInput T · r ch ℓ Y)) (fun _ i => M.meet_shared_input hT i r ch ℓ Y) fun _ a i => M.loc_meet_shared_input a
theorem supply_covers_apart (ch) (Ns : List (Full Nat)) :
    UpTo H (M.calls T H ch ++ Ns.flatMap (·.calls H (epochs T.P ch)))
      (M.CoversApart T H ch Ns) := upTo_iff.2 <|
  lift (C := (M.CoversApart T · ch Ns)) (fun _ i => M.covers_apart hT i ch Ns) fun _ a i => M.loc_covers_apart hT i a
theorem supply_tags_distinct (ch) (N N' : Full Nat) (f f') :
    UpTo H (M.calls T H ch ++ N.calls H [f, f'] ++ N'.calls H [f'])
      (M.TagsDistinct T H ch N N' f f') := upTo_iff.2 <|
  lift (C := (M.TagsDistinct T · ch N N' f f')) (fun _ i => M.tags_distinct hT i ch N N' f f') fun _ a i => M.loc_tags_distinct a
theorem supply_fresh_form (r) (ch : WChain) (ℓ) (Y : WForm) :
    UpTo H (M.calls T H ch ++ formCalls T H (T.par r) ch.pub Y ++ Y.ins.flatMap (·.calls H (epochs T.P ch)))
      (M.FreshForm T H r ch ℓ Y) := upTo_iff.2 <|
  lift (C := (M.FreshForm T · r ch ℓ Y)) (fun _ i => M.fresh_form hT i r ch ℓ Y) fun _ a i => M.loc_fresh_form hT i a
theorem pruned_step_rows (t) (ch : Chain) (b) (v : M.Valid T H t (ch ++ [b])) :
    M.summary T H (ch ++ [b]) = M.step T H (M.summary T H ch) b := M.prune_step hT b (by simpa using v.1)
theorem pruned_size_rows (t) (ch : Chain) (r : Row) (v : M.Valid T H t ch) (m : r ∈ T.rows) (mx : ∀ r' ∈ T.rows, r'.ν ≤ r.ν) :
    let s := M.summary T H ch; s.F0.length + s.F1.length ≤ (2 * T.P.E - 1) * r.ν ∧ s.ans.length ≤ 2 * T.P.E ∧
      s.fr.length + s.fh.length = 2 * T.P.d' ∧ s.fs.length = T.lg + 2 := M.prune_size hT v m mx
end PrunedLedger.LedgerResults
