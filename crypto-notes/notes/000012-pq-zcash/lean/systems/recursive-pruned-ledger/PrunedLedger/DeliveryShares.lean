import PrunedLedger.MemoDisplay
import PrunedLedger.ShareBound
import PrunedLedger.DeliveryShareToys
/-! Delivery and shares -/
namespace PrunedLedger.LedgerResults
open M
variable {P : Params} (H : Hash Nat) (Q : Kem) (a : Acct) (r : Row) (vs : List Nat)
/-- Y has witnesses of V2, V3, V5, V6; R is a whole run on its tx that passed the memo check for a -/
abbrev Ran (P : Params) (an : Nat) (Y : WForm) (R : Run Nat) (ps : List Pay) : Prop :=
  RingOnly.Ring P H an Y ∧ On P H R Y ∧ (R.lo = 0 ∧ R.hi = R.eff.c) ∧ D5 H Q a r R ps ∧ parOf R.eff ∈ vs
/-- inputs are displayed payments, other outputs (void or listed), change, vb, fee; and the sum -/
theorem delivery_run_outputs (hP : P.Ok) (an) (Y : WForm) (R : Run Nat) (ps) : UpTo H (Y.callsV P H ++ R.calls P H)
    (Ran H Q a r vs P an Y R ps → let shown := fun o : Note Nat × Nat => (displayed H a R.eff ps o.1).isSome
      Y.outs H = (outsOf R).map (·.1.tri H) ∧
      ((change H a Y.toForm).tri H = Y.change ∧ ∃ k, (k, change H a Y.toForm) ∈ scan H Q a Y.toForm vs) ∧
      (∀ o ∈ outsOf R, Void o.1 ∨ shown o ∨ ∃ k, (k, o.1) ∈ scan H Q a Y.toForm vs) ∧
      val (·.v) Y.ins = val (·.1.v) ((outsOf R).filter shown) + val (·.1.v) ((outsOf R).filter (!shown ·)) +
        Y.change.v + Y.eff.vb + Y.fee ∧ ∀ f ∈ R.lastFee, Y.fee ≤ f.cap) := upTo_iff.2 fun c ⟨g, on, w, d5, v⟩ => by
  obtain ⟨t, ob⟩ := upTo_iff.1 (approval_run_weak hP H an Y R) c g on
  have hi : R.hi = Y.eff.c := t.1 ▸ w.2
  obtain ⟨l1, l2⟩ := own_listed hP g t ob on.1.1 w.1 hi d5 v
  have o := (ob.2 w.1 hi).2.2
  refine ⟨?_, l1, l2, ?_, fun f hf => ?_⟩
  · have := List.filter_map (f := Prod.fst) (p := fun a : DAct Nat => !a.spend) (l := R.acts.zipIdx)
    rw [List.zipIdx_map_fst] at this
    rw [o, this]; simp [outsOf, Function.comp_def]
  · have b := balRing hP (c.mono (List.subset_append_left ..)) g
    have := g.last hP
    rw [← val_split, outs_val (H := H), ← o, b, WForm.change]; dsimp only; omega
  · obtain ⟨c, hc, hf⟩ := Option.bind_eq_some_iff.1 hf
    exact ((ob.1 c (List.mem_of_getLast? hc)).1 f hf).2.2.1
/-- b lists an output displayed with the fingerprint of its address k, unless Dec fails -/
theorem delivery_fingerprint (hP : P.Ok) (an) (Y : WForm) (R : Run Nat) (ps) (b : Acct) (k par : Nat) (y : Pay) (o) :
    UpTo H (Y.callsV P H ++ R.calls P H ++ (y.fpCalls H (parOf R.eff) ++ (b.str H Q par k).fpCalls H par))
    (Ran H Q a r vs P an Y R ps → o ∈ outsOf R → displayed H a R.eff ps o.1 = some y →
      y.fp H (parOf R.eff) = (b.str H Q par k).fp H par →
      let key := b.pair H Q par (b.pick H par k); let c := y.enc H Q a par (cmOf H o.1) o.2
      (k, o.1) ∈ scan H Q b Y.toForm vs ∨ y.ke = key.1 ∧ Q.dec key.2 c.1 ≠ some c.2) :=
  upTo_iff.2 fun c ⟨g, on, w, d5, v⟩ m s e =>
    have t := (upTo_iff.1 (approval_run_weak hP H an Y R) (c.mono (List.subset_append_left ..)) g on).1
    or_iff_not_imp_right.2 fun n => paid_listed hP g t on.1.1 w.1 (t.1 ▸ w.2) d5 v m s
      (c.mono (List.subset_append_right ..)) e fun q => not_not.1 fun u => n ⟨q, u⟩
/-- Accept credits whatever Scan lists from a mined form until it is spent -/
theorem delivery_accept_scan {T : Table} (hT : T.Ok) (ch : WChain) (x k N) :
    UpTo H (M.calls T H ch ++ ((a.keys H).full H k N).calls H (epochs T.P ch)) (M.Wd T H ch → x ∈ forms ch →
      (k, N) ∈ scan H Q a x.2.toForm vs → (Accept T.P H (a.keys H) ch.pub k N ↔ (a.keys H).full H k N ∉ spent ch)) :=
  upTo_iff.2 (listed_accept hT)
/-- The share bound; the left side also counts w if no run holds the fee note -/
theorem share_bound (hP : P.Ok) (an) (Y : WForm) (ss : List Share) :
    UpTo H (Y.callsV P H ++ ss.flatMap (·.calls P H)) (SharesPay P H an Y ss) := upTo_iff.2 <|
  lift (C := (SharesPay P · an Y ss)) (fun _ i => shares_pay hP i an Y ss) fun _ a _ => loc_shares_pay a
open ToySizeRuns in
set_option synthInstance.maxSize 8000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- the premises hold on clean lists; a changed entry, a hidden list and an unopened own word are refused -/
theorem delivery_share_runs : (Ran ToySizeRuns.H kem ra row [3] ToySizeRuns.P 0 YMemo (RMemo memoFixture) [yb, ya] ∧
      finder ToySizeRuns.H (YMemo.callsV ToySizeRuns.P ToySizeRuns.H ++ (RMemo memoFixture).calls ToySizeRuns.P ToySizeRuns.H) = none ∧
      (scan ToySizeRuns.H kem ra YMemo.toForm [3]).map (·.2.v) = [10, 1, 8] ∧ (scan ToySizeRuns.H kem rb YMemo.toForm [3]).map (·.2.v) = [20] ∧
      ¬ D5 ToySizeRuns.H kem ra row (RMemo (memoFixture.set 8 0)) [yb, ya]) ∧
    RingOnly.Ring ToySizeRuns.P ToySizeRuns.H 0 YShare ∧ sA.Ok ToySizeRuns.P ToySizeRuns.H ∧ sB.Ok ToySizeRuns.P ToySizeRuns.H ∧ sA.payAt ToySizeRuns.H (0, 1) = 30 ∧ sB.payVb ToySizeRuns.H = 2 ∧
      finder ToySizeRuns.H (YShare.callsV ToySizeRuns.P ToySizeRuns.H ++ [sA, sB].flatMap (·.calls ToySizeRuns.P ToySizeRuns.H)) = none ∧
      ¬ Share.Ok ToySizeRuns.P ToySizeRuns.H { sA with op := [o3] } ∧ ¬ Share.Ok ToySizeRuns.P ToySizeRuns.H { sB with op := [o1, o3] } := by decide +kernel
end PrunedLedger.LedgerResults
