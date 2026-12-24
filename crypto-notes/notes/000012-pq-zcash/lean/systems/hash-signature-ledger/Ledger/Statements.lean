import Ledger.LivenessLocality
import Ledger.PruningTheorem
import Ledger.ApprovalCounts
import Ledger.Liveness
import Ledger.RingWithoutPremise
import Ledger.KernelNonVacuity
/-! The main statements. H is any function. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)

/-- the finder is silent exactly on clean lists; what it outputs is a break among the listed calls -/
theorem finder_spec (D : List Call) : (finder H D = none ↔ Clean H D) ∧
    ∀ b, finder H D = some b → Break H b ∧ b.1 ∈ D ∧ b.2 ∈ D := ⟨finder_none, fun _ => finder_some⟩
/-- each result below holds on any larger list -/
theorem larger {D D' : List Call} (s : D ⊆ D') :
    (Clean H D' → Clean H D) ∧ ∀ C, UpTo H D C → UpTo H D' C := ⟨(·.mono s), fun _ h => h.mono s⟩

theorem path_climb_complete (t : Tag) (ls : List (List Nat)) (i x : Nat) (hm : ls.length ≤ 2 ^ P.d') (hi : i < ls.length)
    (hl : ls[i].length ≤ 2 ^ P.d) (hx : x ∈ ls[i]) : ∃ π, Climbs P (H t) x π (forest P (H t) ls) ∧ index P π = i :=
  ⟨_, paths_complete (H t) hm hi (by simpa [hi] using hl) (by simpa [hi] using hx)⟩
theorem opening_commit_inj (t t' : Tri Nat) (N N' : Full Nat) (c : Clean H (t.calls ++ t'.calls ++ N.calls H [] ++ N'.calls H [])) :
    (t.cm H = t'.cm H → t = t') ∧ (N.cm H = N'.cm H → N = N') ∧ (N.pk H = N'.pk H → N.ak = N'.ak ∧ N.nk = N'.nk) := by
  obtain ⟨G, i, a⟩ := transfer c; simp only [ag_append] at a
  rw [← Tri.loc a.1.1.1, ← Tri.loc a.1.1.2, ← (Full.loc a.1.2).cm, ← (Full.loc a.2).cm, ← (Full.loc a.1.2).pk,
    ← (Full.loc a.2).pk]
  exact ⟨(Tri.cm_inj i).1, (Full.cm_inj i).1, (Full.pk_inj i).1⟩
theorem opening_nullifier_inj (N N' : Full Nat) (f f' : Nat) (c : Clean H (N.calls H [f] ++ N'.calls H [f']))
    (e : N.nf H f = N'.nf H f') : f = f' ∧ N.nk = N'.nk ∧ N.ak = N'.ak ∧ N.rcm = N'.rcm ∧ N.ψ = N'.ψ := by
  obtain ⟨G, i, a⟩ := transfer c; simp only [ag_append] at a
  rw [← (Full.loc a.1).nf _ (by simp), ← (Full.loc a.2).nf _ (by simp), Full.nf_inj i, Full.mk_inj i] at e
  exact ⟨e.2, e.1⟩
/-- A fixes its opening; rk, B, α and α* fix tag and arguments; B fixes the nonzero α and α* -/
theorem opening_desc_inj (x y : Opening Nat) (t t' : Tag) (a a' αs αs' : List Nat) (s s' : Nat)
    (c : Clean H (x.calls H ++ y.calls H ++ [(t, a), (t', a'), (.acts, bArgs P αs s), (.acts, bArgs P αs' s')])) :
    (x.desc H = y.desc H → x = y) ∧ (H t a = H t' a' → t = t' ∧ a = a') ∧ H t a ≠ 0 ∧
    (0 ∉ αs → 0 ∉ αs' → H .acts (bArgs P αs s) = H .acts (bArgs P αs' s') → αs = αs' ∧ s = s') := by
  obtain ⟨G, i, g⟩ := transfer c; simp only [ag_append, ag_cons] at g
  rw [← (Opening.loc g.1.1).2, ← (Opening.loc g.1.2).2, ← g.2.1, ← g.2.2.1, ← g.2.2.2.1, ← g.2.2.2.2.1]
  exact ⟨(Opening.desc_inj i).1, i.eq.1, i.ne, fun z z' e =>
    bArgs_inj (fun _ h n => z (n ▸ h)) (fun _ h n => z' (n ▸ h)) (i.eq.1 e).2⟩
theorem opening_effect_inj (x y : Eff Nat) (c : Clean H (x.calls ++ y.calls)) (e : x.tx H = y.tx H) : x = y :=
  Eff.args_inj (Prod.mk.inj (c.1 (.tx, x.args) (by simp [Eff.calls]) (.tx, y.args) (by simp [Eff.calls]) e)).2
/-- the pruned validator: the verdict on a block (any hash, any boxes) -/
theorem pruning_check (pv ps) (ch : Chain) (b : List Form) (v : Valid P H pv ps ch) :
    Valid P H pv ps (ch ++ [b]) ↔ check P H pv ps (summary P H ch) b := pruned_check ch b v
/-- every place of a witnessed chain ends a witnessed chain -/
theorem spendable_place (ch rest : WChain) (b b' : List WForm) (w : Wd P H (ch ++ (b ++ b') :: rest)) :
    Wd P H (ch ++ [b]) := w.place

include hP
theorem path_climb_sound_form (t : Tag) (x : Nat) (π : Path) (ls : List (List Nat)) (hx : x ≠ 0)
    (h : Climbs P (H t) x π (forest P (H t) ls)) (c : Clean H (climbCalls H t x π ++ forestCalls P H t ls)) :
    ∃ hi : index P π < ls.length, x ∈ ls[index P π] := by
  obtain ⟨G, i, a⟩ := transfer c; simp only [ag_append] at a
  have := paths_sound hP i t hx (π := π) (ls := ls) (by rw [Climbs, climb_loc a.1, forest_loc a.2]; exact h)
  exact ⟨this.1, by simpa [this.1] using this.2⟩
theorem ring_balance_clean (an Y) : Clean H (Y.callsV P H) → RingBalance P H an Y :=
  lift (C := (RingBalance P · an Y)) (fun _ i => ring_balance hP i an Y) fun _ a _ => loc_ring_balance a
theorem sharing_desc (an an' X Y) : Clean H (X.callsV P H ++ Y.callsV P H) → RingSharing P H an an' X Y :=
  lift (C := (RingSharing P · an an' X Y)) (fun _ i => ring_sharing hP i an an' X Y) fun _ a _ => loc_ring_sharing a
theorem birth_absence_form (ch ℓ x w) : Clean H (callsV P H ch ++ (.pub, [x.id]) :: w.calls P H x) → BirthOrder P H ch ℓ x w :=
  lift (C := (BirthOrder P · ch ℓ x w)) (fun _ i => birth_order hP i ch ℓ x w) fun _ a _ => loc_birth_order a
theorem birth_absence_tri (ch t) : Clean H (callsV P H ch ++ t.calls) → LeafMade P H ch t :=
  lift (C := (LeafMade P · ch t)) (fun _ i => leaf_made_form hP i ch t) fun _ a _ => loc_leaf_made a
theorem spend_window_case (ch) : Clean H (callsV P H ch) → SpendWindow P H ch :=
  lift (C := (SpendWindow P · ch)) (fun _ i => spend_window_form hP i ch) fun _ a _ => loc_spend_window a

theorem supply_upto (ch) (Ns : List (Full Nat)) :
    UpTo H (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch))) (SupplyForm P H ch Ns) := upTo_iff.2 <|
  lift (C := (SupplyForm P · ch Ns)) (fun _ i => supply_ok hP i ch Ns) fun _ a _ => loc_supply hP a
theorem credited_covered_upto (ch) (Ns : List (Full Nat)) :
    UpTo H (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch))) (CoversWeak P H ch Ns) := upTo_iff.2 <|
  lift (C := (CoversWeak P · ch Ns)) (fun _ i => covers_weak hP i ch Ns) fun _ a _ => loc_covers_weak a
theorem distinct_nullifiers_upto (ch) (N N' : Full Nat) (f f') :
    UpTo H (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f']) (DistinctNullifiers P H ch N N' f f') := upTo_iff.2 <|
  lift (C := (DistinctNullifiers P · ch N N' f f')) (fun _ i => distinct_nullifiers hP i ch N N' f f') fun _ a _ => loc_distinct_nullifiers a
theorem nullifier_needs_spend_upto (ch) (N : Full Nat) (f) : UpTo H (callsV P H ch ++ N.calls H [f]) (NullifierOnlySpend P H ch N f) := upTo_iff.2 <|
  lift (C := (NullifierOnlySpend P · ch N f)) (fun _ i => nf_ok hP i ch N f) fun _ a _ => loc_nullifier_only_spend a
theorem no_preemption_upto (ch ℓ) (Y : WForm) : UpTo H (callsV P H ch ++ Y.callsV P H) (NoPreemption P H ch ℓ Y) := upTo_iff.2 <|
  lift (C := (NoPreemption P · ch ℓ Y)) (fun _ i => no_preemption hP i ch ℓ Y) fun _ a _ => loc_no_preemption a
theorem approval_needs_owner_upto (an) (Y : WForm) (runs : List (Run Nat)) (avk β N f f' j) :
    UpTo H (Y.calls P H ++ runs.flatMap (·.calls P H) ++ Own.calls H (N, avk, β) [f] ++
      (Y.v j).ins.flatMap (·.calls H [f'])) (ApprovalOwner P H S an Y runs avk β N f f' j) := upTo_iff.2 <|
  lift (C := (ApprovalOwner P · S an Y runs avk β N f f' j)) (fun _ i => approval_owner_ok hP i an Y runs avk β N f f' j) fun _ a _ => loc_approval_owner a
theorem approval_truth_obeys_upto (an) (Y : WForm) (R : Run Nat) :
    UpTo H (Y.callsV P H ++ R.calls P H) (ApprovalTruth P H an Y R) := upTo_iff.2 <|
  lift (C := (ApprovalTruth P · an Y R)) (fun _ i => approval_truth_ok hP i an Y R) fun _ a _ => loc_approval_truth a
theorem approval_runs_disjoint_upto (an) (Y : WForm) (R R' : Run Nat) :
    UpTo H (Y.callsV P H ++ R.calls P H ++ R'.calls P H) (ApprovalRuns P H an Y R R') := upTo_iff.2 <|
  lift (C := (ApprovalRuns P · an Y R R')) (fun _ i => approval_runs_ok hP i an Y R R') fun _ a _ => loc_approval_runs a
theorem approval_uncovered_net_upto (an) (Y : WForm) (Rs : List (Run Nat)) :
    UpTo H (Y.callsV P H ++ Rs.flatMap (·.calls P H)) (ApprovalGaps P H an Y Rs) := upTo_iff.2 <|
  lift (C := (ApprovalGaps P · an Y Rs)) (fun _ i => approval_gaps_ok hP i an Y Rs) fun _ a _ => loc_approval_gaps a
theorem approval_tx_binding_upto (an an') (X Y : WForm) :
    UpTo H (X.callsV P H ++ Y.callsV P H) (ApprovalSameTx P H an an' X Y) := upTo_iff.2 <|
  lift (C := (ApprovalSameTx P · an an' X Y)) (fun _ i => approval_same_tx_ok hP i an an' X Y) fun _ a _ => loc_approval_same_tx a
theorem owner_decides_form (ch) (runs : List (Run Nat)) (os : List Own) (ℓ) (Y : WForm) :
    UpTo H (calls P H ch ++ runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H (epochs P ch)) ++ Y.callsV P H)
      (OwnerDecides P H S ch runs os ℓ Y) := upTo_iff.2 <|
  lift (C := (OwnerDecides P · S ch runs os ℓ Y)) (fun _ i => owner_decides hP i ch runs os ℓ Y) fun _ a _ => loc_owner_decides a
theorem foreign_theft_bound_form (ch) (runs : List (Run Nat)) (os : List Own) :
    UpTo H (calls P H ch ++ runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H [])) (TheftBound P H S ch runs os) :=
  upTo_iff.2 <| lift (C := (TheftBound P · S ch runs os)) (fun _ i => theft_bound_form hP i ch runs os) fun _ a _ => loc_theft_bound hP a

/-- the pruned validator: the next state (with the next anchor) -/
theorem pruning_step (pv ps) (ch : Chain) (b : List Form) (v : Valid P H pv ps (ch ++ [b])) :
    summary P H (ch ++ [b]) = step P H (summary P H ch) b := pruned_step hP ch b (by simpa using v.1.1)
theorem pruning_size (pv ps) (ch : Chain) (v : Valid P H pv ps ch) : let s := summary P H ch
    s.F0.length + s.F1.length ≤ (2 * P.E - 1) * P.ν ∧ s.ans.length ≤ 2 * P.E ∧ s.fr.length + s.fh.length = 2 * P.d' :=
  pruned_size hP ch v.1.2.1

theorem spendable_keys_upto (ch) (R : Run Nat) (sk k N) :
    UpTo H (callsV P H ch ++ R.calls P H ++ (keys H S sk).calls H k N (epochs P ch))
      (SpendOwnKeys P H ch R (keys H S sk) k N) := upTo_iff.2 <|
  lift (C := (SpendOwnKeys P · ch R (keys H S sk) k N)) (fun _ i => spend_own_keys_ok hP i ch R (keys H S sk) k N) fun _ a _ => loc_spend_own_keys a
/-- any hash: the device accepts; the effect and its witnesses do not depend on chain, height or fee -/
theorem spendable_plan_device (sk q z memo) (ok : Req.Ok P H (keys H S sk) q) :
    (plan P H (keys H S sk) q z id memo).run.Ok P H ∧ ∀ ch ℓ fee ch' ℓ' fee',
      let Y := pform P H S (keys H S sk) (sigKey H sk) q z memo ch ℓ fee
      let Y' := pform P H S (keys H S sk) (sigKey H sk) q z memo ch' ℓ' fee'
      Y.eff = Y'.eff ∧ Y.sw = Y'.sw := ⟨plan_device hP ok, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem spendable_heights (ℓ) : ℓ + (P.E - P.L) ≤ (ep P ℓ + 2) * P.E := heights hP ℓ
theorem spendable_plan_upto (hS : S.Correct) (sk q z memo) (ch : WChain) (ℓ fee) : let K := keys H S sk; let r := sigKey H sk
    UpTo H (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee)
      (SpendAlone P H S K r q z memo ch ℓ fee) := upTo_iff.2 <|
  lift (C := (SpendAlone P · S _ _ q z memo ch ℓ fee)) (fun _ i => spend_alone hP i hS (by rfl) q z memo ch ℓ fee) fun _ a _ => loc_spend_alone hP a
theorem spendable_next_block_upto (hS : S.Correct) (sk) (q : Req Nat) (z memo) (ch : WChain) (ℓ fee) (ch' : WChain) (b) :
    let K := keys H S sk; let r := sigKey H sk
    UpTo H (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ℓ fee ++
        callsV P H (ch' ++ [b]) ++ q.ins.flatMap fun x => K.calls H x.1 x.2 (epochs P (ch' ++ [b])))
      (SpendLands P H S K r q z memo ch ℓ fee ch' b) := upTo_iff.2 <|
  lift (C := (SpendLands P · S _ _ q z memo ch ℓ fee ch' b)) (fun _ i => spend_lands hP i hS (by rfl) q z memo ch ℓ fee ch' b) fun _ a _ => loc_spend_lands hP a
theorem spendable_sweep_upto (hS : S.Correct) (sk k N pk z) (ch : WChain) :
    let K := keys H S sk; let r := sigKey H sk; let q := sweep P k N pk ch.length
    UpTo H (callsV P H ch ++ planCalls P H K q z [] (psig P H S K r q z []) ch.pub ch.length 0)
      (SweepAccepted P H S K r k N pk z ch) := upTo_iff.2 <|
  lift (C := (SweepAccepted P · S _ _ k N pk z ch)) (fun _ i => sweep_accepted hP i hS (by rfl) k N pk z ch) fun _ a _ => loc_sweep_accepted hP a

theorem events_notes (ch) (Ns : List (Full Nat)) :
    UpTo H (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch))) (PublicCovers P H ch Ns) := upTo_iff.2 <|
  lift (C := (PublicCovers P · ch Ns)) (fun _ i => public_covers hP i ch Ns) fun _ a _ => loc_public_covers a
theorem events_nullifier (ch) (N N' : Full Nat) (f f') :
    UpTo H (callsV P H ch ++ N.calls H [f, f'] ++ N'.calls H [f']) (PublicTagsApart P H ch N N' f f') := upTo_iff.2 <|
  lift (C := (PublicTagsApart P · ch N N' f f')) (fun _ i => public_tags_apart hP i ch N N' f f') fun _ a _ => loc_public_tags_apart a
theorem events_form (ch ℓ) (Y : WForm) :
    UpTo H (callsV P H ch ++ Y.callsV P H ++ Y.ins.flatMap (·.calls H (epochs P ch))) (PublicNoMeet P H ch ℓ Y) :=
  upTo_iff.2 <| lift (C := (PublicNoMeet P · ch ℓ Y)) (fun _ i => public_no_meet hP i ch ℓ Y) fun _ a _ => loc_public_no_meet a
theorem events_owner (ch) (runs : List (Run Nat)) (o : Own) (f) :
    UpTo H (calls P H ch ++ runs.flatMap (·.calls P H) ++ o.calls H [f]) (PublicOwnerRun P H S ch runs o f) :=
  upTo_iff.2 <| lift (C := (PublicOwnerRun P · S ch runs o f)) (fun _ i => public_owner_run_ok hP i ch runs o f) fun _ a _ => loc_public_owner_run a
theorem events_runs (ch) (R R' : Run Nat) :
    UpTo H (callsV P H ch ++ R.calls P H ++ R'.calls P H) (PublicRunMatch P H ch R R') := upTo_iff.2 <|
  lift (C := (PublicRunMatch P · ch R R')) (fun _ i => public_run_match_ok hP i ch R R') fun _ a i => loc_public_run_match hP a i
omit hP
/-- the premises hold together on a clean list: a deposit, and a payment over three cells with reads -/
theorem nonvacuous : ToySizeRuns.P.Ok ∧ ToySizeRuns.S.Correct ∧ Honest ToySizeRuns.P ToySizeRuns.H ToySizeRuns.S ToySizeRuns.c2 ToySizeRuns.runs ToySizeRuns.os ∧
    (Wd ToySizeRuns.P ToySizeRuns.H ToySizeRuns.c1 ∧ ToySizeRuns.q1.Ok ToySizeRuns.P ToySizeRuns.H ToySizeRuns.A ∧
      Due ToySizeRuns.P ToySizeRuns.H ToySizeRuns.A ToySizeRuns.q1 (plan ToySizeRuns.P ToySizeRuns.H ToySizeRuns.A ToySizeRuns.q1 2 id [9]) ToySizeRuns.c1.pub 6 1) ∧
    type_of% ToySizeRuns.clean := ⟨ToySizeRuns.P_ok, ToySizeRuns.S_ok, ToySizeRuns.honest, ToySizeRuns.due, ToySizeRuns.clean⟩
end PrunedLedger.LedgerResults
