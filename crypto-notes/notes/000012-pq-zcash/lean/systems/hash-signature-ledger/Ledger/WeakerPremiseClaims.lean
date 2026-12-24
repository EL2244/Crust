import Ledger.MintedLocality
import Ledger.ForgeryBoundLemmas
/-! Weaker premises: the claims without V1, V4, V7, V8; lifts and tables; forgeries in witnesses. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
/-- each weaker premise follows from the full one -/
theorem wider (an Y ch) : (Ring P H an Y → RingOnly.Ring P H an Y) ∧ (Wd P H ch → LiftedAnchors.Wd P H ch) :=
  ⟨fun r => ⟨r.1, fun j hj => let ⟨_, a, b, _, c, d, _⟩ := r.2 j hj; ⟨trivial, a, b, trivial, c, d⟩⟩,
   fun ⟨⟨⟨a, b, c, d⟩, v⟩, n⟩ => ⟨⟨⟨a, b, fun x m => ⟨(c x m).1, (c x m).2.1.2.1, (c x m).2.2⟩, d⟩,
     fun x m j hj => ⟨_, (c _ (mem_pub m)).2.1.1, v x m j hj⟩⟩, n⟩⟩
open Forge in
theorem witness_forgery_chance {U n : Nat} [NeZero n] (A : (Fin U → Nat × Nat) → AdvY U) (ε1 ε2 : ℚ)
    (h1 : ∀ i, advEuf P H S (fun k => (A k).names H S (fun a => (k a).1) []) n i ≤ ε1)
    (h2 : ∀ i, advPrf P H S (fun k => (A k).names H S (fun a => (k a).1) []) n i ≤ ε2) :
    (pr fun sk : Fin U → Fin n => forgesY P H S sk (A fun a => hostKeys H S (sk a)) [] []) ≤ U * (ε1 + ε2) :=
  forgeryY_bound P H S A h1 h2
/-- a witness that opens the item of V_j is one of the instance; the same for S_j -/
theorem items (G : Hash Nat) (x y : Inst) (w : Wit) (a b : Nat × Nat × Nat) :
    UpTo G (x.itemCalls G ++ y.itemCalls G) (y.item G = x.item G → V P H y w → V P H x w) ∧
    UpTo G [(.msg, [a.1, a.2.1, a.2.2]), (.msg, [b.1, b.2.1, b.2.2])]
      (G .msg [a.1, a.2.1, a.2.2] = G .msg [b.1, b.2.1, b.2.2] → a = b) :=
  ⟨upTo_iff.2 fun c e v => item_inj c e.symm ▸ v, upTo_iff.2 fun c e => by
    simpa [Prod.ext_iff] using c.1 _ (.head _) _ (.tail _ (.head _)) e⟩
/-- chains without mints are covered, and a mint alone is a chain with pool v -/
theorem mints (ch κ v) : (LiftedAnchors.Wd P H ch → MintedItems.Wd P H ch) ∧ MintedItems.Wd P H [[MintedItems.mint H κ 1 v]] ∧
    pool (WChain.pub [[MintedItems.mint H κ 1 v]]) = v :=
  ⟨fun ⟨⟨⟨_, _, c, d⟩, l⟩, n⟩ => ⟨⟨d, fun x m => .inr
      ⟨(c _ (mem_pub m)).1, (c _ (mem_pub m)).2.1, (c _ (mem_pub m)).2.2, l x m⟩⟩, n⟩,
    ⟨⟨.nil, List.forall_mem_singleton.2 (.inl ⟨κ, v, Nat.one_ne_zero, rfl⟩)⟩, List.pairwise_singleton ..⟩,
    by simp [pool, WChain.pub, forms, MintedItems.mint]⟩
include hP
/-- undo: after at most E blocks bs, the sets and anchors of the earlier state have
dates from y - 2 on, and are read from those of the longer chain and from bs (tree words aside) -/
theorem undo (ch bs : Chain) (h : bs.length ≤ P.E) (f ℓ : Nat) :
    (ch.length / P.E ≤ f + 1 → (ch ++ bs).length / P.E ≤ f + 2) ∧
    F P (ch ++ bs) f = F P ch f ++ F P (List.replicate ch.length [] ++ bs) f ∧
    (ℓ ≤ ch.length → anchor P H ((ch ++ bs).take ℓ) = anchor P H (ch.take ℓ)) := by
  refine ⟨fun a => ?_, ?_, fun a => by rw [List.take_append_of_le_length a]⟩
  · have := Nat.div_le_div_right (c := P.E) (show (ch ++ bs).length ≤ ch.length + P.E by simp [h])
    rw [Nat.add_div_right _ (by have := hP.L; omega)] at this; omega
  · have : forms (List.replicate ch.length ([] : List Form)) = [] := List.eq_nil_iff_forall_not_mem.2 fun x m => by
      obtain ⟨b, a, c⟩ := mem_forms.1 m; cases List.eq_of_mem_replicate (List.mem_of_getElem? a); cases c
    simp only [forms] at this
    simp only [F, shown, forms, List.zipIdx_append, List.flatMap_append, this, List.filter_append, List.map_append,
      List.length_replicate, List.flatMap_nil, List.nil_append]
theorem supply_mint (ch) (Ns : List (Full Nat)) :
    UpTo H (MintedItems.mintCalls ch ++ (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch)))) (MintedItems.SupplyForm P H ch Ns) := upTo_iff.2 <|
  lift (C := (MintedItems.SupplyForm P · ch Ns)) (fun _ i => MintedItems.supply_ok hP i ch Ns) fun _ a i => MintedItems.loc_supply (ag_append.1 a).1 hP i (ag_append.1 a).2
theorem no_burn_pair_mint (ch) (N N' : Full Nat) (f f') :
    UpTo H (MintedItems.mintCalls ch ++ (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f'])) (MintedItems.DistinctNullifiers P H ch N N' f f') := upTo_iff.2 <|
  lift (C := (MintedItems.DistinctNullifiers P · ch N N' f f')) (fun _ i => MintedItems.distinct_nullifiers hP i ch N N' f f') fun _ a i => MintedItems.loc_distinct_nullifiers (ag_append.1 a).1 (ag_append.1 a).2
theorem no_burn_single_mint (ch) (N : Full Nat) (f) : UpTo H (MintedItems.mintCalls ch ++ (callsV P H ch ++ N.calls H [f])) (MintedItems.NullifierNeedsSpend P H ch N f) := upTo_iff.2 <|
  lift (C := (MintedItems.NullifierNeedsSpend P · ch N f)) (fun _ i => MintedItems.nf_ok hP i ch N f) fun _ a i => MintedItems.loc_nullifier_needs_spend (ag_append.1 a).1 (ag_append.1 a).2
theorem no_preemption_mint (ch ℓ) (Y : WForm) : UpTo H (MintedItems.mintCalls ch ++ (callsV P H ch ++ Y.callsV P H)) (MintedItems.NoPreemption P H ch ℓ Y) := upTo_iff.2 <|
  lift (C := (MintedItems.NoPreemption P · ch ℓ Y)) (fun _ i => MintedItems.no_preemption hP i ch ℓ Y) fun _ a i => MintedItems.loc_no_preemption (ag_append.1 a).1 (ag_append.1 a).2
theorem approval_owner_weak (an) (Y : WForm) (runs : List (Run Nat)) (avk β N f f' j) :
    UpTo H (Y.calls P H ++ runs.flatMap (·.calls P H) ++ Own.calls H (N, avk, β) [f] ++
      (Y.v j).ins.flatMap (·.calls H [f'])) (RingOnly.ApprovalNeedsOwner P H S an Y runs avk β N f f' j) := upTo_iff.2 <|
  lift (C := (RingOnly.ApprovalNeedsOwner P · S an Y runs avk β N f f' j)) (fun _ i => RingOnly.approval_needs_owner hP i an Y runs avk β N f f' j) fun _ a _ => RingOnly.loc_approval_needs_owner a
theorem approval_run_weak (an) (Y : WForm) (R : Run Nat) :
    UpTo H (Y.callsV P H ++ R.calls P H) (RingOnly.ApprovalTruthObeys P H an Y R) := upTo_iff.2 <|
  lift (C := (RingOnly.ApprovalTruthObeys P · an Y R)) (fun _ i => RingOnly.approval_truth_obeys hP i an Y R) fun _ a _ => RingOnly.loc_approval_truth_obeys a
theorem approval_two_runs_weak (an) (Y : WForm) (R R' : Run Nat) :
    UpTo H (Y.callsV P H ++ R.calls P H ++ R'.calls P H) (RingOnly.ApprovalRunsDisjoint P H an Y R R') := upTo_iff.2 <|
  lift (C := (RingOnly.ApprovalRunsDisjoint P · an Y R R')) (fun _ i => RingOnly.approval_runs_disjoint hP i an Y R R') fun _ a _ => RingOnly.loc_approval_runs_disjoint a
theorem approval_all_runs_weak (an) (Y : WForm) (Rs : List (Run Nat)) :
    UpTo H (Y.callsV P H ++ Rs.flatMap (·.calls P H)) (RingOnly.ApprovalUncoveredNet P H an Y Rs) := upTo_iff.2 <|
  lift (C := (RingOnly.ApprovalUncoveredNet P · an Y Rs)) (fun _ i => RingOnly.approval_uncovered_net hP i an Y Rs) fun _ a _ => RingOnly.loc_approval_uncovered_net a
theorem approval_two_forms_weak (an an') (X Y : WForm) :
    UpTo H (X.callsV P H ++ Y.callsV P H) (RingOnly.ApprovalTxBinding P H an an' X Y) := upTo_iff.2 <|
  lift (C := (RingOnly.ApprovalTxBinding P · an an' X Y)) (fun _ i => RingOnly.approval_tx_binding hP i an an' X Y) fun _ a _ => RingOnly.loc_approval_tx_binding a
theorem birth_absence_lift (ch ℓ x w) : Clean H (callsV P H ch ++ (.pub, [x.id]) :: w.calls P H x) → LiftedAnchors.BirthEpochSpends P H ch ℓ x w :=
  lift (C := (LiftedAnchors.BirthEpochSpends P · ch ℓ x w)) (fun _ i => LiftedAnchors.birth_epoch_spends hP i ch ℓ x w) fun _ a _ => LiftedAnchors.loc_birth_epoch_spends a
theorem birth_absence_tri_lift (ch t) : Clean H (callsV P H ch ++ t.calls) → LiftedAnchors.BirthLeafMade P H ch t :=
  lift (C := (LiftedAnchors.BirthLeafMade P · ch t)) (fun _ i => LiftedAnchors.birth_leaf_made hP i ch t) fun _ a _ => LiftedAnchors.loc_birth_leaf_made a
theorem spend_window_lift (ch) : Clean H (callsV P H ch) → LiftedAnchors.SpendWindow P H ch :=
  lift (C := (LiftedAnchors.SpendWindow P · ch)) (fun _ i => LiftedAnchors.spend_window_form hP i ch) fun _ a _ => LiftedAnchors.loc_spend_window a
theorem supply_lift (ch) (Ns : List (Full Nat)) :
    UpTo H (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch))) (LiftedAnchors.SupplyForm P H ch Ns) := upTo_iff.2 <|
  lift (C := (LiftedAnchors.SupplyForm P · ch Ns)) (fun _ i => LiftedAnchors.supply_ok hP i ch Ns) fun _ a i => LiftedAnchors.loc_supply hP i a
theorem no_burn_pair_lift (ch) (N N' : Full Nat) (f f') :
    UpTo H (callsV P H ch ++ N.calls H [f] ++ N'.calls H [f']) (LiftedAnchors.DistinctNullifiers P H ch N N' f f') := upTo_iff.2 <|
  lift (C := (LiftedAnchors.DistinctNullifiers P · ch N N' f f')) (fun _ i => LiftedAnchors.distinct_nullifiers hP i ch N N' f f') fun _ a _ => LiftedAnchors.loc_distinct_nullifiers a
theorem no_burn_single_lift (ch) (N : Full Nat) (f) : UpTo H (callsV P H ch ++ N.calls H [f]) (LiftedAnchors.NullifierNeedsSpend P H ch N f) := upTo_iff.2 <|
  lift (C := (LiftedAnchors.NullifierNeedsSpend P · ch N f)) (fun _ i => LiftedAnchors.nf_ok hP i ch N f) fun _ a _ => LiftedAnchors.loc_nullifier_needs_spend a
theorem no_preemption_lift (ch ℓ) (Y : WForm) : UpTo H (callsV P H ch ++ Y.callsV P H) (LiftedAnchors.NoPreemption P H ch ℓ Y) := upTo_iff.2 <|
  lift (C := (LiftedAnchors.NoPreemption P · ch ℓ Y)) (fun _ i => LiftedAnchors.no_preemption hP i ch ℓ Y) fun _ a _ => LiftedAnchors.loc_no_preemption a
theorem owner_decides_lift (ch) (runs : List (Run Nat)) (os : List Own) (ℓ) (Y : WForm) :
    UpTo H (calls P H ch ++ runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H (epochs P ch)) ++ Y.callsV P H)
      (LiftedAnchors.OwnerDecides P H S ch runs os ℓ Y) := upTo_iff.2 <|
  lift (C := (LiftedAnchors.OwnerDecides P · S ch runs os ℓ Y)) (fun _ i => LiftedAnchors.owner_decides hP i ch runs os ℓ Y) fun _ a i => LiftedAnchors.loc_owner_decides hP i a
theorem foreign_theft_lift (ch) (runs : List (Run Nat)) (os : List Own) :
    UpTo H (calls P H ch ++ runs.flatMap (·.calls P H) ++ os.flatMap (·.calls H [])) (LiftedAnchors.ForeignTheftBound P H S ch runs os) :=
  upTo_iff.2 <| lift (C := (LiftedAnchors.ForeignTheftBound P · S ch runs os)) (fun _ i => LiftedAnchors.foreign_theft_bound hP i ch runs os) fun _ a _ => LiftedAnchors.loc_foreign_theft_bound hP a
theorem events_notes_lift (ch) (Ns : List (Full Nat)) :
    UpTo H (callsV P H ch ++ Ns.flatMap (·.calls H (epochs P ch))) (LiftedAnchors.PublicCoversApart P H ch Ns) := upTo_iff.2 <|
  lift (C := (LiftedAnchors.PublicCoversApart P · ch Ns)) (fun _ i => LiftedAnchors.public_covers_apart hP i ch Ns) fun _ a i => LiftedAnchors.loc_public_covers_apart hP i a
theorem events_nullifier_lift (ch) (N N' : Full Nat) (f f') :
    UpTo H (callsV P H ch ++ N.calls H [f, f'] ++ N'.calls H [f']) (LiftedAnchors.PublicNfUnlinked P H ch N N' f f') := upTo_iff.2 <|
  lift (C := (LiftedAnchors.PublicNfUnlinked P · ch N N' f f')) (fun _ i => LiftedAnchors.public_nf_unlinked hP i ch N N' f f') fun _ a _ => LiftedAnchors.loc_public_nf_unlinked a
theorem events_form_lift (ch ℓ) (Y : WForm) :
    UpTo H (callsV P H ch ++ Y.callsV P H ++ Y.ins.flatMap (·.calls H (epochs P ch))) (LiftedAnchors.PublicFreshUnmet P H ch ℓ Y) :=
  upTo_iff.2 <| lift (C := (LiftedAnchors.PublicFreshUnmet P · ch ℓ Y)) (fun _ i => LiftedAnchors.public_fresh_unmet hP i ch ℓ Y) fun _ a i => LiftedAnchors.loc_public_fresh_unmet hP i a
theorem events_owner_lift (ch) (runs : List (Run Nat)) (o : Own) (f) :
    UpTo H (calls P H ch ++ runs.flatMap (·.calls P H) ++ o.calls H [f]) (LiftedAnchors.PublicShowOwner P H S ch runs o f) :=
  upTo_iff.2 <| lift (C := (LiftedAnchors.PublicShowOwner P · S ch runs o f)) (fun _ i => LiftedAnchors.public_show_owner hP i ch runs o f) fun _ a _ => LiftedAnchors.loc_public_show_owner a
theorem events_runs_lift (ch) (R R' : Run Nat) :
    UpTo H (callsV P H ch ++ R.calls P H ++ R'.calls P H) (LiftedAnchors.PublicRunMatch P H ch R R') := upTo_iff.2 <|
  lift (C := (LiftedAnchors.PublicRunMatch P · ch R R')) (fun _ i => LiftedAnchors.public_run_match hP i ch R R') fun _ a i => LiftedAnchors.loc_public_run_match hP a i
end PrunedLedger.LedgerResults
