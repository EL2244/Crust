import SeedRecovery.PaddedTrips
import SeedRecovery.SeveralVersions
/-! A wallet that keeps several versions: one class store a version, one record log. Also sync_reaches_cut: no alarm on the leaf chain with cut and padded trips. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.SeedWallet
open List Ver LedgerRules.Safe LedgerRules.Safe.SeedWalletLaws Fam Rdr
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {au vr : W} {Xs : List (Ver W)}
theorem runM_trips {K a} {keep : Ver W × Rw W → Bool} : ∀ {l : List (Ver W × Rw W)} {s}, (∀ X ∈ Xs, X.Keys K a s) →
    (∀ y ∈ l, y.1 ∈ Xs ∧ a ≤ y.2.t ∧ (∀ c ∈ y.1.fat o P au vr y.2, ∀ k, c.ch = some k → k ∈ K) ∧
      (y.1.dOk o vr y.2 = true ∨ (∃ k ∈ K, y.1.nOk o k y.2 = true) ∨ y.1.oOk o vr y.2 = true → keep y = true)) → runM o P Hs au vr s (l.filter keep) = runM o P Hs au vr s l
  | [], _, _, _ => rfl
  | y :: l, s, h, g => by
    obtain ⟨a1, a2, a3, a4⟩ := g y (.head _)
    have := runM_trips (l := l) (s := s ++ y.1.evs o P Hs au vr s y.2) (fun X mx c k m e t => (mem_append.1 m).elim (h X mx c k · e t) fun m => by
      rcases cr_evs.1 m with m | m | m
      · exact a3 c m k e
      · obtain ⟨z, u, _, _, _, rfl⟩ := thin_mem.1 m; cases e; exact (h _ a1).listed a2 u
      · rw [(fee_mem m.2).1] at e; cases e) fun x m => g x (.tail _ m)
    rw [filter_cons]; split; exact this
    next n =>
    refine Eq.trans ?_ this; rw [miss_adds_nothing (Bool.eq_false_iff.2 fun q => n (a4 ?_)), append_nil]
    simp only [hit, Bool.or_eq_true, any_eq_true, or_assoc] at q
    exact q.imp_right (.imp_left fun ⟨z, c, d⟩ => ⟨_, (h _ a1).listed a2 c, d⟩)
/-- One unit. Each version has its reader I X (same unit, same feed f under a root of the chain) and store s X; all needs under the common keys K are held.
    Then the rows held are a filter of the unit's rows, and replaying them extends the log as all rows do. -/
theorem unitM {κ φ α} [DecidableEq κ] {I : Ver W → Rdr W κ φ α} {cut : Ver W → Nat → Rw W → κ} {ch rt okF okA} {s : Ver W → Cache W κ} {u k R f n K log}
    (h : ∀ X ∈ Xs, (I X).u = u ∧ (I X).Index o X vr ch rt (cut X) okF okA ∧ (I X).Inv o P Hs X au vr ch rt (cut X) (s X) ∧ (I X).test k R f = true ∧ (I X).root f = rt n ∧
      X.Keys K (k * u) log ∧ (∀ c ∈ (I X).list f, (I X).need K f c = true → (I X).has (s X).held (f, k) c = true) ∧
      ∀ ρ ∈ (I X).live (s X).held (f, k), ∀ c ∈ X.fat o P au vr ρ, ∀ x, c.ch = some x → x ∈ K) (ok : okF f) :
    let U := (rowsM o Xs ch).filter fun y => k * u ≤ y.2.t && y.2.t < (k + 1) * u
    (∀ X ∈ Xs, ∀ ρ ∈ (I X).live (s X).held (f, k), (X, ρ) ∈ U) ∧
    runM o P Hs au vr log (U.filter fun y => ((I y.1).live (s y.1).held (f, k)).contains y.2) = runM o P Hs au vr log U := by
  refine ⟨fun X mx ρ m => ?_, runM_trips (fun X m => (h X m).2.2.2.2.2.1) fun y m => ?_⟩
  · obtain ⟨rfl, J, v, _, r, _⟩ := h X mx; obtain ⟨a, b⟩ := mem_unit.1 ((v.live J (y := (f, k)) r).1 m).1
    obtain ⟨B, x, a⟩ := mem_flatMap.1 a; obtain ⟨y, z, a⟩ := mem_flatMap.1 a
    exact mem_filter.2 ⟨mem_flatMap.2 ⟨B, x, mem_flatMap.2 ⟨y, z, mem_flatMap.2 ⟨X, mx, mem_map_of_mem a⟩⟩⟩, by simpa using b⟩
  obtain ⟨m1, b⟩ := mem_filter.1 m; obtain ⟨mx, m2⟩ := mem_rowsM m1
  obtain ⟨rfl, J, v, t, r, _, nd, g⟩ := h _ mx
  have w := mem_unit.2 ⟨Safe.SeedWalletLaws.mem_rows.2 m2, (by simpa using b : k * (I y.1).u ≤ y.2.t ∧ y.2.t < (k + 1) * (I y.1).u)⟩
  have T := (J.test _ _ _ _ ok t r).2.2
  have hv := fun q => (v.live J (y := (f, k)) r).2 ⟨w, nd _ (T.list.symm.subset (mem_map_of_mem w)) q⟩
  refine ⟨mx, (mem_unit.1 w).2.1, fun c m => g _ (hv (by simp [Rdr.need, (T.pass _ w).1 (fat_mem m).1])) c m, fun q => contains_iff_mem.2 (hv ?_)⟩
  simp only [Rdr.need, Bool.or_eq_true, any_eq_true]
  exact q.elim (fun q => .inl (.inl ((T.pass _ w).1 q))) (·.elim (fun ⟨x, a, q⟩ => .inr ⟨x, a, (T.pass _ w).2.2 x q⟩) fun q => .inl (.inr ((T.pass _ w).2.1 q)))
/-- trips of at most m + 1 classes, the needs by d first -/
def pickN {κ φ α} [DecidableEq κ] (I : Rdr W κ φ α) (fs : List φ) (sel : Cache W κ → φ → κ → Bool) (m : Nat) (s : Cache W κ) : List (Nat × κ) :=
  (if I.plan s fs I.pd ≠ [] then I.plan s fs I.pd else if I.plan s fs (sel s) ≠ [] then I.plan s fs (sel s) else I.plan s fs fun _ _ => true).take (m + 1)
theorem pickN_ok {κ φ α} [DecidableEq κ] {I : Rdr W κ φ α} {fs sel m s} (h : I.plan s fs (fun _ _ => true) ≠ []) :
    pickN I fs sel m s ≠ [] ∧ (pickN I fs sel m s).Nodup ∧ pickN I fs sel m s ⊆ I.plan s fs fun _ _ => true := by
  have g : ∀ p, I.plan s fs p ≠ [] → (I.plan s fs p).take (m + 1) ≠ [] ∧ ((I.plan s fs p).take (m + 1)).Nodup ∧ (I.plan s fs p).take (m + 1) ⊆ I.plan s fs fun _ _ => true :=
    fun p n => ⟨by simpa, (nodup_dedup _).sublist (take_sublist ..), fun _ x => let ⟨f, a, b, _, c⟩ := mem_plan.1 (mem_of_mem_take x); mem_plan.2 ⟨f, a, b, rfl, c⟩⟩
  unfold pickN; split; exact g _ ‹_›; split; exact g _ ‹_›; exact g _ h
/-- No alarm on the leaf chain, trips cut at m + 1 classes, any pads off the classes asked or held -/
theorem sync_reaches_cut {X : Ver W} {Z D} {F : Fam o P Hs} {Sg lv vs ZB M u ix ln bk fl lg k0 R0 s lst n sel m} {pad : Cache W (Cut W) → List (Nat × Rw W)} (c : Cx o P D)
    (I : IXAll D F Sg lv vs ZB M u ix ln bk) (L : Bits.Law o X Z) (C : ∀ t, (F.at' t).C = X.C) (ls : Lists o X Z D (chOf ZB) u ix fl lg) :
    let R := leaf o P X Z vr u; let fs := (range' s.k n).map (mkFd o P F.at' u ln bk lv lst); let an := mkAns o X F.at' u bk; let ct := cutG o X Z fl lg
    X.Rec o P Hs au vr ((chOf ZB).take (k0 * u)) = [] → R.Reach o P Hs X au vr (fdC o · ⊆ D) (fun _ a => ansC o a ⊆ D) k0 R0 s →
    (∀ t, (F.at' t).vt.on = false) → s.R = rtOf o P lv (s.k * u) → (s.k + n) * u ≤ bk.length → (∀ j < s.k + n, s.k ≤ j → ix ((j + 1) * u - 1) = ixOf o (lst j)) →
    (∀ j < s.k + n, s.k ≤ j → fdC o (mkFd o P F.at' u ln bk lv lst j) ⊆ D) → (∀ ρ ∈ X.rows o (chOf ZB), ansC o (an ρ) ⊆ D) →
    (∀ t, (pad t).Nodup ∧ ∀ p ∈ pad t, ∃ f, fs[p.1]? = some f ∧ p.2 ∈ R.unit o X (chOf ZB) (s.k + p.1) ∧ (p.1, ct (s.k + p.1) p.2) ∉ pickN R fs sel m t ∧
      R.has t.held (f, s.k + p.1) (ct (s.k + p.1) p.2) = false) → ∃ N s', R.loop o P Hs X au vr fs (fun q => (R.cls o X (chOf ZB) ct s.k q).map an) (pickN R fs sel m)
        (fun t => (pad t).map fun p => (p.1, ct (s.k + p.1) p.2, an p.2)) N s = some s' ∧ s'.k = s.k + n ∧ s'.log = X.Rec o P Hs au vr ((chOf ZB).take ((s.k + n) * u)) := by
  intro R fs an ct q r nv on le e cf ca hp
  have J := leaf_index c I L C ls (vr := vr)
  obtain ⟨s', a, b, d⟩ := Srv.loop J (leaf_srv c I C nv le e cf ca) (fun t h => let ⟨x, y, z⟩ := pickN_ok (sel := sel) (m := m) h; ⟨x, y, z, hp t⟩) _ s rfl on (r.inv' J q) (Nat.lt_succ_self _)
  rw [length_map, length_range'] at b; exact ⟨_, s', a, b, b ▸ d ⟨_, rfl⟩⟩
end LedgerRules.ChainCircuits.SeedWallet
#print axioms LedgerRules.ChainCircuits.SeedWallet.unitM
#print axioms LedgerRules.ChainCircuits.SeedWallet.sync_reaches_cut
