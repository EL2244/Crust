import Ledger.AdaptiveGame
namespace PrunedLedger.LedgerResults
variable {P : Params} (H : Hash Nat) (S : Scheme Nat)
open Forge in
/-- The table of games, joined: with uniform seeds, devices and corruptions, a row is won without a break
with probability at most U(ε1 + ε2). -/
theorem game_win_chance (hP : P.Ok) (hS : S.Correct) {U n : Nat} [NeZero n] (A : (Fin U → Nat × Nat) → AdvG U)
    {ε1 ε2 : ℚ} (h1 : ∀ i, advEuf P H S (fun k => (A k).form.names H S (fun a => (k a).1) []) n i ≤ ε1)
    (h2 : ∀ i, advPrf P H S (fun k => (A k).form.names H S (fun a => (k a).1) []) n i ≤ ε2) :
    (pr fun sk : Fin U → Fin n => winsG P H S sk (A fun a => hostKeys H S (sk a)) [] []) ≤ U * (ε1 + ε2) := by
  refine le_trans (Finset.expect_le_expect fun sk _ => ?_) (forgeryY_bound P H S (fun k => (A k).form) h1 h2)
  split
  · exact (if_pos (form_win P H S hP hS sk _ [] [] ‹_›)).ge
  · split <;> simp
/-- the age-cap statement for any memo -/
theorem spendable_age_memo (hP : P.Ok) (hS : S.Correct) (sk k N pk z memo) (ch : WChain) :
    let K := keys H S sk; let r := sigKey H sk; let q := sweep P k N pk ch.length
    UpTo H (callsV P H ch ++ planCalls P H K q z memo (psig P H S K r q z memo) ch.pub ch.length 0)
      (SweepAcceptedMemo P H S K r k N pk z memo ch) := upTo_iff.2 <|
  lift (C := (SweepAcceptedMemo P · S _ _ k N pk z memo ch)) (fun _ i => sweep_accepted_memo hP i hS (by rfl) k N pk z memo ch)
    fun _ a _ => loc_sweep_accepted_memo hP a
/-- On one form: a shown nullifier of a named note has a run of its owner, on the form's effects, that lists the note up to its value. -/
theorem events_owner_form (hP : P.Ok) (an) (Y : WForm) (runs : List (Run Nat)) (o : Own) (f) :
    UpTo H (Y.calls P H ++ runs.flatMap (·.calls P H) ++ o.calls H [f]) (Ring P H an Y → Y.WitS P H S →
      (∀ R ∈ runs, R.Ok P H) → o.1.Of H o.2.1 o.2.2 → NoForgery H S runs o.2.1 Y → o.1.nf H f ∈ Y.shows →
      ∃ R ∈ runs, R.avk = o.2.1 ∧ R.eff = Y.eff ∧ ∃ v, R.Lists { o.1.note H with v := v }) :=
  upTo_iff.2 (one_form hP)
/-- For any hash: a spend lies at most K + 1 epochs after the birth that it opens. -/
theorem spend_window (h an j : Nat) (Y : WForm) (n2 : N2 P h Y.toForm) (v : V P H (Y.inst P an j) (Y.v j)) :
    ∀ s ∈ (Y.v j).spends, h / P.E ≤ s.2.birth P + P.K + 1 := by
  intro s hs
  obtain ⟨a, b⟩ := v.2.2.2.2.2.2.2
  have c := (List.subperm_of_subset (l₂ := s.2.reads.map fun r => index P r.π)
    (List.nodup_range' (s := s.2.birth P) (n := Y.e - s.2.birth P)) fun f m => by
      rw [List.mem_range'_1] at m
      obtain ⟨r, x, y⟩ := a s hs f (show f < Y.e by omega) m.1
      exact List.mem_map.2 ⟨r, x, y.1⟩).length_le
  have d := le_sum' (List.mem_map_of_mem (f := (·.reads.length)) (List.of_mem_zip hs).2)
  have := n2.2.1
  simp only [List.length_range', List.length_map] at c
  omega
end PrunedLedger.LedgerResults
