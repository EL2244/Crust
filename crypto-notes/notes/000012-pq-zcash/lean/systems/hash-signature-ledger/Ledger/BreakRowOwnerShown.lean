import Ledger.ApprovalRow
/-! The owner's run behind a shown nullifier needs only the breaks of row 7. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
theorem row_owner_shown {an} {Y : WForm} {runs : List (Run Nat)} {o : Own} {f} :
    CleanOn 7 H (Y.calls P H ++ runs.flatMap (·.calls P H) ++ o.calls H [f]) → Ring P H an Y → Y.WitS P H S → (∀ R ∈ runs, R.Ok P H) → o.1.Of H o.2.1 o.2.2 → NoForgery H S runs o.2.1 Y →
      o.1.nf H f ∈ Y.shows → ∃ R ∈ runs, R.avk = o.2.1 ∧ R.eff = Y.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } :=
  liftR (C := fun H => Ring P H an Y → Y.WitS P H S → (∀ R ∈ runs, R.Ok P H) → o.1.Of H o.2.1 o.2.2 → NoForgery H S runs o.2.1 Y →
      o.1.nf H f ∈ Y.shows → ∃ R ∈ runs, R.avk = o.2.1 ∧ R.eff = Y.eff ∧ ∃ v, R.Lists { o.1.note H with v := v })
    (fun _ i rY sY ok of nf m => by
      obtain ⟨N', m', e⟩ := PairsOk.nf i (rY.pairs hP) m
      obtain ⟨e1, e2, e3, e4⟩ := (Full.mk_inj i).1 e
      have pk := (Full.pk_inj i).2 ⟨e2.symm, e1.symm⟩
      obtain ⟨R, hR, a, t, -, l⟩ := listed hP i rY sY ok nf of m' pk
      exact ⟨R, hR, a, t.1, N'.v, by simpa only [Full.note, pk, e3, e4] using l⟩)
    fun _ g c rY sY ok of nf m => by
      simp only [WForm.calls, ag_append] at g
      obtain ⟨⟨⟨xv, xs⟩, rs⟩, lo⟩ := g
      have fX := WForm.locV xv
      have r := fun R hR => Run.loc (ag_flat.1 rs R hR)
      have ls := WForm.locS (P := P) (S := S) fX.tx xs
      have lo := Own.loc lo
      exact lo.2.note ▸ c ((fX.ring _).2 rY) (ls.1.2 sY) (fun R hR => (r R hR).ok.2 (ok R hR)) (lo.1.2 of)
        ((ls.2 _ _ r).2 nf) (lo.2.nf f (by simp) ▸ m)
end PrunedLedger.LedgerResults
