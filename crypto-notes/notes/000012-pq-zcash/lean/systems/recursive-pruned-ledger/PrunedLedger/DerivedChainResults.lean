import PrunedLedger.HonestDerivedChains
import PrunedLedger.DerivedChainToy
import PrunedLedger.ChainSupply
/-! Events on public words, for the derivations of StepDerivations.lean. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
/-- passes; refused: a service fact bound to another key, one place twice, no lift -/
theorem derived_example : open ToyDerivedChain in ToyDerivedChain.T.Ok ∧ (d 7 2 0 [up]).Ok ToyDerivedChain.T ToySizeRuns.H ToySizeRuns.S ToyDerivedChain.G 1 ∧
    ¬ (d 8 2 0 [up]).Ok ToyDerivedChain.T ToySizeRuns.H ToySizeRuns.S ToyDerivedChain.G 1 ∧ ¬ (d 7 2 2 [up]).Ok ToyDerivedChain.T ToySizeRuns.H ToySizeRuns.S ToyDerivedChain.G 1 ∧
    ¬ (d 7 2 0 []).Ok ToyDerivedChain.T ToySizeRuns.H ToySizeRuns.S ToyDerivedChain.G 1 := ⟨ToyDerivedChain.T_ok, ToyDerivedChain.good⟩
include hT
theorem derived_covers_apart (d : DChain) (Ns : List (Full Nat)) :
    UpTo H (d.all T H dc ++ Ns.flatMap (·.calls H (epochs T.P (d.wit T H)))) (d.Ok T H S G dc → Covers T.P H d.ch Ns ∧
      ((forms d.ch).flatMap fun x => x.2.shows ++ [x.2.cms]).Nodup ∧ Apart H d.ch) := upTo_iff.2 fun C k =>
  d.wit_pub (T := T) (H := H) ▸ upTo_iff.1 (supply_covers_apart hT H _ Ns) (C.mono (by intro; simp [DChain.all]; tauto))
    (d.wd hT C k (by intro; simp [DChain.all]; tauto))
theorem derived_nf_once (d : DChain) (N N' : Full Nat) (f f') :
    UpTo H (d.all T H dc ++ N.calls H [f, f'] ++ N'.calls H [f']) (d.Ok T H S G dc →
      ((shown T.P d.ch).Pairwise fun a b => ¬ ((a.tg.1 = N.nf H f ∨ a.tg.2 = N.nf H f) ∧
        (b.tg.1 = N.nf H f' ∨ b.tg.2 = N.nf H f'))) ∧ (Leaf d.ch (N.cm H) → Leaf d.ch (N'.cm H) → N.cm H ≠ N'.cm H →
          N.ψ ≠ N'.ψ ∧ N.nf H f ≠ N'.nf H f')) := upTo_iff.2 fun C k =>
  d.wit_pub (T := T) (H := H) ▸ upTo_iff.1 (supply_tags_distinct hT H _ N N' f f') (C.mono (by intro; simp [DChain.all]; tauto))
    (d.wd hT C k (by intro; simp [DChain.all]; tauto))
theorem derived_no_meet (d : DChain) (r ℓ) (Y : WForm) : UpTo H (d.all T H dc ++ formCalls T H (T.par r) d.ch Y ++
    Y.ins.flatMap (·.calls H (epochs T.P (d.wit T H)))) (d.Ok T H S G dc → M.AtAnchor T H r (d.wit T H) ℓ Y →
      (∀ N ∈ Y.ins, Credited T.P H d.ch N) → Unused d.ch Y.eff.id → ∀ x ∈ forms d.ch, ¬ Meets x.2 Y.toForm) :=
  upTo_iff.2 fun C k => d.wit_pub (T := T) (H := H) ▸ upTo_iff.1 (supply_fresh_form hT H r _ ℓ Y)
    (C.mono (by intro; simp [DChain.all, d.wit_pub]; tauto)) (d.wd hT C k (by intro; simp [DChain.all]; tauto))
/-- for a safe account on a derived chain -/
theorem derived_safe_account (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (d : DChain) (runs : List Press) (lost) (o : OwnNamed) (f) :
    UpTo H (d.all T H dc ++ runs.flatMap (·.calls T H) ++ [o].flatMap (·.calls H [f]))
      (d.Honest T H S G dc runs [o] → ∀ x ∈ forms d.ch, o.1.nf H f ∈ x.2.shows →
        d.Fine T H S G dc runs lost o.2.1 x.1 → ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
        R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf d.ch (o.1.cm H) → v = o.1.v)) :=
  upTo_iff.2 fun C h x m w g => by
    obtain ⟨ev, a, b, s⟩ := d.honest hT (C.mono (by intro; simp [DChain.all]; tauto)) h [f]
    have n := d.n_ne h.1 m w
    rw [← d.wit_pub (T := T) (H := H)] at m ⊢
    obtain ⟨y, q, rfl⟩ := of_mem_pub m
    exact lift (C := (M.NfListed T · S G _ ev runs lost o f)) (fun _ i => M.nf_listed hT hl i)
      (fun _ g _ => M.loc_nf_listed hT g) (C.mono s) a y q w (b lost o y q n g)
end PrunedLedger.LedgerResults
