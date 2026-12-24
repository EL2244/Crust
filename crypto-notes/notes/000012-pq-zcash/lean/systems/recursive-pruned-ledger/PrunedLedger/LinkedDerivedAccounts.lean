import PrunedLedger.TokenHonestChains
/-! Safe accounts on derived chains. -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat) (d : DChain)
include hT
theorem owners_derived_chain (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) (d : DChain) (runs : List Press) (lost) (o : OwnNamed) (f) :
    UpTo H (d.all T H dc ++ runs.flatMap (·.calls T H) ++ [o].flatMap (·.calls H [f]))
      (d.Honest T H S G dc runs [o] → ∀ x ∈ forms d.ch, o.1.nf H f ∈ x.2.shows →
        d.Fine T H S G dc runs lost o.2.1 x.1 → ∃ R ∈ runs, R.avk = o.2.1.avk H ∧
        R.eff = x.2.eff ∧ ∃ v, R.Lists { o.1.note H with v := v } ∧ (Leaf d.ch (o.1.cm H) → v = o.1.v)) :=
  upTo_iff.2 fun C h x m w g => by
    obtain ⟨ev, a, b, s⟩ := d.honest hT (C.mono (by intro; simp [DChain.all]; tauto)) h [f]
    have n := d.n_ne h.1 m w
    rw [← d.wit_pub (T := T) (H := H)] at m ⊢
    obtain ⟨y, q, rfl⟩ := of_mem_pub m
    exact lift (C := (LinkedOwners.NfListed T · S G _ ev runs lost o f)) (fun _ i => LinkedOwners.nf_listed hT hl i)
      (fun _ g _ => LinkedOwners.loc_nf_listed hT g) (C.mono s) a y q w (b lost o y q n g)
end PrunedLedger.LedgerResults
