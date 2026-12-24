import Ledger.BirthAndAbsence
/-! Earlier birth of a spent note needs only the breaks of row 2. -/
namespace PrunedLedger.LedgerResults
variable {P : Params} (hP : P.Ok) (H : Hash Nat) (S : Scheme Nat)
include hP
theorem row_earlier_birth (ch) : CleanOn 2 H (callsV P H ch) → WitV P H ch →
    ∀ x ∈ forms ch, ∀ N ∈ x.2.ins, ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H :=
  liftR (C := fun H => WitV P H ch → ∀ x ∈ forms ch, ∀ N ∈ x.2.ins, ∃ y ∈ forms ch, y.1 < x.1 ∧ N.tri H ∈ y.2.makes H)
    (fun _ i => earlier hP i) fun _ a c w x hx N hN =>
      have f := chain_loc a
      let ⟨y, hy, l, m⟩ := c (f.witV.2 w) x hx N hN
      ⟨y, hy, l, by rwa [(f.f y hy).makes, ((f.f x hx).ins N hN).tri] at m⟩
end PrunedLedger.LedgerResults
