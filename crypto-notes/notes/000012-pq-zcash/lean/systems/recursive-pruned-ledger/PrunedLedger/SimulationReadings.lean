import PrunedLedger.ReleaseRecords
/-! Readings of the hiding game -/
namespace PrunedLedger.LedgerResults
open Hide M
variable {U : Nat} {P : Rows} {S : Setup}
/-- outside Eo honest evidence passes the mode of the row, so the records of Release that are not checked are true -/
theorem privacy_honest_evidence {T : Table} (hT : T.Ok) (hS : S.Correct) (ω) (G : Tokens)
    (r : Row) (a : Fin U) (q z) (ne : r.file ≠ .Eo) (m : Match P S T r q.ext) : let H := (envR (U := U) S ω).H; let J := jobOf S ω r ⟨a, q, z, id⟩
    J.Fit T H S → Files T H S G (released P S ω ⟨a, q, z, id⟩) (J.sigs T H S) :=
  fun k => job_eff ne m k ▸ k.sigs hT hS ne
/-- caches: with K = C 2^d' the age bound of the paired game always holds -/
theorem privacy_age_cached {ch ℓ} (h : Room P ch) (l : ℓ ≤ ch.length) (C b : Nat) : C * (ep P ℓ - b) ≤ C * 2 ^ P.d' :=
  Nat.mul_le_mul_left _ (by have := h.1; have : ep P ℓ ≤ ℓ - 1 - P.L := Nat.div_le_self ..; omega)
end PrunedLedger.LedgerResults
