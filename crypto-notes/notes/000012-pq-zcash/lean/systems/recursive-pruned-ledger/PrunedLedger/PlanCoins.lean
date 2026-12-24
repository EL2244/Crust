import PrunedLedger.ChainSupply
import PrunedLedger.AuthorityLocality
import Ledger.WeakerPremiseClaims
/-! Presses as runs, coins of plans, enrolling again -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
/-- a run that passes the press form of the two checks passes them in run form, so approval_two_runs_weak and approval_all_runs_weak apply under its row -/
theorem authority_press_to_run (R : Press) (k : R.Ok T H) : R.toRun.Ok (T.parOf R.eff) H :=
  have d := k.2.2.2.1
  ⟨k.2.2.1, fun _ => d.2.2.2.2.2.le, fun n => by have := d.2.2.2.2.1; simp_all, fun _ => d.2.2.2.2.2.le⟩
/-- coins drawn by H_co meet the premise that the coins differ -/
theorem spend_coins_distinct (K : Keys Nat) (q : Req Nat) (z r n) : UpTo H ((List.range n).map fun i => (.co, coinArgs K q z r i))
    (∀ i < n, ∀ i' < n, PrunedLedger.coin H K q z r i = PrunedLedger.coin H K q z r i' → i = i') := upTo_iff.2 fun c i a i' b e => by
  have := c.1 _ (List.mem_map_of_mem (List.mem_range.2 a)) _ (List.mem_map_of_mem (List.mem_range.2 b)) e
  simp [coinArgs] at this; omega
/-- enrolment: the vk rise and lz opens (the tag lz hashes the transparent keys ks) -/
def EnrolsSorted (T : Table) (seed : Nat) (A : Shared) (ks : List Nat) (π : Nat) : Prop := Enrols T H S seed A π ∧
  (A.pairs.map (·.1)).Pairwise (· < ·) ∧ A.lz = if ks = [] then 0 else H .lz ks
/-- enrolling again: the enrolment still holds in T' if each row of T' has a row of T whose largest threshold is no larger -/
theorem spend_enrol_mono {T' : Table} (seed A ks π) (up : ∀ r' ∈ T'.rows, ∃ r ∈ T.rows, r.tmax ≤ r'.tmax)
    (e : EnrolsSorted H S T seed A ks π) : EnrolsSorted H S T' seed A ks π :=
  let ⟨⟨a, b, c, d, f, g⟩, k⟩ := e; ⟨⟨a, b, c, d, fun r' m => let ⟨r, m, l⟩ := up r' m; (f r m).trans l, g⟩, k⟩
end PrunedLedger.LedgerResults
