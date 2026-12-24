import PrunedLedger.HandlesWithoutJobs
import PrunedLedger.HidingBound
namespace PrunedLedger.LedgerResults
open Hide M
/-- privacy_handles for one side: any chains, Corrupt, view, cache, repeated nullifiers; no job, request, Steal; a fresh z -/
theorem privacy_free_side {U N Q Z : Nat} {P : Rows} {T : Table} {S : Setup} (S' dc) (hP : P.Ok) (hS : S.Correct) (hT : T.Ok)
    (hN : 0 < N) (A : Adv1 U) (f : A.Free []) : let G := A.run P T S' dc .init
    Bounded N Q Z (ideal (play P S G) .init) (fun _ => none) → Counted N Q (ideal (play P S G) .init) (fun _ => none) →
    ∃ s₀, ∀ s, s₀ ⊆ s → Ex N s (fun ω => if gameR P S (envR S ω) G ⟨[], [], []⟩ ⟨[], [], []⟩ then 1 else 0) ≤ 2 * Q * Z / N :=
  fun b c => ⟨_, fun s hs => pr_real hP hS hN _ s hs ▸ (safe_side hN _ b c (One.safe hP hT A f)).2⟩
end PrunedLedger.LedgerResults
