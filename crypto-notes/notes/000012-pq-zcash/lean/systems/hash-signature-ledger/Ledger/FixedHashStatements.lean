import Ledger.RcmFirstPlay
import Ledger.PairedMoveRules
import Ledger.AnyAddressWalk
import Ledger.NoOpeningStop
namespace PrunedLedger.LedgerResults
open Hide KeyedHops
variable {P : Params} {S : Scheme Nat} {U N : Nat}
/-- The key table is met: with fresh z and early openings, the first game keeps the discipline Good. -/
theorem fixed_hash_keys (hP : P.Ok) (H : Hash Nat) (A : Adv2 U) (s) (e : A.Keeps Past.Admitted s ⟨[], [], [], false⟩) :
    (gameOne H (play' P S (A.side P s)) .init [] []).Disc [] [] [] :=
  db_disc H _ fun _ F => UnstoppedGame.early_db hP _ (side_keeps A _ _ e) F
/-- **fixed_hash_bound.** H is any fixed function; seeds and z are uniform below N. ε bounds the PRF advantage of the
reductions Pg.red, ε' the success of the finders G1.find, η the probability of stop in the second game. Key (j, i) is the
i-th term of kind j that is met; used marks those that some run calls or tests, at most 12 (Z + 1). -/
theorem fixed_hash_bound (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash Nat) (A : Adv2 U) {Q Z n : Nat}
    {ε ε' η : ℚ} (used : Nm Z → Bool) (e : ∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩)
    (ct : ∀ s K, (gameG P S H Z (A.side P s)).Count K Q Z n)
    (prf : ∀ s b K T, K :: T <:+ keyList Z →
      if used K then redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z (A.side P s)).pg b) ≤ ε
      else (((gameG P S H Z (A.side P s)).pg b).q H keyPos T K).NoUse)
    (ow : ∀ s, ∀ j < Z, avg N (fun y => (gameG P S H Z (A.side P s)).find H N y (some j)) ≤ ε')
    (st : ∀ s, (gameG P S H Z (A.side P s)).stops N ≤ η) :
    |realFixed P S N H (tbl Z).atom (A.side P false) - realFixed P S N H (tbl Z).atom (A.side P true)| ≤
      2 * ((keyList Z).countP used * (ε + Q / N) + Z * ε' + n / N + η) :=
  fixed_hash_once hP hS hN H A used (fun s => fixed_hash_keys hP H A s (e s)) ct prf ow st
/-- The explicit constant; the second game does not stop. Z bounds terms, draws and used keys, and n is 2QZ. -/
theorem fixed_hash_full (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash Nat) (A : Adv2 U) {Q Z : Nat}
    {ε ε' : ℚ} (h0 : 0 ≤ ε) (used : Nm Z → Bool) (hu : (keyList Z).countP used ≤ Z)
    (e : ∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩)
    (cap : ∀ s, (gameOne H (play' P S (A.side P s)) .init [] []).Cap Z [])
    (ct : ∀ s K, (gameG P S H Z (A.side P s)).Count K Q Z (2 * Q * Z))
    (prf : ∀ s b K T, K :: T <:+ keyList Z →
      if used K then redAdv N H keyPos T K (vacant K.1) ((gameG P S H Z (A.side P s)).pg b) ≤ ε
      else (((gameG P S H Z (A.side P s)).pg b).q H keyPos T K).NoUse)
    (ow : ∀ s, ∀ j < Z, avg N (fun y => (gameG P S H Z (A.side P s)).find H N y (some j)) ≤ ε') :
    |realFixed P S N H (tbl Z).atom (A.side P false) - realFixed P S N H (tbl Z).atom (A.side P true)| ≤
      2 * Z * (ε + ε' + 3 * Q / N) := by
  have := fixed_hash_bound (η := 0) hP hS hN H A used e ct prf ow fun s =>
    ((gameG_stops _).trans (no_stop hP hN H _ (side_keeps A _ _ (e s)) (cap s))).le
  have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℚ).2 hu) (show 0 ≤ ε + Q / N by positivity)
  have b : (2 * Z * (ε + ε' + 3 * Q / N) : ℚ) = 2 * (Z * (ε + Q / N) + Z * ε' + (2 * Q * Z : Nat) / N + 0) := by
    push_cast; ring
  linarith
/-- The reduction at a key of kind j asks only the tags that the table gives to j. -/
theorem fixed_hash_tags (hP : P.Ok) (H : Hash Nat) (A : Adv2 U) (s b) (e : A.Keeps Past.Admitted s ⟨[], [], [], false⟩) {Z K T}
    (tn : K :: T <:+ keyList Z) (ρ) :
    (((gameG P S H Z (A.side P s)).pg b).red H keyPos T K ρ (vacant K.1)).Only (·.1 ∈ tagsOf K.1) :=
  gameG_only _ (fixed_hash_keys hP H A s e) tn ρ
theorem fixed_hash_run : (∀ s, pairsCredit.Keeps Past.Admitted s ⟨[], [], [], false⟩) ∧
    ∀ s, gameR ToySizeRuns.P ToySizeRuns.S (envR ToySizeRuns.S fun | .atom i => 1000 + i | .call t a => ToySizeRuns.H t a)
      (pairsCredit.side ToySizeRuns.P s) ⟨[], [], []⟩ ⟨[], []⟩ = true := ⟨pairsCredit_keeps, pairsCredit_run⟩
end PrunedLedger.LedgerResults
