import InBandCounted.Figures
/-! The hypotheses of the figures are met at full size -/
namespace PrivacyGame
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
/-- the design's epoch and limits; info is transparent inputs, outputs, which must give v; a flat minimum fee of 20,000 units, about the bytes of a signed deposit
with two actions and a memo; the screen refuses texts from 1000 -/
def Logged.fullSize : Logged.Par := { Logged.Run.P with
  E := 2 ^ 15, g := 512, A := 4096, M := 21 * 10 ^ 14, lmax := fun _ => 2 ^ 56 - 1, typ := (· < 513 * 2 ^ 15), low := fun _ _ _ => 20000
  form := fun N v i _ => N ≤ 4095 ∧ v = (i.getD 1 0 : ℤ) - i.getD 0 0, node := fun _ b => ∀ Y ∈ b, 20000 ≤ Y.f ∧ Y.v = (Y.info.getD 1 0 : ℤ) - Y.info.getD 0 0 }
theorem Logged.fullSize_plain : Logged.fullSize.Plain := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun r _ h => by simp [Logged.fullSize] at h ⊢; omega⟩
open Recursive Recursive.Run in
/-- a sealed note lands and its payee spends it | another payer spends its rest -/
def Recursive.spend : Scr Unit := do
  let a ← addr 1 0
  block [(← sent (pay 1 (side 0 1 [.sealed (.inl a) 7] (-12) 77 [1]) (side 2 1 [.sealed (.inl a) 5] (-12) 77 [2]) 0 1 (bij []))).1] [(1, 1)]
  block [(← sent (pay 2 (side 1 0 [.inp (.slot 1 0)]) (side 2 0 [.inp (.rest 1)]) 1 1 (bij []))).1] [(2, 1)]
theorem Recursive.spend_run : ∀ b, play fullSize.E fullSize.M (Recursive.padded fullSize ToySizeRuns.S Recursive.Run.R) (Recursive.XW fullSize) Recursive.Run.ω b
    (cut (Recursive.Wc (2 ^ 12)) (Recursive.WqW fullSize (2 ^ 12)) Recursive.spend.adv (2 ^ 64) (2 ^ 30)) := by decide +kernel
open Logged Logged.Run in
def Logged.spend : Scr Unit := do
  let a ← addr 1 0
  block [(← sent (pay 1 { side 0 [.sealed (.inl a) 70000] (-120000) 1 [1] with info := [120000] }
    { side 2 [.sealed (.inl a) 50000] (-120000) 1 [2] with info := [120000] } 0 25000 (bij []))).1] [(1, 25000)]
  block [(← sent (pay 2 (side 1 [.inp (.slot 1 0)] 0 0) (side 2 [.inp (.rest 1)] 0 0) 1 25000 (bij []))).1] [(2, 25000)]
theorem Logged.spend_run : ∀ b, play 4096 Logged.fullSize.M (Logged.scheme Logged.fullSize) (Logged.Xs Logged.fullSize [0, 1, 4, 5, 6, 7, 8, 9] 4096) Logged.Run.ω b
    (cut (Logged.Wc (2 ^ 12)) (Logged.Wq Logged.fullSize (2 ^ 12)) Logged.spend.adv (2 ^ 64) (2 ^ 30)) := by decide +kernel
#print axioms Logged.spend_run
#print axioms Logged.fullSize_plain
#print axioms Recursive.spend_run
end PrivacyGame
