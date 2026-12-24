import Counted.LoggedCounters
import Counted.RecursiveCounters
import Game.AllPremises
/-! # Figures at N = 2^256: 2^32 wallets, 2^64 calls, 2^30 queries, width 2^12; the premise is met by long plays -/
namespace PrivacyGame
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
/-- the plain wallet: clause 6 is added, clauses 2 and 3 are not needed -/
theorem Logged.figure {P : Logged.Par} {E} (hP : P.Plain) (h : P.E = 2 ^ 15 ∧ P.g = 512 ∧ P.A = 4096) (A : Adv (Logged.sig (2 ^ 32)))
    (g : Makes E P.M (Logged.scheme P) (Logged.Xs P [0, 1, 4, 5, 6] E) (Logged.Wc (2 ^ 12)) (Logged.Wq P (2 ^ 12)) A (2 ^ 64) (2 ^ 30)) :
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage E P.M (Logged.scheme P) (Logged.Xs P [0, 1, 4, 5, 6] E) (2 ^ 256) l A ≤ 1 / 2 ^ 93 :=
  (Logged.counted hP (by decide) A g).imp fun _ k l m => (k l m).trans (by rw [h.1, h.2.1, h.2.2]; norm_num)
theorem Recursive.figure {S R} (hS : S.Correct) (h1 : R.last = fun _ => none) (h2 : R.grid = none) (A : Adv (Recursive.sig (2 ^ 32)))
    (g : Makes fullSize.E fullSize.M (Recursive.scheme fullSize S R) (Recursive.Xs fullSize [0, 1, 2]) (Recursive.Wc (2 ^ 12)) (Recursive.Wq (2 ^ 12)) A (2 ^ 64) (2 ^ 30)) :
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage fullSize.E fullSize.M (Recursive.scheme fullSize S R) (Recursive.Xs fullSize [0, 1, 2]) (2 ^ 256) l A ≤ 1 / 2 ^ 100 := by
  rw [← Recursive.X_plain h1 h2] at g ⊢
  exact (Recursive.counted fullSize_ok.1 hS fullSize_ok.2 (by decide) A g).imp fun _ k l m => (k l m).trans (by
    norm_num [fullSize, Recursive.can, Recursive.pq, Recursive.tq, Recursive.cplan, Recursive.cw])
instance {U P w} : DecidablePred (Logged.Wi (U := U) P w) := fun i => by cases i <;> unfold Logged.Wi Logged.SO <;> infer_instance
instance {U P w} : DecidablePred (Logged.Wq (U := U) P w) := fun i => by cases i <;> unfold Logged.Wq <;> infer_instance
instance {w} : DecidablePred (Logged.Wc w) := fun i => by cases i <;> unfold Logged.Wc <;> infer_instance
instance {U w} : DecidablePred (Recursive.Wi (U := U) w) := fun i => by cases i <;> unfold Recursive.Wi Recursive.SO <;> infer_instance
instance {U w} : DecidablePred (Recursive.Wq (U := U) w) := fun i => by
  cases i <;> unfold Recursive.Wq Recursive.BO Recursive.FO <;> infer_instance
instance {w} : DecidablePred (Recursive.Wc w) := fun i => by cases i <;> unfold Recursive.Wc <;> infer_instance
/-- cut A meets Makes (cut_makes); on the toy oracle the long plays are not cut -/
theorem Recursive.uncut : ∀ b, play ToySizeRuns.P.E ToySizeRuns.P.M Recursive.Run.sch (Recursive.Xs ToySizeRuns.P [0, 1, 2]) Recursive.Run.ω b
    (cut (Recursive.Wc 20) (Recursive.Wq 20) Recursive.Run.long.adv 99 99) := by decide +kernel
theorem Logged.uncut : ∀ b, play 2 Logged.Run.P.M (Logged.scheme Logged.Run.P) (Logged.Xs Logged.Run.P [0, 1, 4, 5, 6] 2) Recursive.Run.ω b
    (cut (Logged.Wc 20) (Logged.Wq Logged.Run.P 20) Logged.Run.long.adv 99 99) := by decide +kernel
/-- the design's epoch and limits; info is transparent inputs, outputs, which must give v; a flat minimum fee of 20,000 units, about the bytes of a signed deposit
with two actions and a memo -/
def Logged.fullSize : Logged.Par := { Logged.Run.P with
  E := 2 ^ 15, g := 512, A := 4096, M := 21 * 10 ^ 14, lmax := fun _ => 2 ^ 56 - 1, typ := (· < 513 * 2 ^ 15), low := fun _ _ _ => 20000
  form := fun N v i _ => N ≤ 4095 ∧ v = (i.getD 1 0 : ℤ) - i.getD 0 0, node := fun _ b => ∀ Y ∈ b, 20000 ≤ Y.f ∧ Y.v = (Y.info.getD 1 0 : ℤ) - Y.info.getD 0 0 }
theorem Logged.fullSize_plain : Logged.fullSize.Plain := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun r _ h => by simp [Logged.fullSize] at h ⊢; omega⟩
open Recursive Recursive.Run in
/-- at full size: a sealed note lands and its payee spends it | another payer spends its rest -/
def Recursive.spend : Scr Unit := do
  let a ← addr 1 0
  block [(← sent (pay 1 (side 0 [.sealed (.inl a) 7] (-12) 77) (side 2 [.sealed (.inl a) 5] (-12) 77) 0 1 (bij []))).1] [(1, 1)]
  block [(← sent (pay 2 (side 1 [.inp (.slot 1 0)]) (side 2 [.inp (.rest 1)]) 1 1 (bij []))).1] [(2, 1)]
theorem Recursive.spend_run : ∀ b, play fullSize.E fullSize.M (Recursive.scheme fullSize ToySizeRuns.S Recursive.Run.R) (Recursive.Xs fullSize [0, 1, 2]) Recursive.Run.ω b
    (cut (Recursive.Wc (2 ^ 12)) (Recursive.Wq (2 ^ 12)) Recursive.spend.adv (2 ^ 64) (2 ^ 30)) := by decide +kernel
open Logged Logged.Run Recursive.Run in
def Logged.spend : Logged.Run.Scr Unit := do
  let a ← Logged.Run.addr 1 0
  Logged.Run.block [(← Logged.Run.sent (Logged.Run.pay 1 { Logged.Run.side 0 [.sealed (.inl a) 70000] (-120000) with info := [120000] }
    { Logged.Run.side 2 [.sealed (.inl a) 50000] (-120000) with info := [120000] } 0 25000 (bij []))).1] [(1, 25000)]
  Logged.Run.block [(← Logged.Run.sent (Logged.Run.pay 2 (Logged.Run.side 1 [.inp (.slot 1 0)]) (Logged.Run.side 2 [.inp (.rest 1)]) 1 25000 (bij []))).1] [(2, 25000)]
theorem Logged.spend_run : ∀ b, play 4096 Logged.fullSize.M (Logged.scheme Logged.fullSize) (Logged.Xs Logged.fullSize [0, 1, 4, 5, 6] 4096) Recursive.Run.ω b
    (cut (Logged.Wc (2 ^ 12)) (Logged.Wq Logged.fullSize (2 ^ 12)) Logged.spend.adv (2 ^ 64) (2 ^ 30)) := by decide +kernel
#print axioms Recursive.spend_run
#print axioms Logged.spend_run
#print axioms Logged.fullSize_plain
#print axioms Logged.figure
#print axioms Recursive.figure
#print axioms cut_makes
#print axioms Recursive.uncut
#print axioms Logged.uncut
end PrivacyGame
