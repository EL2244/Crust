import InBandCounted.LoggedCounters
import InBandCounted.RecursiveCounters
import InBand.LoggedRuns
import InBand.RecursiveRuns
/-! # Figures at N = 2^256: 2^32 wallets, 2^64 calls, 2^30 queries, width 2^12; the premise is met by long plays -/
namespace PrivacyGame
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
/-- the plain wallet: clause 6 is added, clauses 2 and 3 are not needed -/
theorem Logged.figure {P : Logged.Par} {E} (hP : P.Plain) (h : P.E = 2 ^ 15 ∧ P.g = 512 ∧ P.A = 4096) (A : Adv (Logged.sig (2 ^ 32)))
    (g : Makes E P.M (Logged.scheme P) (Logged.Xs P [0, 1, 4, 5, 6, 7, 8, 9] E) (Logged.Wc (2 ^ 12)) (Logged.Wq P (2 ^ 12)) A (2 ^ 64) (2 ^ 30)) :
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage E P.M (Logged.scheme P) (Logged.Xs P [0, 1, 4, 5, 6, 7, 8, 9] E) (2 ^ 256) l A ≤ 1 / 2 ^ 93 :=
  (Logged.counted hP (by decide) A g).imp fun _ k l m => (k l m).trans (by rw [h.1, h.2.1, h.2.2]; norm_num)
/-- groups of 4, vmax, 4095 slots, E = 4096, lag 511, depth 29 -/
def fullSize : Params := ⟨4, 21 * 10 ^ 14, 4095, 4096, 511, 2 ^ 16, 16383, 29, 32⟩
theorem Recursive.figure {S R} (hS : S.Correct) (h1 : R.last = fun _ => none) (h2 : R.grid = none) (A : Adv (Recursive.sig (2 ^ 32)))
    (g : Makes fullSize.E fullSize.M (Recursive.padded fullSize S R) (Recursive.XW fullSize) (Recursive.Wc (2 ^ 12)) (Recursive.WqW fullSize (2 ^ 12)) A (2 ^ 64) (2 ^ 30)) :
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage fullSize.E fullSize.M (Recursive.padded fullSize S R) (Recursive.XW fullSize) (2 ^ 256) l A ≤ 1 / 2 ^ 100 :=
  (Recursive.counted (by constructor <;> decide) hS (by decide) (by decide) A h1 h2 g).imp fun _ k l m => (k l m).trans (by
    norm_num [fullSize, Recursive.can, Recursive.pq, Recursive.tq, Recursive.cplan, Recursive.cw])
instance {U P w} : DecidablePred (Logged.Wi (U := U) P w) := fun i => by cases i <;> unfold Logged.Wi Logged.SO <;> infer_instance
instance {U P w} : DecidablePred (Logged.Wq (U := U) P w) := fun i => by cases i <;> unfold Logged.Wq <;> infer_instance
instance {w} : DecidablePred (Logged.Wc w) := fun i => by cases i <;> unfold Logged.Wc <;> infer_instance
instance {U w} : DecidablePred (Recursive.Wi (U := U) w) := fun i => by cases i <;> unfold Recursive.Wi Recursive.SO <;> infer_instance
instance {U P w} : DecidablePred (Recursive.WqW (U := U) P w) := fun i => by
  cases i <;> unfold Recursive.WqW Recursive.Wq Recursive.BO Recursive.FO <;> infer_instance
instance {w} : DecidablePred (Recursive.Wc w) := fun i => by cases i <;> unfold Recursive.Wc <;> infer_instance
/-- cut A meets Makes (cut_makes); on the toy oracle the long plays are not cut -/
theorem Recursive.uncut : ∀ b, play Recursive.Run.P.E Recursive.Run.P.M Recursive.Run.sch (Recursive.XW Recursive.Run.P) Recursive.Run.ω b
    (cut (Recursive.Wc 20) (Recursive.WqW Recursive.Run.P 20) Recursive.Run.long.adv 99 99) := by decide +kernel
theorem Logged.uncut : ∀ b, play 2 Logged.Run.P.M (Logged.scheme Logged.Run.P) (Logged.Xs Logged.Run.P [0, 1, 4, 5, 6, 7, 8, 9] 2) Logged.Run.ω b
    (cut (Logged.Wc 20) (Logged.Wq Logged.Run.P 20) Logged.Run.long.adv 99 99) := by decide +kernel
#print axioms Logged.figure
#print axioms Recursive.figure
#print axioms cut_makes
#print axioms Recursive.uncut
#print axioms Logged.uncut
end PrivacyGame
