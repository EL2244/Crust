import PrunedLedger.NamedDerivations
import PrunedLedger.SignerRunToy
import PrunedLedger.ThresholdPayToy
namespace PrunedLedger.M
namespace ToyStampPay
open PrunedLedger.ToySizeRuns ForgeryGame
set_option maxRecDepth 100000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
/-- the toy payment in the stamp that der builds -/
def d (f : File) (l : List Nat) : DChain :=
  let T := ToyQuorumPay.T f; let H := ToySizeRuns.H; let J := ToyQuorumPay.J f l; let c := ToyQuorumPay.ch.pub; let Y := J.form T H c 4 1
  let e := J.ev T H ToySizeRuns.S ToyQuorumPay.G
  ⟨c ++ [[Y.toForm]], [⟨4, 4, [Y.toForm], fun _ => e.2.ot, der T H 1 J.r c false 4 Y e⟩], [(ToyQuorumPay.N.tri H).κ]⟩
theorem derived : ∀ f ∈ [File.Q, .Sp, .Cy, .Eo], (d f [3, 0, 1]).Ok (ToyQuorumPay.T f) ToySizeRuns.H ToySizeRuns.S ToyQuorumPay.G 1 ∧
    ¬ (d f [3, 0, 3]).Ok (ToyQuorumPay.T f) ToySizeRuns.H ToySizeRuns.S ToyQuorumPay.G 1 := by decide +kernel
def sd : Fin 4 → Fin 15 := fun a => ⟨11 + a, by omega⟩
def o : OwnNamed := ((ToyQuorumPay.R.keys ToySizeRuns.H).full ToySizeRuns.H 0 ToyQuorumPay.N, ToyQuorumPay.R, (ToyQuorumPay.R.keys ToySizeRuns.H).β 0)
/-- four exports, no run; toy signatures and tokens are functions of public words -/
def game (f : File) : AdvW 4 Unit Unit := [0, 1, 2, 3].foldr (fun a k => .pub a () fun _ => k) (.out (d f [3, 0, 1]) o 1)
theorem stolen : ∀ f ∈ [File.Sp, .Cy, .Eo], let z := (playW (ToyQuorumPay.T f) ToySizeRuns.H ToySizeRuns.S ToyQuorumPay.G ToyQuorumPay.Q (fun _ => [1, 0]) (fun _ => none) sd
      (game f) ⟨[], [], [], [], []⟩)
    z.1.Theft (ToyQuorumPay.T f) ToySizeRuns.H ToySizeRuns.S ToyQuorumPay.G 1 (fun _ => [1, 0]) sd z.2.1 z.2.2.1 z.2.2.2 := by
  intro f hf
  have k : (∀ k ∈ ToyQuorumPay.R.pairs, k ∈ ([3, 2, 1, 0].map fun a => ((real (X := Unit) (Y := Unit) ToySizeRuns.H (fun _ => [1, 0]) (sd a)).key ()).pair ToySizeRuns.H ToySizeRuns.S)) ∧
      ∃ x ∈ forms (d f [3, 0, 1]).ch, o.1.nf ToySizeRuns.H 1 ∈ x.2.shows := by
    revert f; decide +kernel
  obtain ⟨k, x, m, b⟩ := k
  refine ⟨clean_of (by clear * - hf; revert f; decide +kernel), .inl ⟨(derived f (.tail _ hf)).1, rfl, x, m, b,
    fun ⟨l, _, b, c⟩ => ?_, nofun⟩⟩
  cases l; · exact absurd b (show ¬ max 1 3 ≤ 0 by decide)
  obtain ⟨p, q, u | u⟩ := c _ (.head _)
  exacts [u (k p (List.mem_of_getElem? q)), by split at u <;> cases u]
end ToyStampPay
end PrunedLedger.M
