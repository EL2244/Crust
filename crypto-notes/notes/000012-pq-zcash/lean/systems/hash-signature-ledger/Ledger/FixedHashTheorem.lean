import Ledger.FlaggedGame
import Ledger.KeyTable
import PrunedLedger.HidingBound
/-! The real game of Theorem 7 (privacy for a fixed hash). The bound itself is in FixedHashStatements. -/
namespace PrunedLedger
open Hide KeyedHops Finset
open scoped BigOperators
variable {P : Params} {S : Scheme Nat} {U N : Nat}
/-- probability of output 1 on side s: fixed H, uniform seeds and z -/
def realFixed (P : Params) (S : Scheme Nat) (N : Nat) (H : Hash Nat) {ν} [Fintype ν] [DecidableEq ν]
    (atom : Nat → ν) (A : Adv U) : ℚ :=
  𝔼 ρ : ν → Fin N, KeyedHops.ind (gameR P S (envR S (om H fun i => ρ (atom i))) A ⟨[], [], []⟩ ⟨[], []⟩)
end PrunedLedger
