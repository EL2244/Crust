import Vrf.Core.Statement.Real
/-! # Attackers within the budgets of the Ascon ring VRF's games -/
noncomputable section
namespace Vrf.Core.Designs
open Classical Common Quantum Vrf.Ideal Vrf.Ring Vrf.Ring.Scheme
open Vrf.Qrom (all Counted)

/-- An owner that hashes a value and hands in a claim meets the budgets on uniqueness and bias. A player that does the same meets the budget
of the other games, and so does each classical player with 2^64 oracle calls and 2^32 requests. -/
def AsconBudgets : Prop := ∀ (X M : Type) [Fintype X] [Nonempty X] [Nonempty M] u (L : (ascon X M u).Listed) (U : ℕ),
  let Y := Fin (2 ^ 256); let P := L.vrf Y; let q := 2 ^ 32; let h := 2 ^ 64
  Nonempty P.Claim ∧ (∀ (c : P.Claim) z, let A := (fun _ => c) <$> call (R := (ascon X M u).Hashes Y) (.inr z)
    Short q (fun _ => ([·]) <$> A) ∧ Counted all all 1 q q h (([·]) <$> A) ∧ Counted all second 1 q q h A) ∧
  (∀ (α : Type) (a : α) z, L.Within (Y := Y) (U := U) (fun _ => (fun _ => a) <$> call (.inl (.inr z))) q q h q) ∧
  ∀ (α : Type) (A : L.Player Y U α), (∀ pk, Law.Calls Sum.isLeft (A pk) h) → (∀ pk, Law.Calls (!·.isLeft) (A pk) q) → L.Within A q q h q
end Vrf.Core.Designs
