import Vrf.Ring.Quantum.Witness.TreePins
/-! # A pin for the lister of forging under a root -/
noncomputable section
namespace Vrf.Ring.Opened.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Vrf.Ring.Scheme Vrf.Ring.Witness Fintype
open Vrf.Vole hiding all

/-- Pin: after a request for a proof, the lister names the claim's list and the list of the request. -/
theorem provedOn_pin {W : Ideal.World} {K X M V Y : Type} {S : Scheme W K X M V} [Fintype K] [Nonempty K] [Fintype X] [Fintype V]
    [Nonempty V] [Fintype Y] [Nonempty Y] (L : S.Listed) {U : ℕ} (i : Fin U) (l x m) (c : (L.vrf Y).Claim) (pk) :
    L.provedOn (fun _ => .ask (.inr (.act (.prove i l x m ()))) fun _ => .ret c) pk =
      .ask (.inr (.act (.prove i l x m ()))) fun _ => .ret (c.1, [l]) := rfl
end Vrf.Ring.Opened.Witness
