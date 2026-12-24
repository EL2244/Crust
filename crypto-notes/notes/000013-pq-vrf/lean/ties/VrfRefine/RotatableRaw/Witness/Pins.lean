import VrfRefine.RotatableRaw.Witness
import VrfRefine.Rotatable.Witness.Pins
/-! # Pins: the claims read the code and the oracle -/
noncomputable section
namespace VrfRefine.RotatableRaw
open Classical Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency.Bytes Common Rotatable Rotatable.Play
variable {L : ℕ}
/-- Each claim is played in a family that holds the crate at SHAKE. -/
theorem onStrings_reads (cap) (hc : 2 ^ 25 ≤ cap) (hL : cap ≤ 8 * L) : ∃ X : Oracle L → Ext, X (prefixes L) = RotatableHash.crate ∧
    ∀ P, OnStrings P → P cap X :=
  let ⟨_, X, h, e⟩ := premises_met cap L (by omega) hL; ⟨X, e, fun _ p => p cap L X hc hL h⟩
/-- The claim on hiding covers a client that calls G and orders a proof. -/
theorem hidden_reads (cap) (X : Oracle L → Ext) (H : Hidden cap X) (h s o) (f : Block L → Option Bytes → Prop) :
    let B : Client L := .ask (.inl s) fun v => .ask (.inr o) fun r => .ret (f v r)
    Below (fun G => (Env.fixed G).Pr (serving 0 (X G) B)) (simulated 0 h 1 (met cap B) + recovers 0 h 1 (met cap B) + leak 0 1 1 1) :=
  (H h 0 1 (.ask (.inl s) fun v => .ask (.inr o) fun r => .ret (f v r)) 1 1 (by norm_num) one_pos ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩).2.2.1
end VrfRefine.RotatableRaw
