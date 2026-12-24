import Vrf.Hash.Delay.Statement.System
/-! # Pin: the attackers that the claims on systems cover -/
noncomputable section
namespace Vrf.Hash.Delay.Witness
open Classical Common Quantum Quantum.Textbook Vrf.Core
/-- A program is covered if it acts as the shadow of an attacker with q quantum queries in depth d and h classical calls. -/
theorem plays_pin {I Q α : Type} {R : Q → Type} (o : Q → Bool) (q d h : ℕ) (A : I → Prog Q R α) :
    Plays o q d h A ↔ ∃ B : Attacker I Q R α, B.Caps o 1 q d h ∧ ∀ i, Same (A i) (B.shadow i) := .rfl
end Vrf.Hash.Delay.Witness
