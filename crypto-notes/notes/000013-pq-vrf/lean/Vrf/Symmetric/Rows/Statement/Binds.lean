import Vrf.Symmetric.Rows.Statement.Row
import Vrf.Symmetric.Keys.Statement.Stages
import Vrf.Symmetric.Statement.Secrecy
/-! # A key that binds against all owners -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Qrom
open Quantum (Tabled)
variable {G : Type} {RG : G → Type} {ℓ : ℕ}

/-- An owner lists m claims, and one of their keys has two openings with chance at most W ε. The calls that o marks count, with n more
for each claim, and the proof's oracles are free. Where a fixed primitive binds the key, as in the three rows, no useful ε is proved, and
Statement/UpTo.lean keeps the chance as a term. -/
def Row.Binds (R : Row RG ℓ) (E : Env G RG) (o : G → Bool) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ (Z W O P : Type) (V : Z → Type) (E' : Env Z V) (offset : R.Key → O) (wit : R.St → R.Key → W) rel
    (Γ : Nizk.System rel V P O) A (m j q d h : ℕ), Tabled E' all → Counted all (Sum.elim o fun _ => false) j q d h (A ()) → Short m A →
    (R.frame V offset wit).ambiguous Γ (beside E E') A ≤ work (j * q) d (h + n * m : ℕ) * ε
end Vrf.Symmetric.Rows
