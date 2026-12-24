import Vrf.Transparency.Witness.Correct
import Vrf.Transparency.Main.Verdicts
/-! # Pins of correctness -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Core
/-- A proof that the prover does not return is not `Proven`. -/
theorem proven_pin : ¬ Proven (Toy.mute (fun (_ : Unit) (_ : Unit × Unit) => True) fun _ : Empty => Unit) nofun [((), some true)] := by
  simp [Proven, Toy.mute]
/-- The small system accepts its proofs. With a verifier that refuses, a proof is `Proven` and not `Verified`. -/
theorem verified_pin : let Γ := Toy.mute (fun (_ : Unit) (_ : Unit × Unit) => True) fun _ : Empty => Unit
    let Γ' : System (fun _ _ => True) _ _ _ := { Γ with verify _ _ := pure false }
    Accepting Γ ∧ Verified Γ nofun [((), some false), ((), none)] ∧
    ¬ Accepting Γ' ∧ Proven Γ' nofun [((), some false)] ∧ ¬ Verified Γ' nofun [((), some false)] := by
  have n : (PMF.pure false : PMF Bool) ≠ .pure true := fun e => by simpa using congrArg PMF.support e
  simp [Accepting, Verified, Proven, made, statements, Toy.mute, Theft.fixed_pure, n]
/-- An audit clears what is due in any generation. -/
theorem Anchored.audit_clears {X Key S F Sh C Sd Z P : Type} [Field F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ} (le b p)
    (l : Anchored.Calls X Key S F Sh C P Sd V N) (ys a) (y : F) (m : y ∈ ys) :
    ((Anchored.view le b p l).n, y) ∉ (Anchored.view le b p (⟨.audit ys, some a⟩ :: l)).due := by
  simp [Anchored.view, m]
/-- Different names may share an epoch. -/
theorem Anchored.shared_epoch {S F Sh C P : Type} (v : Anchored.View Bool S F Sh C P) :
    ({ v with clock := [(1, some true), (1, some false), (0, none)] } : Anchored.View Bool S F Sh C P).Timely := by
  simp [Anchored.View.Timely]
end Vrf.Transparency
