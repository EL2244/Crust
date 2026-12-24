import Garbling.Separation.Joining
import Garbling.Statements

/-!
# From the attacks to the separation (Section 7)

We find one table `H` on which the primitive is secure and the protocol is broken.

* `Implementation` and `Format` build the five algorithms `P_H` from the oracle. They are correct if the table is
  collision-free, which has positive probability (`Collisions`).
* `P_H` is secure even against `Reveal` (Lemma 7.4, in `Security`). A cheap adversary depends on few facts about the
  table (`Locality`), and given any few facts it is unlikely to win (`OneWay`, `Privacy`). So it wins on very few tables
  (`Concentration`, `Games`).
* The attack, which works on average, can be made to work on almost every table (Lemma 7.5, in `Planting` and
  `FixedTable`).
* The reduction joined with this attack is one of the adversaries against which `P_H` is secure (`Joining`).
-/

noncomputable section
namespace Garbling
open Separation

/-- **Theorem 7.3,** from an attack of polynomial cost on either oracle. -/
theorem no_construction {L : Language lengths} {blind : Bool} {mode : Mode} {c k : ℕ} (matching : blind → mode = .blind)
    (attack : AllProtocolsBroken mode (format L) fun n => c * n ^ k) :
    IsEmpty (Construction (withGarbling L blind)) := by
  refine ⟨fun X => ?_⟩
  -- On almost every table Eve finds the key,
  obtain ⟨eve, attacks⟩ := attack_on_fixed_table attack X.protocol X.protocol_cost X.messages_le
  -- and on almost every collision-free table the reduction fails to break the primitive, even with her help.
  have resists := secure_against_reveal matching (joined X eve)
  -- Collision-free tables have positive probability, so one of them has both properties.
  obtain ⟨H, free, possible, ⟨advice, short, finds⟩, secure⟩ :=
    ((often_collisionFree mode).and_eventually ((ae_possible mode).and (attacks.and resists))).exists
  -- It gives an implementation, which the reduction has promised to break.
  have broken := X.secure (ofTable L H) (implementation_ofTable possible free) _ finds
  exact secure free (brokenBy_joined X eve short broken)

theorem separation_of_attack : AttackOnRejectingOracle → NoKeyAgreementFromGarbling :=
  fun ⟨_, attack⟩ => ⟨lengths, fun L => no_construction (by simp) (attack (format L))⟩

theorem blindSeparation_of_attack : AttackOnBlindOracle → NoKeyAgreementFromBlindGarbling :=
  fun ⟨_, attack⟩ =>
    ⟨lengths, fun L free => no_construction (fun _ => rfl) (attack (format L) (format_evaluationFree free))⟩

end Garbling
