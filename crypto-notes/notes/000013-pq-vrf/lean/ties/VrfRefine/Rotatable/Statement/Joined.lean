import VrfRefine.Rotatable.Statement.Total
import VrfRefine.Rotatable.Statement.Values
import VrfRefine.RotatableHash.Statement
/-! # The claims with the crate's own hash functions

The outside calls are the translated functions of hash.rs, and the table is SHAKE on the texts of the points. -/
namespace VrfRefine.Rotatable
open rotatable_vrf RotatableHash
def OnShake (P : ∀ {cap : ℕ}, Table cap → [Ext] → Bool → Prop) : Prop :=
  ∀ cap long, 2 ^ 25 ≤ cap → @P cap (shake cap) crate long
/-- **The claims hold on SHAKE,** the circuit is built, and distinct points give distinct pairs of function (SHAKE128 or SHAKE256) and
string. -/
def Joined : Prop := OnShake Verifies ∧ OnShake Refuses ∧ OnShake Audits ∧ OnShake Evaluates ∧ OnShake Proves ∧ OnShake Rotates ∧
  OnShake Stops ∧ OnShake Total ∧ OnShake Values ∧ (∀ long, Vrf.Transparency.Bytes.Builds long) ∧ Vrf.Transparency.Bytes.Separates
end VrfRefine.Rotatable
