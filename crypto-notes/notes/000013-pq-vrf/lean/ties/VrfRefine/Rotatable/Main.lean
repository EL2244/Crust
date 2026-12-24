import VrfRefine.Rotatable.Proof.Served
import VrfRefine.Rotatable.Proof.Verifies
import VrfRefine.Rotatable.Proof.Audits
import VrfRefine.Rotatable.Proof.Evaluates
import VrfRefine.Rotatable.Proof.Proves
import VrfRefine.Rotatable.Proof.Total
import VrfRefine.Rotatable.Proof.Values
/-! # The crate rotatable-vrf computes the byte-level model -/
namespace VrfRefine.Rotatable
theorem served : Served := served_all
theorem verifies : ForAll Verifies := fun _ _ _ _ hc hX => verifies_all hX hc
theorem refuses : ForAll Refuses := fun _ _ _ _ _ hX => refuses_all hX
theorem audits : ForAll Audits := audits_hold
theorem evaluates : ForAll Evaluates := fun _ _ _ _ _ hX => evaluates_all hX
theorem proves : ForAll Proves := fun _ _ _ _ hc hX => proves_all hX hc
theorem rotates : ForAll Rotates := rotates_hold
theorem stops : ForAll Stops := stops_hold
theorem total : ForAll Total := total_holds
theorem provesBy : ProvesBy := provesBy_holds
theorem values : ForAll Values := values_hold
theorem clones : Clones := clones_hold
end VrfRefine.Rotatable
