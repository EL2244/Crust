import Vrf.Symmetric.Rows.Proof.NamedKeyed
/-! # Rows whose hashes see (pk, x, y), with a key for the coins -/
namespace Vrf.Symmetric.Rows.Top
theorem keyedSecret : KeyedSecret := Rows.keyedSecret
theorem keyedVerifier : KeyedVerifier := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ _ => rfl⟩
theorem keyedLift : KeyedLift := Rows.keyedLift
theorem keyedHides : KeyedHides := QFig.keyedHides
end Vrf.Symmetric.Rows.Top
