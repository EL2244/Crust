import VrfRefine.Rotatable.Statement
/-! # A generator that fails gives no key and no proof -/
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency.Bytes

/-- The generator in the state s returns an error when it is asked for n bytes. -/
def Fails {G : Type} (I : rng.CryptoRng G) (s : G) (n : ℕ) : Prop :=
  ∀ buf : Slice U8, buf.val.length = n → I.fill s buf ⦃ r _ _ => opt r = none ⦄
structure Stops {cap : ℕ} (g : Table cap) [X : Ext] (long : Bool) : Prop where
  first : ∀ (G : Type) I (s : G) odd, Fails I s (keyBits long / 8) →
    keys.SecretKey.generate I (size long) (parity odd) s ⦃ r _ => opt r = none ⦄
  second : ∀ (G : Type) I (s s' : G) odd k, k.length = keyBits long / 8 → Draws I s k s' → Fails I s' 16 →
    keys.SecretKey.generate I (size long) (parity odd) s ⦃ r _ => opt r = none ⦄
  key : ∀ (G : Type) I (s : G) sk k, IsSecret g long sk k → Fails I s (16 * 14) →
    direct.SecretKey.prove_knowledge I sk s ⦃ r _ => opt r = none ⦄
  labels : ∀ (T G : Type) J (xs : Slice T) I (s : G) sk k, IsSecret g long sk k → Fails I s (16 * 14) →
    direct.SecretKey.prove J I sk xs s ⦃ r _ => opt r = none ⦄
  rotation : ∀ (G : Type) I (s : G) old new k k' r₀ r (y y' : Slice keys.Label), IsSecret g long old k → IsSecret g long new k' →
    rotation.Rotator.impl.new old new = ok (.Ok r₀) → Keeps r₀ r → Fails I s (16 * (14 + 24 * (2 * y.val.length.log2 + 21))) →
    rotation.Rotator.prove I r y y' s ⦃ π r' _ => opt π = none ∧ r' = r ⦄
end VrfRefine.Rotatable
