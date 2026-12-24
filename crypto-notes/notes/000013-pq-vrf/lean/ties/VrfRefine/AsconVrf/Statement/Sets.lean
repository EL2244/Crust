import VrfRefine.AsconVrf.Statement.Games
/-! # One key under the three parameter sets

VrfRefine.AsconVrfRaw bounds forks across sets. -/
noncomputable section
namespace VrfRefine.AsconVrf
open Aeneas Aeneas.Std ascon_vrf Vrf.Vole Vrf.Symmetric.Coded

/-- The tables agree on the hashes of keys, inputs and outputs, and on AES-256. -/
def Alike {s s' : Size} (H : Tables s) (H' : Tables s') : Prop :=
  shake H .point = shake H' .point ∧ shake H .first = shake H' .first ∧ shake H .second = shake H' .second ∧
  shake H .input = shake H' .input ∧ shake H .output = shake H' .output ∧ ∀ c, H (.inr (.inr c)) = H' (.inr (.inr c))
/-- Keys, outputs and true outputs do not depend on the parameter set. -/
def OneFunction : Prop := ∀ (s s' : Size) (H : Tables s) (H' : Tables s'), Alike H H' →
  Common.fixed H (model s).keygen = Common.fixed H' (model s').keygen ∧
  (∀ pk k x, val H ((model s).eval pk k x) = val H' ((model s').eval pk k x)) ∧
  ∀ pk x, val H ((truth s).at' pk x) = val H' ((truth s').at' pk x)
/-- The crate's calls then give the same keys and the same outputs. -/
def SameCalls : Prop := ∀ (X X' : Ext) p p' H H' [@Computes X (size p) H] [@Computes X' (size p') H'], Alike H H' →
  (∀ b, @vrf.SecretKey.from_bytes X b = @vrf.SecretKey.from_bytes X' b) ∧
  ∀ k x, @vrf.SecretKey.evaluate X k x = @vrf.SecretKey.evaluate X' k x
end VrfRefine.AsconVrf
