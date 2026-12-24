import Vrf.Symmetric.ManyQuantum.Statement.Ascon
import Vrf.Symmetric.Statement.NamedKeyed
/-! # Hashes that see (pk, x, y), with a key for the coins of each owner -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Many
open Classical Common Vole Qrom
open Vrf.Core hiding Played
/-- **The Ascon VRF with hashed trees, hashes of (pk, x, y) and keyed coins,** for m owners. -/
def NamedKeyed : Prop := ∀ (In : Type) (G : Gadget) (c : ℕ) (z : Sizes) (co : Coins z.Key z.Sent),
  let L := lean In G c z co 0; let N := namedKeyed In G c z co; let X := (wholeKeyed In G c z co).tells
  co.Underived → G.Exact → Finite (Pt (S := L.S) L.R L.X) → z.covers → 128 ≤ c → ∀ B m (μ : PMF Cipher.Dg)
    (A : Calling (N.outputsAny m Cipher.Dg)) q d h n, Meets A q d h n →
    Lands Pt.law m μ (N.simulatorAny X m _ (unif _) (unif _)) (fun _ => μ) A.real (N.reduceAny X m μ A.real)
      ((passing _ (X.teller m)).run ((passing _ (N.renamerAny m)).run ((passingLayer _ (Normal.toValues id Normal.named μ)).run A)))
      (fun W n W' => salted (2 ^ 128) (L.spread B) (L.fibre B) co.load L.faker.stuck W n (meet L.sa co n W') + chained 3 (Fintype.card z.D) W n)
      q d h (h + 2 * n + 2 * m) n
end Vrf.Symmetric.AsconVrf.Many
