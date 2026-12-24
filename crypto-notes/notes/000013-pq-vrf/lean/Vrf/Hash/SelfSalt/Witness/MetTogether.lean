import Vrf.Hash.SelfSalt.Apart
import Vrf.Hash.SelfSalt.Witness.Met
/-! # The premises on distinct salts hold together -/
noncomputable section
namespace Vrf.Hash.SelfSalt.Witness
open Classical Common Quantum.Textbook
/-- At 136 bits an owner of two keys with distinct salts and three hashes before the beacon meets the premises of `UnbiasedApart` and
`Apart17` at two slots with ε = 31/2^136, where messages name account and beacon. -/
theorem apart (x : Msg) : (∀ (i : Fin 2) (β : Node) (d : Unit) i' β' d', ((i, β, d) : Msg) = (i', β', d') → i = i' ∧ β = β' ∧ d = d') ∧
    Allowed 2 (refusing (foretold (w := 17))) (31 / 256 ^ 17) ∧ Allowed 2 (foretold (w := 17)) (31 / 256 ^ 17) ∧
    Calls (earlyApart same x).first 3 ∧ ∀ σ β, Calls ((earlyApart same x).rest σ β) 0 :=
  let ⟨a, b, c, _⟩ := ((Main.refuses 17).2.2 _ _ same).2 x
  ⟨named.1, a, (noBeacon 17 _ _ same x).1, b, c⟩
end Vrf.Hash.SelfSalt.Witness
