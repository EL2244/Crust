import LpnObfuscation.ThreeXors.QuotedConstruction
import ThreeXors.PostQuantum.ExtraGates.Lifted
import ThreeXors.Quantum.ExtraGates.ComparisonWithOrdinaryCircuits

/-! # What we take from Three XORs (Section 8, and Step 1 of Section 12)

Three XORs proves these three theorems for ordinary circuits. Its proofs only run the attacker and never look inside it, so they stay
valid when it has extra gates. Its module `Lifted` is a copy of the proofs with the gates as a parameter. A command makes the
copy, and the kernel checks it. The copy of `X` is called `LP.m….X`, with a digit for each circuit in `X`, which is 1 if
that circuit gets the gates.

This file matches the copies with our statements, mostly by unfolding. -/

namespace LpnObfuscation.Quoted
open ThreeXors

/-- **Proposition 8.1.** -/
theorem identity_gives_pads (G : ExtraGates.Gates) : IdentityGivesPads G := LP.m11.ThreeXors.identity_gives_pads G

/-- The hint problem is the hardest of the generalized hint problems. -/
theorem hint_is_universal (G : ExtraGates.Gates) : HintIsUniversal G := fun p v M T s Z φ circuit =>
  LP.m011.Pke.GeneralProof.hint_is_universal G p v M T s Z φ (ExtraGates.circuit_iff.2 circuit)

/-- **Theorem 8.6.** -/
theorem construction : ∃ κ, ∀ G, ∃ c₀, Generic.Large κ c₀ ∧ Construction G κ c₀ := by
  refine ⟨Pke.IndependentFactors.Sig.ka, fun G => ?_⟩
  obtain ⟨c₀, large, a₀, a, ⟨S, key, enc, dec, good⟩, obfuscators⟩ :=
    LP.m111111111.Pke.GeneralProof.construction_with_punctured_keys G
  refine ⟨c₀, large, a₀, a, ⟨S, key, enc, dec, fun i ok => ?_⟩, obfuscators⟩
  obtain ⟨lengths, correct, secure⟩ := good i ok
  exact ⟨lengths, correct, fun β hyp => ⟨(secure β hyp).1, AgainstGates.PuncturedFor.punctured (secure β hyp).2⟩⟩

end LpnObfuscation.Quoted
