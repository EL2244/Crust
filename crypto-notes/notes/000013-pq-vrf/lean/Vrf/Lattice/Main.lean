import Vrf.Lattice.Proof.Sets
import Vrf.Lattice.Proof.Lies.Main
import Vrf.Lattice.Proof.Unbias.Main
import Vrf.Lattice.Proof.Smooth.Main
import Vrf.Lattice.Proof.Last
/-! # The theorems on the lattice VRF -/
namespace Vrf.Lattice
theorem lemma1 : Lemma1 := Torus.lemma1
theorem lemma2 : Lemma2 := ⟨Binding.byLength, Binding.pinned, exceptions_cat1, exceptions_cat3, exceptions_cat5, exceptions_tight⟩
theorem theorem1 : Theorem1 := onSets fun P h rule => ⟨UniqueProof.unique P h rule, UniqueProof.noForks P h rule⟩
theorem honestKeys : HonestKeys := onSets fun P h => ⟨UniqueProof.noLiesAnySeed P h, UniqueProof.noLies P h⟩
theorem theorem2 : Theorem2 :=
  onSets fun P h => ⟨Unbias.Main.independent P h, fun rule => ⟨Unbias.Main.unbiased P h rule, Unbias.Main.unbiasedLate P h rule⟩⟩
theorem lemma3 : Lemma3 := ⟨Moves.Main.digitsMove, Moves.Main.stretchMoves⟩
theorem lemma4 : Lemma4 := ⟨Moves.Main.fanMoves, Moves.Main.sameMessage⟩
theorem lemma5 : Lemma5 := Walk.Main.lemma5
theorem lemma6 : Lemma6 := Walk.Main.precision
theorem lemma7 : Lemma7 := Unpred.Main.lemma7
theorem lemma8 : Lemma8 := Smoothing.Main.smoothSets
theorem theorem3 : Theorem3 := Gaps.theorem3_of lemma8
theorem theorem4 : Theorem4 := Secrecy.theorem4_of (reached theorem3)
theorem theorem5 : Theorem5 := Altered.theorem5_of (reached theorem3)
theorem manyKeys : ManyKeys := manyKeys_of theorem4 theorem5
theorem wideNoise : WideNoise := wideNoise_of theorem3
theorem draws : Draws := ⟨Streams.Main.sets, Streams.Main.plant, Streams.Main.key, Streams.Main.coins⟩
theorem failures : Failures := Gaps.failures_of lemma8
theorem gapsSplit : GapsSplit := Gaps.gapsSplit_of lemma8
theorem rescaling : Rescaling := Claims.all
end Vrf.Lattice
