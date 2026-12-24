import Vrf.Lattice.Proof.Unbias.Bounds
import Vrf.Lattice.Proof.Unique.Main
/-! # Theorem 2 -/
namespace Vrf.Lattice.Unbias.Main
theorem independent_of {P : Params} (h : 32 ≤ P.stream) : Independent P := Unbias.independent h
theorem unbiased_of {P : Params} (h : 32 ≤ P.stream) (rule : Rule) : Unbiased P rule := Unbias.unbiased h rule
theorem unbiasedLate_of {P : Params} (hP : P.Sized) (hE : Exceptions P P.T) (rule : Rule) : UnbiasedLate P rule :=
  late_of hP.stream rule (UniqueProof.wrong_le hP hE rule)
theorem independent : ∀ P ∈ [cat1, cat3, cat5, tight], Independent P :=
  fun P h => independent_of (UniqueProof.sets P h).1.stream
theorem unbiased : ∀ P ∈ [cat1, cat3, cat5, tight], ∀ rule, Unbiased P rule :=
  fun P h => unbiased_of (UniqueProof.sets P h).1.stream
theorem unbiasedLate : ∀ P ∈ [cat1, cat3, cat5, tight], ∀ rule, UnbiasedLate P rule :=
  fun P h => unbiasedLate_of (UniqueProof.sets P h).1 (UniqueProof.sets P h).2
end Vrf.Lattice.Unbias.Main
