import DecodingToLWE.BinaryProblems.FewErrors
import DecodingToLWE.Translation.Decoding
import DecodingToLWE.Translation.LPN
import DecodingToLWE.Translation.SubsetSum

/-! # Two binary problems (Section 8)

Decoding with few errors gives LPN at low noise rates, and sparse subset sum modulo 2 with few lists.

1. `Decoding.pseudorandom`: if the errors are hard to find, then the syndrome is pseudorandom.
2. `Decoding.many_samples` (Lemma 8.1): sums of a few of its equations are as good as fresh LPN samples.
3. `lpn_of_decoding` (Proposition 8.2 (a)): so `t` errors give LPN at the noise rate 2 t² / k.
4. `lists_of_decoding` (Proposition 8.2 (b)): `t` errors often fall into different ones of 2 t² sets, and these become lists.

Step 1 is in `Decision`, Steps 2 and 3 are in `LPN`, and Step 4 is in `Lists`. All-Weights and Polylog-Decoding both allow `t` to
be smaller than any power of the length (`FewErrors`). -/

namespace DecodingToLWE
variable {𝒜 : Attackers}

/-- Under either assumption, decoding is hard with fewer errors than any power of the length. -/
theorem fewErrors_for_programs : AllWeights 𝒜 ∨ PolylogDecoding 𝒜 → @FewErrorsForPrograms 𝒜.subroutines
  | .inl h => allWeights_for_programs h
  | .inr h =>
    letI := 𝒜.subroutines
    let ⟨_, _, _, pos, _, _, h⟩ := polylogDecoding_for_programs h
    h.fewErrors pos (by omega)

/-- **Proposition 8.2**, against programs. -/
theorem binary_problems_for_programs (h : AllWeights 𝒜 ∨ PolylogDecoding 𝒜) :
    @AllRatesLPNForPrograms 𝒜.subroutines ∧ @BinaryListsForPrograms 𝒜.subroutines :=
  letI := 𝒜.subroutines
  ⟨(fewErrors_for_programs h).allRatesLPN, (fewErrors_for_programs h).binaryLists⟩

/-- **Proposition 8.2.** All-Weights and Polylog-Decoding each imply All-Rates-LPN and Binary-Lists. -/
theorem binary_problems (h : AllWeights 𝒜 ∨ PolylogDecoding 𝒜) : AllRatesLPN 𝒜 ∧ BinaryLists 𝒜 :=
  (binary_problems_for_programs h).imp AllRatesLPN.ofPrograms BinaryLists.ofPrograms

end DecodingToLWE
