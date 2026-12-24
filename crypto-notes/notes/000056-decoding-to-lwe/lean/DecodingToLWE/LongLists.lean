import DecodingToLWE.BinaryProblems
import DecodingToLWE.LongLists.FromExpDecoding
import DecodingToLWE.LongLists.FromPolylogDecoding
import DecodingToLWE.LongLists.Parameters
import DecodingToLWE.Translation.ExpDecoding
import DecodingToLWE.Translation.SubsetSum

/-! # Sparse subset sum with long lists (Sections 4 and 9)

This is where the proof crosses from equations modulo 2 to short solutions modulo a large power of two. We need lists that look
uniform and still contain one vector each with sum zero.

Take a program that reads a key segment by segment and, on the right key, ends in its initial state. Give each state a random
mask, and let the list of a step hold the differences of the masks along all its transitions. The lists can be written down
without the key, and the entries along the true run form a loop, so they sum to zero in every modulus.

To look uniform, each entry gets a pad (`Pads`). The entries that cancel a pad depend on its seed, and around the loop this
dependence is circular. So the seeds of the first pass are encrypted (`BatchEncryption`), and all that the program does is to
decrypt them (`GarbledProgram`). The number of lists is exponential in the number of segments, so the key must be tiny. That is
the only use of more than polynomial hardness (`FromExpDecoding`, `FromPolylogDecoding`).

To see the idea, read `GarbledProgram/Tree`, `Construction`, `Loop` and `TwoCases`. What the encryption needs from decoding is
`ShortKeys` (in `BatchEncryption`), and `Parameters` joins the two halves (`ShortKeys.longLists`). -/

noncomputable section
namespace DecodingToLWE

/-- Either assumption gives short keys, and short keys give long lists. -/
theorem long_lists_for_programs {𝒜 : Attackers} (h : DecodingAssumption 𝒜) : @LongListsForPrograms 𝒜.subroutines 11 := by
  letI := 𝒜.subroutines
  obtain polylog | ⟨exp, all⟩ := h
  · obtain ⟨lpn, -⟩ := binary_problems_for_programs (.inr polylog)
    obtain ⟨κ, μ, D, D0, lt, gap, hard⟩ := polylogDecoding_for_programs polylog
    exact (hard.shortKeys D0 lt gap).longLists lpn
  · obtain ⟨lpn, binary⟩ := binary_problems_for_programs (.inl all)
    obtain ⟨β, hβ, hard⟩ := exp.forPrograms
    exact (hard.shortKeys hβ binary).longLists lpn

/-- **Proposition 9.1.** The decoding assumption implies Long-Lists, with lists of length u ^ 11. -/
theorem long_lists {𝒜 : Attackers} (h : DecodingAssumption 𝒜) : LongLists 𝒜 11 := .ofPrograms (long_lists_for_programs h)

end DecodingToLWE
