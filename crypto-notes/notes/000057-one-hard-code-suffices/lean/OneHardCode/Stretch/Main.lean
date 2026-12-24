import OneHardCode.Objects.Conditions
import OneHardCode.Stretch.LongCodes
import OneHardCode.Stretch.CommonSupport

/-!
# Long codes and sparse pads

MinRank gives pads on families of matrices (`CommonSupport`). The given code makes their secret bits sparse up to low rank
(`Bits`, `Links`). A chain of such pads, with their noise removed, is a long code with few errors (`Chain`, `LongCodes`). That
code makes the secret of a larger pad exactly sparse (`SparsePads`).
-/

namespace OneHardCode

/-- **Lemma 16.9.** The given code can be stretched to any polynomial length, with `2 ^ o(s)` errors. -/
theorem longCodes {C : ℕ} (code : MaskFamily C) (minRank : MinRankIsHard) : LongCodes :=
  (Stretch.rankPads minRank).longCodes code

/-- **Lemma 16.10.** The condition (Sparse-pad) holds. -/
theorem sparsePads (minRank : MinRankIsHard) (codes : LongCodes) : SparsePads := (Stretch.rankPads minRank).sparsePads codes

end OneHardCode
