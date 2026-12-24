import MinRankToLPN.Main
import BeyondAlekhnovich.MinRank.Main

/-!
# The chain of Section 1

Its first link is a theorem of *Public-key encryption from LPN beyond Alekhnovich's barrier*, and the second is Theorem 1.1.
-/

noncomputable section
namespace MinRankToLPN

theorem minRankLiesBetween : MinRankLiesBetween :=
  ⟨fun δ pos hard x y ⟨hx, hy, hy', region⟩ => BeyondAlekhnovich.minrank_from_lpn δ pos hard x y hx hy hy' region,
    fun region _ => MinRankIsHard.decisionLPN (.inr region)⟩

end MinRankToLPN
