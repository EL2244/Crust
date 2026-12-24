import PlainMinRank.Rectangular.Pads
import PlainMinRank.Primitives

/-! # The three primitives from three rectangular problems (Theorem 14.2) -/

namespace PlainMinRank

/-- In Theorem 14.2, (ii) implies (d). A square problem inside the third one gives the planted systems and the hinting circuits.
With these, the three problems give the pads. -/
theorem primitives_of_three_problems {𝒞 : Circuits} {level : Growth} (hard : ThreeProblemsAreHard 𝒞 level) :
    PrimitivesExist 𝒞 level := by
  have square : HardAtPowersOfTwo 𝒞 level (minRankAt 1 (297 / 299)) :=
    (hard.2.2.square 299 (WellInside.of_exponents (C := 365) 300 365 75 297) (by decide) (by norm_num)).atPowersOfTwo
  obtain ⟨h, hh, hints⟩ := hasHints_of_hardAt (x := 1) (y := 297 / 299) le_rfl (by norm_num)
  refine square.primitivesExist (ρ := 2000) (lam := 20) (g₀ := 21) le_rfl (by norm_num) (by norm_num) hh fun B hB => ?_
  have := (level.isRegime 𝒞 hB).coarser hh
  exact pads_of_three_problems (hints _ (level.isRegime 𝒞 hB) (square.hardAt hB)) fun _ => hard.in_coarser hB hh

end PlainMinRank
