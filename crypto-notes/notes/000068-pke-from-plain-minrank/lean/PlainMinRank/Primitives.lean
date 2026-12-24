import PlainMinRank.Primitives.Pads
import PlainMinRank.Primitives.PlantedAndHints

/-!
# The three primitives from MinRank (Lemmas 13.8 and 13.9)

Any hard point with at most `n` matrices gives the planted systems and the hinting circuits. So it is the common-support pads that
decide which hypotheses suffice.
-/

noncomputable section
namespace PlainMinRank
open Filter

variable {𝒞 : Circuits} {level : Growth} {x y z : ℝ} {ρ lam g₀ : ℕ}

/-- A hard point with at most `n` matrices, and pads of all shapes, give statement (d) of Theorem 7.1. The pads may use `q ^ h` as
their unit. -/
theorem HardAtPowersOfTwo.primitivesExist {h : ℕ} (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) (hx : x ≤ 1) (pos : 0 < y)
    (lt : y < 1) (hh : 0 < h) (pads : ∀ B, 0 < B → HasPadsOfAllShapes (coarser h (𝒞.regime B level.budgets)) ρ lam g₀) :
    PrimitivesExist 𝒞 level := by
  refine ⟨.ofRank ρ lam pos lt, fun B hB => Growth.holds_of_eventually ?_⟩
  filter_upwards [hasCommonSupportPads_of_padsInRange lam.succ_pos (padsInRange_of_allShapes hh hB (pads _ (by positivity))),
    hard.plantedSystems (μ := (3 + y) / 2) (γ := (1 - y) / 8) hx pos (by linarith) (by linarith) (by linarith) hB,
    hard.hintingCircuits hx lt hB] with b pads planted hints
  exact ⟨pads, planted, hints⟩

/-- The same, when the pads are built from that point with the help of hinting circuits. -/
theorem HardAtPowersOfTwo.primitivesExist_of_pads (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) (hx : x ≤ 1) (pos : 0 < y)
    (lt : y < 1) (pads : ∀ l, Regime l → HardAt l x y → (∀ k, HasHints l (k + 3) k) → HasPadsOfAllShapes l ρ lam g₀) :
    PrimitivesExist 𝒞 level := by
  obtain ⟨h, hh, hints⟩ := hasHints_of_hardAt hx lt
  exact hard.primitivesExist hx pos lt hh fun B hB =>
    pads _ ((level.isRegime 𝒞 hB).coarser hh) ((hard.hardAt hB).coarser hh) (hints _ (level.isRegime 𝒞 hB) (hard.hardAt hB))

/-- **Lemma 13.9, for MinRank.** One hard point with few matrices gives the three primitives. -/
theorem primitives_of_fewMatrices (point : FewMatrices x y) (hard : HardAtPowersOfTwo 𝒞 level (minRankAt x y)) :
    PrimitivesExist 𝒞 level := by
  obtain ⟨ρ, lam, g₀, pads⟩ := pads_of_fewMatrices point
  obtain ⟨hx, hy, few, below⟩ := point
  exact hard.primitivesExist_of_pads few.le hy (by linarith) fun l regime hard _ => pads l regime hard

/-- **Lemma 13.9, for support learning:** statement (a) of Theorem 7.1 implies (d). -/
theorem primitives_of_supportLearning (hx : 0 < x) (few : x < 1) (pos : 0 < y) (lt : y < 1) (many : x / 2 < z)
    (hard : HardAtPowersOfTwo 𝒞 level (supportLearningAt x y z)) : PrimitivesExist 𝒞 level := by
  obtain ⟨ρ, lam, g₀, pads⟩ := pads_of_supportLearning hx few lt many
  refine hard.one_codeword.primitivesExist (ρ := ρ) (lam := lam) (g₀ := g₀) few.le pos lt one_pos fun B hB => ?_
  rw [coarser_one]
  exact pads _ (level.isRegime 𝒞 hB) (hard.supportHardAt hB)

end PlainMinRank
