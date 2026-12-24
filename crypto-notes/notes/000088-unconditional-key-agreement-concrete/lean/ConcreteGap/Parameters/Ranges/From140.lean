import ConcreteGap.Parameters.LargeFamily
import ConcreteGap.Extraction.Codes.TwentySix

/-!
# Gap 1.25 from the size 2¹⁴⁰

From here on there is room everywhere, and one tower of 48 stages serves for all sizes. A range can reach only to about the square
of its first size, since the hash function takes `√C` steps. So nine ranges lead up to the size at which the formulas take over.
-/

noncomputable section
namespace ConcreteGap

/-- The hints for the criterion. -/
def roomyHints : Criterion.Hints :=
    { δmax := 1 / 5000000, redundancy := 1.021e-6, balance := ⟨1 / 2039385, 10⟩, absolute := ⟨1 / 3698009, 0⟩, idle
        := ⟨1 / 316228, 10⟩, takeover := 21,
      stages := [⟨1 / 9024, 11⟩, ⟨1 / 15708, 4⟩, ⟨1 / 15307, 12⟩, ⟨1 / 27635, 5⟩, ⟨1 / 20976, 14⟩, ⟨1 / 37259, 7⟩,
        ⟨1 / 26945, 16⟩, ⟨1 / 46949, 9⟩, ⟨1 / 33649, 17⟩, ⟨1 / 57607, 10⟩, ⟨1 / 41438, 19⟩, ⟨1 / 69852, 12⟩, ⟨1 /
        50663, 21⟩, ⟨1 / 84261, 14⟩, ⟨1 / 61715, 22⟩, ⟨1 / 101446, 15⟩, ⟨1 / 75053, 24⟩, ⟨1 / 122108, 17⟩, ⟨1 /
        91225, 26⟩, ⟨1 / 147081, 19⟩, ⟨1 / 110895, 27⟩, ⟨1 / 177363, 20⟩, ⟨1 / 134870, 29⟩, ⟨1 / 214170, 22⟩, ⟨1 /
        164139, 31⟩, ⟨1 / 258981, 23⟩, ⟨1 / 199913, 32⟩, ⟨1 / 313609, 25⟩, ⟨1 / 243680, 34⟩, ⟨1 / 380273, 27⟩, ⟨1 /
        297266, 35⟩, ⟨1 / 461697, 28⟩, ⟨1 / 362917, 37⟩, ⟨1 / 561223, 30⟩, ⟨1 / 443395, 39⟩, ⟨1 / 682958, 32⟩, ⟨1 /
        542102, 40⟩, ⟨1 / 831952, 33⟩, ⟨1 / 663224, 42⟩, ⟨1 / 1014411, 35⟩, ⟨1 / 811914, 44⟩, ⟨1 / 1237972, 37⟩, ⟨1
        / 994525, 45⟩, ⟨1 / 1512030, 38⟩, ⟨1 / 1218880, 47⟩, ⟨1 / 1848150, 40⟩, ⟨1 / 1494622, 49⟩, ⟨1 / 2260571,
        42⟩] }

/-- The range from `2 ^ low` to `2 ^ high`. -/
def roomy (low high : ℕ) : Range :=
  let d := 3 ^ (Nat.log 3 (high / 2 + 35) + 1)
  let hash : Hash := { F := .cyclotomic (27 * d), V := .cyclotomic (3 * d), f := 2, η := 2 * d, logC := (high - 40) * 631 / 1000 }
  { low := 2 ^ low, high := 2 ^ high, gap := 1.25, runs := 2 ^ (low - 44) / 119265,
    base :=
      { toLayout := tower 6 26 0, code := code26, lam := 4096, W := high + 100,
        stage _ := { maskField := .cyclotomic d, θ := 4, μ := 1, κ := 0, hash } },
    e := 3, Υ := 0, c := 0.123, Λ := 1.04e18, variance := 1e-12, S := 5.063,
    ν _ := 2 ^ 26, χ _ := 4122, E _ := 1e-6, hints := roomyHints }

/-- The parameters at all sizes from `2¹⁴⁰` on. -/
def parametersFrom140 : ℕ → Parameters :=
  [roomy 140 220, roomy 220 370, roomy 370 660, roomy 660 1230, roomy 1230 2350, roomy 2350 4550, roomy 4550 8900,
    roomy 8900 17500, roomy 17500 19683].foldr Range.andThen (Large.atSize code26)

/-- The criterion is the same for all of these ranges. -/
theorem roomy_criterion (low high : ℕ) : (roomy low high).criterion.Holds :=
  show (roomy 0 0).criterion.Holds by decide +kernel

set_option maxHeartbeats 2000000 in
/-- **Gap 1.25 at every size from `2¹⁴⁰` on.** -/
theorem gap_from140 (cuts : RandomCuts 0.123 1.04e18) : GapOn parametersFrom140 1.25 (2 ^ 140 ≤ ·) := by
  have extend {low high p} (passes : (roomy low high).Passes) (rest : GapOn p 1.25 (2 ^ high ≤ ·)) :
      GapOn ((roomy low high).andThen p) 1.25 (2 ^ low ≤ ·) := (passes.gapOn code26_isGood cuts).append rest
  have large {high} (last : 3 ^ 9 = high) : GapOn (Large.atSize code26) 1.25 (2 ^ high ≤ ·) :=
    Large.threshold_eq last ▸ Large.gapOn (c := 0.123) (Λ := 1.04e18) (S := 5.063) (ρ := 1.25) (hints := roomyHints)
      code26_isGood cuts (by decide +kernel)
  simp only [parametersFrom140, List.foldr_cons, List.foldr_nil]
  refine extend ?_ <| extend ?_ <| extend ?_ <| extend ?_ <| extend ?_ <| extend ?_ <| extend ?_ <| extend ?_ <|
    extend ?_ (large (by decide))
  all_goals
    constructor
    case criterion => apply roomy_criterion
    all_goals decide +kernel

end ConcreteGap
