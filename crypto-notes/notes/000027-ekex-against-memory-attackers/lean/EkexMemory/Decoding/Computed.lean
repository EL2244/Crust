import EKEX.DirectProduct.Noise
import EkexMemory.Definitions.Decoding

/-!
# The number δ₀

Let Y be the distance of the true vector from the samples, and U that of any one wrong vector. Both are sums of 63360
independent Lee weights. The paper's δ₀ is the mean, over u drawn as Y, of min(1, (53⁴ - 1) Pr[U ≤ u]). The kernel computes
the tails of Y and U, and we bound this increasing function of u by a staircase of 300 steps.
-/

namespace EkexMemory
open EKEX Threshold PackedLaw

/-- A staircase has the height `level θ` below `θ` and rises at `θ` and at each of the later points, in the end to 1. This
is the sum of its rises, each times the probability `tail` of getting that far. -/
def rises (level tail : ℕ → ℚ) : ℕ → List ℕ → ℚ
  | θ, [] => max 0 (1 - level θ) * tail θ
  | θ, θ' :: later => max 0 (level θ' - level θ) * tail θ + rises level tail θ' later

/-- The mean of a function is at most that of a staircase above it. -/
theorem ex_le_staircase {Y : Law ℕ} {g : ℕ → ℝ} {level tail : ℕ → ℚ} (one : ∀ u, g u ≤ 1)
    (below : ∀ θ, ∀ u < θ, g u ≤ level θ) (rare : ∀ θ, Y.pr (θ ≤ ·) ≤ tail θ) (θ : ℕ) (later : List ℕ) :
    Y.ex g ≤ (level θ + rises level tail θ later : ℚ) := by
  have step (θ : ℕ) (c : ℝ) : (Y.ex fun u => max 0 (g u - level θ)) ≤
      max 0 (c - level θ) * tail θ + Y.ex fun u => max 0 (g u - c) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (rare θ) (le_max_left _ _)) le_rfl)
    rw [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_add]
    refine Y.ex_mono fun u => ?_
    split_ifs with far
    · exact max_le (by positivity) (by linarith [le_max_right 0 (c - level θ), le_max_right 0 (g u - c)])
    · exact max_le (by positivity) (by linarith [below θ u (not_le.mp far), le_max_left 0 (g u - c)])
  have excess : (Y.ex fun u => max 0 (g u - level θ)) ≤ rises level tail θ later := by
    induction later generalizing θ with
    | nil =>
      have := Y.ex_le_const fun u => max_le le_rfl (sub_nonpos.mpr (one u))
      push_cast [rises]
      linarith [step θ 1]
    | cons θ' later ih =>
      push_cast [rises]
      linarith [step θ (level θ'), ih θ']
  have := Y.ex_mono fun u => le_max_right 0 (g u - level θ)
  rw [Law.ex_sub, Law.ex_const] at this
  push_cast
  linarith

/-- The law of Y. Half the noise of a sample is I + 2I' - 1037, and -1037 is 23 modulo 53. -/
noncomputable def trueDistance : Law ℕ := ((weightedHeads 2010 32).map fun k : ℕ => lee (k + 23 : ZMod 53)).sumIid 63360

/-- The law of U. -/
noncomputable def wrongDistance : Law ℕ := (law (lee (p := 53))).sumIid 63360

def trueTable : PackedLaw :=
  ((((uniform fun b : Bool => b.toNat).sumIid 2010).add ((uniform fun b : Bool => 2 * b.toNat).sumIid 32)).map
    fun k : ℕ => lee (k + 23 : ZMod 53)).sumIid 63360

def wrongTable : PackedLaw := (uniform (lee (p := 53))).sumIid 63360

theorem trueTable_below : trueTable.Below trueDistance := by
  unfold trueTable trueDistance weightedHeads
  exact ((((below_uniform _).sumIid _).add ((below_uniform _).sumIid _)).map _).sumIid _

theorem wrongTable_below : wrongTable.Below wrongDistance := by
  unfold wrongTable wrongDistance
  exact (below_uniform _).sumIid _

/-- δ₀ is at most δ / 2 = 0.00226. -/
theorem ex_unionBound_le : (trueDistance.ex fun u => min 1 ((53 ^ 4 - 1) * wrongDistance.pr (· ≤ u))) ≤ 0.00226 := by
  refine (ex_le_staircase (level := fun θ => (53 ^ 4 - 1) * wrongTable.lowerTail θ) (tail := trueTable.upperTail)
    (fun _ => min_le_left _ _) (fun θ u lt => ?_) (fun θ => trueTable_below.pr_ge_le θ le_rfl)
    825692 ((List.range 300).map fun j => 825704 + 12 * j)).trans ?_
  · have := (wrongDistance.pr_mono fun v (le : v ≤ u) => le.trans_lt lt).trans (wrongTable_below.pr_lt_le θ le_rfl)
    refine (min_le_right _ _).trans ?_
    generalize wrongTable.lowerTail θ = bound at this
    push_cast
    linarith
  · refine le_trans (Rat.cast_le.mpr (?_ : _ ≤ (226 / 100000 : ℚ))) (by norm_num)
    decide +kernel

end EkexMemory
