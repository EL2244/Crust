import Majority.Background.Segments
import Majority.Slack

/-!
# How much Φ is left at each level of a formula

The mass at the level l is the sum of Φ over the l-maximal subformulas. It is at most the size of the formula, and it
falls as l grows. What it loses between two levels is the total slack of the gates in that band.
-/

namespace Majority
open Complexity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s l l' : ℝ} (F : DeMorganFormula ι)

/-- The sum of Φ over the l-maximal subformulas. -/
noncomputable def mass (l : ℝ) (F : DeMorganFormula ι) : ℝ := sumMaximal l (fun H => Φ H.eval) F

/-- The part of the mass that is in subformulas larger than `s`. -/
noncomputable def massAbove (s l : ℝ) (F : DeMorganFormula ι) : ℝ :=
  sumMaximal l (fun H => if s < H.size then Φ H.eval else 0) F

theorem Φ_le_size : Φ F.eval ≤ F.size := (Φ_le_L _).trans (Nat.cast_le.2 (L_le_size F))

theorem Φ_le_mass : Φ F.eval ≤ mass l F := by
  unfold mass
  induction F with
  | const | lit => rfl
  | and F G hF hG => rw [sumMaximal]; split_ifs; exacts [le_rfl, (isMeasure_Φ.and_le _ _).trans (add_le_add hF hG)]
  | or F G hF hG => rw [sumMaximal]; split_ifs; exacts [le_rfl, (isMeasure_Φ.or_le _ _).trans (add_le_add hF hG)]

theorem mass_nonneg : 0 ≤ mass l F := (isMeasure_Φ.nonneg _).trans (Φ_le_mass F)

theorem mass_le_size : mass l F ≤ F.size := (sumMaximal_mono F Φ_le_size).trans_eq (sumMaximal_size F)

/-- **Corollary 10.6.** The slack of a band is not negative. -/
theorem mass_anti (h : l ≤ l') : mass l' F ≤ mass l F :=
  (sumMaximal_mono F fun H => Φ_le_mass H).trans_eq (sumMaximal_sumMaximal F h)

theorem massAbove_nonneg : 0 ≤ massAbove s l F := by
  refine le_of_eq_of_le ?_ (sumMaximal_mono F (w := fun H => 0 * Φ H.eval) fun H => ?_)
  · rw [sumMaximal_const_mul, zero_mul]
  · split_ifs <;> simp [isMeasure_Φ.nonneg]

theorem massAbove_le_size : massAbove s l F ≤ F.size :=
  (sumMaximal_mono F fun H => by split_ifs <;> simp [isMeasure_Φ.nonneg]).trans (mass_le_size F)

end Majority
