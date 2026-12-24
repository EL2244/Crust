import OilAndVinegar.Background.Uniform
import OilAndVinegar.Mosaic.Code

/-!
# Heights in a box (Sections 3.1 and 7.2, Figure 2)

Stand the box `{0, …, M - 1} ^ d` on a corner, with the corner that the word `w` points to at the top. Almost all points
have a height near zero. A step from `u` to `u + w - w'` climbs in every place where the two words differ. So if they
are far apart, the step starts exceptionally low or ends exceptionally high.
-/

noncomputable section
namespace OilAndVinegar.Mosaic
open Finset Real

/-- The box `{0, …, M - 1} ^ d`. -/
abbrev Box (M d : ℕ) : Type := Fin d → Fin M

variable {M d : ℕ} {w w' : Word d} {u u' : Box M d}

/-- The point `u + w`, in a box that is larger by one. -/
def shift (w : Word d) (u : Box M d) : Box (M + 1) d := fun r => if w r then (u r).succ else (u r).castSucc

theorem val_shift (w : Word d) (u : Box M d) (r : Fin d) : (shift w u r : ℕ) = u r + (w r).toNat := by
  cases bit : w r <;> simp [shift, bit]

@[simp] theorem shift_inj : shift w u = shift w u' ↔ u = u' := by
  simp [funext_iff, Fin.ext_iff, val_shift]

/-- Twice the distance of a digit from the center, with the sign `+` if the word has a 1 there. -/
def digitHeight (bit : Bool) (x : Fin M) : ℤ := if bit then 2 * x.val + 1 - M else M - 2 * x.val - 1

/-- Twice the height of a point, the paper's `2 φ(u)`. -/
def height (w : Word d) (u : Box M d) : ℤ := ∑ r, digitHeight (w r) (u r)

/-- The points that are low or high. -/
def exceptional (M : ℕ) (w : Word d) : Finset (Box M d) := {u | d ≤ 4 * |height w u|}

/-! ## A step between far words is a long climb -/

/-- The step from `u` to `u' = u + w - w'` climbs by the distance between the words. -/
theorem height_step (step : shift w' u' = shift w u) : height w u' = height w u + 2 * hammingDist w w' := by
  simp only [height, hammingDist_eq_sum, Nat.cast_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have digit : u' r + (w' r).toNat = u r + (w r).toNat := by rw [← val_shift, ← val_shift, step]
  revert digit
  cases w r <;> cases w' r <;> simp [digitHeight] <;> omega

theorem exceptional_of_step (far : Far w w') (step : shift w' u' = shift w u) :
    u ∈ exceptional M w ∨ u' ∈ exceptional M w := by
  have climb := height_step step
  have low := neg_abs_le (height w u)
  have high := le_abs_self (height w u')
  simp only [exceptional, mem_filter, mem_univ, true_and]
  omega

/-! ## Few points are exceptional -/

theorem abs_digitHeight_le (bit : Bool) (x : Fin M) : |digitHeight bit x| ≤ M := by
  rw [abs_le, digitHeight]
  split_ifs <;> omega

/-- Turning the digits upside down shows that their mean height is zero. -/
theorem ex_digitHeight [NeZero M] (bit : Bool) : ((unif (Fin M)).ex fun x => digitHeight bit x) = 0 := by
  have upside_down (x : Fin M) : digitHeight bit x.rev = -digitHeight bit x := by
    simp only [digitHeight, Fin.val_rev]
    split_ifs <;> omega
  have same := ex_unif_comp (law_eq_unif_of_inverse (f := Fin.rev) Fin.rev Fin.rev_rev Fin.rev_rev)
    fun x : Fin M => digitHeight bit x
  simp only [upside_down, Int.cast_neg, Law.ex_neg] at same
  linarith

/-- Hoeffding's bound on the low and the high points. -/
theorem card_exceptional_le [NeZero M] (w : Word d) : #(exceptional M w) ≤ 2 * exp (-d / (32 * M ^ 2)) * M ^ d := by
  have M_pos : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hoeffding := Law.hoeffding_centered_abs (t := d / 4) (fun _ : Fin d => unif (Fin M)) univ
    (fun r x => digitHeight (w r) x) (c := fun _ => M) (v := d * M ^ 2) (fun r _ => ex_digitHeight (w r))
    (fun r _ x => by exact_mod_cast abs_digitHeight_le (w r) x) (by simp) (by positivity)
  have exponent : -((d / 4 : ℝ) ^ 2 / (2 * (d * M ^ 2))) = -d / (32 * M ^ 2) := by
    rcases eq_or_ne (d : ℝ) 0 with zero | nonzero
    · simp [zero]
    · field_simp
      norm_num
  rw [exponent, ← unif_pi] at hoeffding
  have fraction : (unif (Box M d)).pr (· ∈ exceptional M w) ≤ 2 * exp (-d / (32 * M ^ 2)) := by
    refine (Law.pr_mono _ fun u mem => ?_).trans hoeffding
    have large : (d : ℝ) ≤ 4 * |(height w u : ℝ)| := by exact_mod_cast (mem_filter.1 mem).2
    rw [height, Int.cast_sum] at large
    linarith
  rwa [pr_unif_mem, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, div_le_iff₀ (pow_pos M_pos d)]
    at fraction

/-- The number of exceptional points, for the worst word. -/
def exceptionalCount (M d : ℕ) : ℕ := univ.sup fun w : Word d => #(exceptional M w)

theorem card_exceptional_le_count (w : Word d) : #(exceptional M w) ≤ exceptionalCount M d :=
  le_sup (f := fun w : Word d => #(exceptional M w)) (mem_univ w)

theorem exceptionalCount_le (M d : ℕ) [NeZero M] : exceptionalCount M d ≤ 2 * exp (-d / (32 * M ^ 2)) * M ^ d := by
  obtain ⟨w, -, worst⟩ := exists_mem_eq_sup univ univ_nonempty fun w : Word d => #(exceptional M w)
  rw [exceptionalCount, worst]
  exact card_exceptional_le w

end OilAndVinegar.Mosaic
