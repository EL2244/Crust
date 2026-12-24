import Majority.Slack.Measure
import Majority.Background.FormulaSize

/-!
# Common edges and bad faces add to the slack

Lemma 10.4, and with it the subadditivity of Φ.

At a point where f and g are both 0, let u variables be private to f and v private to g. Then (u - v)² is a sum over the
faces at the point, and a mixed face enters it with the sign minus. So a mixed face, where the AND gains, can be charged
to this square, and on every other face the AND loses at least what the square needs.
-/

namespace Majority
open Finset

variable {ι : Type} [DecidableEq ι]

namespace Slack

/-- The edge at `x` in the direction `i` is sensitive for both functions. -/
def Common (f g : BoolFn ι) (i : ι) (x : ι → Bool) : Prop := f (flipAt i x) ≠ f x ∧ g (flipAt i x) ≠ g x

/-- `f` is 1 at `x`, and 0 at the other three corners of the face. -/
def Peak (f : BoolFn ι) (i j : ι) (x : ι → Bool) : Prop :=
  f x = true ∧ f (flipAt i x) = false ∧ f (flipAt j x) = false ∧ f (flipAt j (flipAt i x)) = false

/-- **Definition 10.3(ii).** One function has a peak at `x`, and the other is 0 there and hides it. -/
def Bad (f g : BoolFn ι) (i j : ι) (x : ι → Bool) : Prop := Peak f i j x ∧ g x = false ∨ Peak g i j x ∧ f x = false

theorem Bad.ne {f g : BoolFn ι} {i j x} (h : Bad f g i j x) : i ≠ j := by
  rintro rfl; simp only [Bad, Peak, flipAt_flipAt] at h; grind

theorem Bad.swap {f g : BoolFn ι} {i j x} (h : Bad f g i j x) : Bad f g j i x := by
  simp only [Bad, Peak, flipAt_comm i j] at h ⊢; grind

instance (f g : BoolFn ι) (i x) : Decidable (Common f g i x) := inferInstanceAs (Decidable (_ ∧ _))
instance (f : BoolFn ι) (i j x) : Decidable (Peak f i j x) := inferInstanceAs (Decidable (_ ∧ _))
instance (f g : BoolFn ι) (i j x) : Decidable (Bad f g i j x) := inferInstanceAs (Decidable (_ ∨ _))

/-- Where both functions are 0, this is 1 if `i` is private to `f` and -1 if it is private to `g`. Its sum is u - v. -/
def privateSign (f g : BoolFn ι) (i : ι) (x : ι → Bool) : ℤ :=
  bif f x || g x then 0 else (f (flipAt i x)).toNat - (g (flipAt i x)).toNat

/-- The account of one face, inequality (10.4). It involves only the eight values of the functions at the corners. -/
theorem face_inequality (f g : BoolFn ι) (i j : ι) (x : ι → Bool) :
    cornerProducts (privateSign f g) i j x +
      (if Common f g i x then 1 else 0) * (if Common f g j x then 1 else 0) + (if Bad f g i j x then 1 else 0) +
      secondDifference (fun x => f x && g x) i j x ≤ secondDifference f i j x + secondDifference g i j x := by
  obtain ⟨f₀, f₁, f₂, f₃, hf⟩ : ∃ f₀ f₁ f₂ f₃,
      f x = f₀ ∧ f (flipAt i x) = f₁ ∧ f (flipAt j x) = f₂ ∧ f (flipAt j (flipAt i x)) = f₃ := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨g₀, g₁, g₂, g₃, hg⟩ : ∃ g₀ g₁ g₂ g₃,
      g x = g₀ ∧ g (flipAt i x) = g₁ ∧ g (flipAt j x) = g₂ ∧ g (flipAt j (flipAt i x)) = g₃ := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  simp only [cornerProducts, List.map, privateSign, Common, Bad, Peak, secondDifference, flipAt_comm i j, flipAt_flipAt,
    hf, hg]
  clear hf hg
  revert f₀ f₁ f₂ f₃ g₀ g₁ g₂ g₃
  decide +kernel

variable [Fintype ι]

/-- μ(x), the number of common edges at `x`. -/
def commonEdges (f g : BoolFn ι) (x : ι → Bool) : ℝ := ∑ i, if Common f g i x then 1 else 0

/-- The number of faces that are bad at `x`. -/
noncomputable def badFaces (f g : BoolFn ι) (x : ι → Bool) : ℝ := (∑ i, ∑ j, if Bad f g i j x then 1 else 0) / 2

theorem commonEdges_nonneg (f g : BoolFn ι) (x : ι → Bool) : 0 ≤ commonEdges f g x := by
  unfold commonEdges; positivity

theorem badFaces_nonneg (f g : BoolFn ι) (x : ι → Bool) : 0 ≤ badFaces f g x := by
  unfold badFaces; positivity

/-- **Lemma 10.4.** -/
theorem patterns_le_slack (f g : BoolFn ι) :
    ((unif (ι → Bool)).ex fun x => commonEdges f g x ^ 2) + 2 * (unif (ι → Bool)).ex (badFaces f g) ≤
      2 * (Φ f + Φ g - Φ fun x => f x && g x) := by
  have square : 0 ≤ (unif (ι → Bool)).ex fun x => ∑ i, ∑ j, (cornerProducts (privateSign f g) i j x : ℝ) := by
    rw [ex_sum_cornerProducts]
    exact mul_nonneg (by norm_num) (Law.ex_nonneg _ _ fun _ => sq_nonneg _)
  have h := (unif (ι → Bool)).ex_mono fun x => sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    (Int.cast_le (R := ℝ)).2 (face_inequality f g i j x)
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_natCast, sum_add_distrib,
    Law.ex_add, ← sum_mul_sum] at h
  unfold commonEdges badFaces Φ
  simp only [sq, Law.ex_div_const]
  linarith

end Slack

variable [Fintype ι]

/-- **Corollary 10.6.** Φ is subadditive. -/
theorem isMeasure_Φ : IsMeasure (Φ : BoolFn ι → ℝ) where
  const := Φ_const
  not := Φ_not
  and_le f g := by
    linarith [Slack.patterns_le_slack f g, (unif (ι → Bool)).ex_nonneg _ (Slack.badFaces_nonneg f g),
      (unif (ι → Bool)).ex_nonneg _ fun x => sq_nonneg (Slack.commonEdges f g x)]

/-- **Corollary 10.6.** -/
theorem Φ_le_L (f : BoolFn ι) : Φ f ≤ L f := isMeasure_Φ.le_L (fun i => (Φ_variable i).le) f

end Majority
