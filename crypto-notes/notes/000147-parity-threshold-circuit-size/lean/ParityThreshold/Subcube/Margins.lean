import ParityThreshold.Threshold

/-!
# Margins

The margin of a gate at an input is the distance from its weighted sum to its threshold. Bits that cannot together use up
the margin can be left free.
-/

noncomputable section

namespace ParityThreshold

open Finset

/-- A gate with weights `w`, and with a threshold `c` that no input meets exactly. -/
structure StrictGate (ι : Type) [Fintype ι] where
  w : ι → ℝ
  c : ℝ
  strict : ∀ x, weightedSum w x ≠ c

variable {ι : Type} [Fintype ι]

namespace StrictGate

variable (G : StrictGate ι) (x : ι → Bool)

/-- The weighted sum minus the threshold. Its absolute value is the *margin*. -/
def ℓ : ℝ := weightedSum G.w x - G.c

/-- The share of the margin at `x` that a flip of bit `i` could use up. -/
def share (i : ι) : ℝ := |G.w i| / |G.ℓ x|

theorem margin_pos : 0 < |G.ℓ x| := abs_pos.2 (sub_ne_zero.2 (G.strict x))

theorem sq_pos : 0 < G.ℓ x ^ 2 := sq_abs (G.ℓ x) ▸ pow_pos (G.margin_pos x) 2

theorem share_nonneg (i : ι) : 0 ≤ G.share x i := div_nonneg (abs_nonneg _) (abs_nonneg _)

theorem degreeLE : Cube.DegreeLE G.ℓ 1 := (degreeLE_weightedSum G.w).sub (Cube.degreeLE_const G.c 1)

theorem abs_flipAt_sub [DecidableEq ι] (i : ι) : |G.ℓ (Cube.flipAt i x) - G.ℓ x| = |G.w i| := by
  rw [ℓ, ℓ, sub_sub_sub_cancel_right, abs_weightedSum_flipAt]

/-- If the shares of the free bits add up to less than one, the gate is constant on the subcube. -/
theorem same_sign {S : Finset ι} (h : ∑ i ∈ S, G.share x i < 1) {y : ι → Bool} (hy : y ∈ subcube x S) :
    0 < G.ℓ y ↔ 0 < G.ℓ x := by
  simp only [share] at h
  rw [← sum_div, div_lt_one (G.margin_pos x)] at h
  have close : |G.ℓ y - G.ℓ x| < |G.ℓ x| :=
    (congrArg abs (sub_sub_sub_cancel_right _ _ _)).trans_lt ((abs_weightedSum_sub_le G.w hy).trans_lt h)
  grind

end StrictGate

/-- Every threshold function has such a gate: lower its threshold slightly. -/
theorem IsThreshold.exists_strictGate {f : (ι → Bool) → Bool} (hf : IsThreshold f) :
    ∃ G : StrictGate ι, ∀ x, f x = true ↔ 0 < G.ℓ x := by
  obtain ⟨w, c, hf⟩ := hf
  -- Go half way down to the largest sum that fails the test.
  let below (x : ι → Bool) : ℝ := if weightedSum w x < c then weightedSum w x else c - 1
  obtain ⟨y, hy⟩ := Finite.exists_max below
  have gap : below y < c := by simp only [below]; split_ifs <;> linarith
  have apart (x) : weightedSum w x ≤ below y ∨ c ≤ weightedSum w x :=
    (lt_or_ge _ c).imp_left fun h => (ite_eq_left h).ge.trans (hy x)
  refine ⟨⟨w, (below y + c) / 2, fun x _ => by rcases apart x with h | h <;> linarith⟩, fun x => ?_⟩
  simp only [hf, StrictGate.ℓ]
  rcases apart x with h | h <;> constructor <;> intro <;> linarith

end ParityThreshold
