import Majority.Background.MonotoneSize

/-!
# Mixed faces

For two monotone functions, a variable private to each spans a mixed face, whether we start at the bottom or at the top.
This file is the only part of the proof of Lemma 6.2 that uses monotonicity.
-/

namespace Majority.Moment
open Finset

variable {ι : Type} [DecidableEq ι] {f g : BoolFn ι} {i j : ι} {x z : ι → Bool}

/-- **Definition 6.1.** On the face at `z` in the directions `i` and `j`, the pair `(f, g)` takes all four values. The
bottom is `z`, and the top is the opposite corner. -/
structure Mixed (f g : BoolFn ι) (z : ι → Bool) (i j : ι) : Prop where
  bottom : f z = false ∧ g z = false
  left : f (flipAt i z) = true ∧ g (flipAt i z) = false
  right : f (flipAt j z) = false ∧ g (flipAt j z) = true
  top : f (flipAt j (flipAt i z)) = true ∧ g (flipAt j (flipAt i z)) = true

theorem Mixed.symm (h : Mixed f g z i j) : Mixed g f z j i :=
  ⟨h.bottom.symm, h.right.symm, h.left.symm, flipAt_comm i j z ▸ h.top.symm⟩

/-- A flip that takes `g` away from some value cannot take `f` to that value, even after another bit has been
flipped. -/
private theorem opposite_corner (hf : Monotone f) (hg : Monotone g) (hij : j ≠ i) (hj : g (flipAt j x) ≠ g x)
    (hi : f (flipAt i x) ≠ g x) : f (flipAt j (flipAt i x)) = f (flipAt i x) :=
  flipAt_of_monotone hf fun e => hj (flipAt_of_monotone hg (by rwa [← e, flipAt_of_ne hij] at hi))

variable [Fintype ι]

/-- **Definition 6.1.** The variables private to `f` at `x` are sensitive for `f` and not for `g`. -/
def privateTo (f g : BoolFn ι) (x : ι → Bool) : Finset ι := {i | f (flipAt i x) = (!f x) ∧ g (flipAt i x) = g x}

theorem mem_privateTo : i ∈ privateTo f g x ↔ f (flipAt i x) = (!f x) ∧ g (flipAt i x) = g x := by simp [privateTo]

open Classical in
/-- A sum over all mixed faces. -/
noncomputable def faceSum (f g : BoolFn ι) (φ : (ι → Bool) → ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ z, if Mixed f g z i j then φ z i j else 0

variable {φ ψ : (ι → Bool) → ι → ι → ℝ}

theorem faceSum_mono (h : ∀ z i j, Mixed f g z i j → φ z i j ≤ ψ z i j) : faceSum f g φ ≤ faceSum f g ψ :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun z _ => by split_ifs with m; exacts [h z i j m, le_rfl]

theorem faceSum_add_swap : faceSum f g (fun z i j => φ z i j + ψ z j i) = faceSum f g φ + faceSum g f ψ := by
  unfold faceSum
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  by_cases m : Mixed f g z i j
  · simp [m, m.symm]
  · simp [m, mt Mixed.symm m]

/-- From a point where `f` and `g` agree, flipping a private variable of each changes both. -/
private theorem flip_both (hf : Monotone f) (hg : Monotone g) (h : f x = g x) (hi : i ∈ privateTo f g x)
    (hj : j ∈ privateTo g f x) : f (flipAt j (flipAt i x)) = (!f x) ∧ g (flipAt j (flipAt i x)) = !g x := by
  rw [mem_privateTo] at hi hj
  have hij : j ≠ i := by rintro rfl; simp [hj.2] at hi
  exact ⟨(opposite_corner hf hg hij (by simp [hj.1]) (by simp [hi.1, h])).trans hi.1,
    flipAt_comm i j x ▸ (opposite_corner hg hf hij.symm (by simp [hi.1]) (by simp [hj.1, h])).trans hj.1⟩

private theorem sum_pairs (P : (ι → Bool) → Prop) [DecidablePred P] (S T : (ι → Bool) → Finset ι) :
    ∑ i, ∑ j, ∑ x, (if P x ∧ i ∈ S x ∧ j ∈ T x then φ x i j else 0) =
      ∑ x, if P x then ∑ i ∈ S x, ∑ j ∈ T x, φ x i j else 0 := by
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h, ite_and]

/-- The mixed faces, listed by their bottoms. -/
theorem faceSum_by_bottom (hf : Monotone f) (hg : Monotone g) : faceSum f g φ =
    ∑ z, if f z = false ∧ g z = false then ∑ i ∈ privateTo f g z, ∑ j ∈ privateTo g f z, φ z i j else 0 := by
  classical
  rw [← sum_pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => if_congr ⟨fun m => ?_, ?_⟩ rfl rfl
  · simp [mem_privateTo, m.bottom, m.left, m.right]
  · rintro ⟨h, hi, hj⟩
    exact ⟨h, by simpa [mem_privateTo, h] using hi, And.symm (by simpa [mem_privateTo, h] using hj),
      by simpa [h] using flip_both hf hg (h.1.trans h.2.symm) hi hj⟩

/-- The mixed faces, listed by their tops. -/
theorem faceSum_by_top (hf : Monotone f) (hg : Monotone g) (φ : (ι → Bool) → ℝ) :
    faceSum f g (fun z i j => φ (flipAt j (flipAt i z))) =
      ∑ x, if f x = true ∧ g x = true then ∑ _i ∈ privateTo f g x, ∑ _j ∈ privateTo g f x, φ x else 0 := by
  classical
  rw [← sum_pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← sum_flipAt i, ← sum_flipAt j]
  refine sum_congr rfl fun x _ => if_congr ⟨fun ⟨_, left, right, top⟩ => ?_, ?_⟩ (by simp) rfl
  · simp only [flipAt_comm j i, flipAt_flipAt] at left right top
    simp [mem_privateTo, left, right, top]
  · rintro ⟨h, hi, hj⟩
    exact ⟨by simpa [h, flipAt_comm j i] using flip_both hf hg (h.1.trans h.2.symm) hi hj,
      And.symm (by simpa [mem_privateTo, h] using hj), by simpa [mem_privateTo, h, flipAt_comm j i] using hi, by simpa using h⟩

/-- A variable that breaks `f` at the top of a mixed face still breaks it at the side, and there it is private. -/
theorem Mixed.sensitivity_top_le (m : Mixed f g z i j) (hf : Monotone f) (hg : Monotone g) :
    sensitivity f (flipAt j (flipAt i z)) ≤ #(privateTo f g (flipAt i z)) := by
  obtain ⟨-, side, -, top⟩ := m
  rw [← flipAt_flipAt j (flipAt i z)] at side
  conv_rhs => rw [← flipAt_flipAt j (flipAt i z)]
  generalize flipAt j (flipAt i z) = x at side top
  refine card_le_card fun k hk => ?_
  have breaks : f (flipAt k x) = false := by simpa [top] using hk
  have hjk : j ≠ k := by rintro rfl; simp [side] at breaks
  have stays_broken := opposite_corner hf hg hjk (x := x) (by simp [side, top]) (by simp [breaks, top])
  exact mem_privateTo.2 ⟨by rw [flipAt_comm, stays_broken, breaks, side.1]; rfl,
    opposite_corner hg hf hjk.symm (by simp [breaks, top]) (by simp [side, top])⟩

end Majority.Moment
