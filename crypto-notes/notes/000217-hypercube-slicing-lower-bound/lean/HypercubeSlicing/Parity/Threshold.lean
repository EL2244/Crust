import HypercubeSlicing.Background.Hyperplanes

/-! # Elementary facts about threshold functions and parity -/

namespace HypercubeSlicing

open Finset Cube Complexity

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem parityOf_eq (x : Vertex ι) : parityOf x = decide (Odd (hammingNorm x)) := by rw [hammingNorm_eq_card, parityOf]

theorem isThreshold_const (b : Bool) : IsThreshold fun _ : Vertex ι => b :=
  ⟨⟨0, if b then 0 else 1⟩, fun x => by cases b <;> simp [Hyperplane.eval]⟩

/-- **No hyperplane separates the two diagonals of a square.** Here each coordinate is constant along one of the two
pairs of opposite sides, so that the diagonals `a d` and `b c` have the same midpoint. -/
theorem IsThreshold.diagonals {f : Vertex ι → Bool} (hf : IsThreshold f) {a b c d : Vertex ι}
    (square : ∀ i, (b i = a i ∧ d i = c i) ∨ (c i = a i ∧ d i = b i)) (first : f a = f d) (second : f b = f c) :
    f a = f b := by
  obtain ⟨ℓ, side⟩ := hf
  have midpoint : ℓ.eval a + ℓ.eval d = ℓ.eval b + ℓ.eval c := by
    simp only [Hyperplane.eval, sub_add_sub_comm, ← sum_add_distrib]
    refine congrArg (· - _) (sum_congr rfl fun i _ => ?_)
    obtain ⟨h, h'⟩ | ⟨h, h'⟩ := square i
    · rw [h, h']
    · rw [h, h', add_comm]
  rw [Bool.eq_iff_iff, side, side] at *
  constructor <;> intro above <;> by_contra below
  · linarith [first.1 above, not_le.1 below, not_le.1 (mt second.2 below)]
  · linarith [second.1 above, not_le.1 below, not_le.1 (mt first.2 below)]

variable [DecidableEq ι]

/-- Parity changes along every edge. -/
theorem parityOf_flipAt (i : ι) (x : Vertex ι) : parityOf (flipAt i x) = !parityOf x := by
  simp only [parityOf_eq, ← decide_not, decide_eq_decide, Nat.odd_iff]
  have := hammingNorm_flipAt i x
  omega

/-- A threshold function remains one if each of its arguments is replaced by a variable or by a constant. -/
theorem IsThreshold.subst {f : Vertex κ → Bool} (hf : IsThreshold f) (F : Vertex ι → Vertex κ)
    (wiring : ∀ k, (∃ i, ∀ x, F x k = x i) ∨ ∃ b, ∀ x, F x k = b) : IsThreshold fun x => f (F x) := by
  obtain ⟨ℓ, side⟩ := hf
  obtain ⟨ℓ', same⟩ := ℓ.exists_subst F wiring
  exact ⟨ℓ', fun x => by rw [same, side]⟩

theorem isThreshold_apply (i : ι) : IsThreshold fun x : Vertex ι => x i :=
  have bit : IsThreshold fun y : Vertex Unit => y () :=
    ⟨⟨fun _ => 1, 1⟩, fun y => by cases h : y () <;> simp [Hyperplane.eval, h, -sum_boole]⟩
  bit.subst (fun x _ => x i) fun _ => .inl ⟨i, fun _ => rfl⟩

/-- Some hyperplane slices exactly the edges along which a threshold function changes. -/
theorem IsThreshold.exists_hyperplane {f : Vertex ι → Bool} (hf : IsThreshold f) :
    ∃ ℓ : Hyperplane ι, ∀ x i, ℓ.Slices x i ↔ f (flipAt i x) ≠ f x := by
  obtain ⟨ℓ, side⟩ := hf
  obtain ⟨ℓ', nudged⟩ := ℓ.exists_nudge
  have strict (x : Vertex ι) : (0 < ℓ'.eval x ↔ f x = true) ∧ (ℓ'.eval x < 0 ↔ ¬f x = true) := by
    rw [side]
    obtain h | h := le_or_gt 0 (ℓ.eval x)
    · simp [h, (nudged x).1 h, ((nudged x).1 h).le]
    · simp [h.not_ge, (nudged x).2 h, ((nudged x).2 h).le]
  refine ⟨ℓ', fun x i => ?_⟩
  simp only [Hyperplane.Slices, mul_neg_iff, strict]
  cases f x <;> simp

end HypercubeSlicing
