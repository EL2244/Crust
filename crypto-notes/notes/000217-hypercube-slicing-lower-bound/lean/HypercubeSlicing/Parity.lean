import HypercubeSlicing.Slicing
import HypercubeSlicing.Parity.Threshold

/-!
# The proof of Corollary 4.1

If few gates of the first layer depend on `xᵢ`, then Theorem 1.1(b) finds a square, in directions `i` and `j`, on which none
of them depends on `xⱼ`. On that square every argument of the output gate depends on at most one of the two bits. So the
output gate cannot separate the two diagonals, as parity does.
-/

namespace HypercubeSlicing

open Finset Real Cube Complexity

variable {n : ℕ} {γ : Type} [Fintype γ]

/-- Theorem 1.1(b) for threshold functions: if there are few of them, they are all constant on some edge. -/
theorem exists_constant_edge (hn : 3 ≤ n) {f : γ → Vertex (Fin n) → Bool} (threshold : ∀ g, IsThreshold (f g))
    (few : Fintype.card γ < (n : ℝ) / (49 * ⌈logb 2 n⌉₊)) : ∃ x j, ∀ g, f g (flipAt j x) = f g x := by
  choose ℓ slices using fun g => (threshold g).exists_hyperplane
  by_contra! changes
  refine few.not_ge (many_hyperplanes_needed n _ (ℓ ∘ (Fintype.equivFin γ).symm) hn fun x j => ?_)
  obtain ⟨g, hg⟩ := changes x j
  exact ⟨Fintype.equivFin γ g, by simpa [slices] using hg⟩

/-- If the output gate reads only the first layer, this already bounds the gates, whatever function the output gate is. -/
theorem many_gates_determine_parity (hn : 3 ≤ n) {f : γ → Vertex (Fin n) → Bool} (threshold : ∀ g, IsThreshold (f g))
    (top : (γ → Bool) → Bool) (correct : ∀ x, (top fun g => f g x) = parityOf x) :
    (n : ℝ) / (49 * ⌈logb 2 n⌉₊) ≤ Fintype.card γ := by
  by_contra! few
  obtain ⟨x, j, constant⟩ := exists_constant_edge hn threshold few
  simpa [constant, correct, parityOf_flipAt] using correct (flipAt j x)

/-- In general, we look for an edge on which the functions are constant both with `xᵢ` set to 0 and with `xᵢ` set to 1.
They are then constant on two opposite sides of a square. -/
theorem exists_square (hn : 3 ≤ n) {f : γ → Vertex (Fin (n + 1)) → Bool} (threshold : ∀ g, IsThreshold (f g))
    (few : Fintype.card γ < (n : ℝ) / (98 * ⌈logb 2 n⌉₊)) (i : Fin (n + 1)) :
    ∃ x, ∃ j ≠ i, ∀ g, f g (flipAt j x) = f g x ∧ f g (flipAt j (flipAt i x)) = f g (flipAt i x) := by
  let face (b : Bool) (y : Vertex (Fin n)) : Vertex (Fin (n + 1)) := i.insertNth b y
  have across (y) : flipAt i (face false y) = face true y := by
    funext k
    induction k using i.succAboveCases <;> simp [face, flipAt_apply, -flipAt_self]
  have along (b y j) : flipAt (i.succAbove j) (face b y) = face b (flipAt j y) := by
    funext k
    induction k using i.succAboveCases <;> simp [face, flipAt_apply]
  have restricted (p : γ × Bool) : IsThreshold fun y => f p.1 (face p.2 y) :=
    (threshold p.1).subst _ <| i.succAboveCases (.inr ⟨p.2, by simp [face]⟩) fun j => .inl ⟨j, by simp [face]⟩
  obtain ⟨y, j, constant⟩ := exists_constant_edge hn restricted <| by
    rw [Fintype.card_prod, Fintype.card_bool]
    rw [div_mul_eq_div_div_swap] at few ⊢
    push_cast
    linarith
  refine ⟨face false y, i.succAbove j, i.succAbove_ne j, fun g => ?_⟩
  rw [across, along, along]
  exact ⟨constant (g, false), constant (g, true)⟩

/-- **Corollary 4.1.** -/
theorem every_bit_feeds_many_gates : EveryBitFeedsManyGates := by
  classical
  intro n m f top negated hn threshold top_threshold correct i
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  replace hn : 3 ≤ n := by omega
  by_contra! few
  obtain ⟨x, j, distinct, constant⟩ := exists_square hn (fun g : {g // DependsOnBit (f g) i} => threshold g) (i := i) <| by
    rw [Fintype.card_subtype]
    refine few.trans_le (div_le_div₀ n.cast_nonneg (by simp) ?_ ?_)
    · exact mul_pos (by norm_num) (Nat.cast_pos.2 (Nat.zero_lt_two.trans_le (two_le_ceil_log hn)))
    · have := Nat.ceil_mono (logb_natCast_le_logb_natCast one_le_two n.le_succ)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 this) (by norm_num)
  let wires (y : Vertex (Fin (n + 1))) := Sum.elim y fun g => f g y
  have square (k) : (wires (flipAt j x) k = wires x k ∧ wires (flipAt j (flipAt i x)) k = wires (flipAt i x) k) ∨
      (wires (flipAt i x) k = wires x k ∧ wires (flipAt j (flipAt i x)) k = wires (flipAt j x) k) := by
    obtain k | g := k
    · by_cases h : k = j <;> simp [wires, flipAt_apply, h, distinct, -flipAt_self]
    · by_cases depends : DependsOnBit (f g) i
      · exact .inl (constant ⟨g, depends⟩)
      · have ignores (y) : f g (flipAt i y) = f g y := not_not.1 depends fun _ h => flipAt_of_ne h y
        exact .inr ⟨ignores x, flipAt_comm i j x ▸ ignores (flipAt j x)⟩
  simpa [wires, correct, parityOf_flipAt] using top_threshold.diagonals square

end HypercubeSlicing
