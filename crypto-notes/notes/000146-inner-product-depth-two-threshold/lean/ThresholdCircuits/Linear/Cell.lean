import ThresholdCircuits.Linear.Splitting
import ThresholdCircuits.Linear.Short
import ThresholdCircuits.Networks.Plane
import ThresholdCircuits.Statements
import Shared.LinearAlgebra.Growth

/-!
# What a counterexample does for a cell of `N` crossings

In the terms that are not negligible, a fraction `θ` of the copies use a short network. This saves more than it costs to
tell the ends which copies these are, so each copy becomes shorter by 1 on average. This is the only place where the
counterexample to the theorem on crossings is opened.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Shared

namespace Crossing

variable (X : Crossing)

/-- The bits of the crossing. -/
abbrev Bit : Type := Fin X.n₁ ⊕ Fin X.n₂

/-- Leading all legs to the point where the wires meet costs as much as the crossing. -/
theorem exists_middle : ∃ p, len dist (loadOf fun e => (X.legs e, p)) = X.length := by
  obtain ⟨p, first, second⟩ := X.meet
  refine ⟨p, ?_⟩
  rw [length, ← dist_add_dist_of_mem_segment (openSegment_subset_segment _ _ _ first),
    ← dist_add_dist_of_mem_segment (openSegment_subset_segment _ _ _ second), dist_comm p, dist_comm p]
  simp only [loadOf, len_singleton, Fintype.sum_sum_type, legs, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
    Fintype.card_fin, len_add, len_nsmul]
  ring

/-- The matrix `G`, on `N` copies of the crossing, has a network of size `h N` and of length at most `L`. -/
def IsCell (S : Finset Plane) (h N : ℕ) (L : ℝ) (G : (Fin N → X.Bit → Bool) → (Fin N → X.Bit → Bool) → ℤ) : Prop :=
  IsShort S (fun p : Fin N × _ => X.legs p.2) (h * N) L fun x => G (fun n i => x (n, .inr i)) fun n i => x (n, .inl i)

/-- `N` copies of the crossing split into polynomially many cells, which are shorter by `N` apart from their slack. -/
def HasShortCells : Prop :=
  ∃ (S : Finset Plane) (h : ℕ) (gain : ℝ) (few : ℕ → ℕ), 0 ≤ gain ∧ PolyBounded few ∧ ∀ N > 0,
    Splits (fun r c => if r = c then 1 else 0) ((3 / 4) ^ N) (few N)
      fun slack => X.IsCell S h N (N * (X.length - 1) + gain * slack)

end Crossing

/-- **A counterexample has short cells.** -/
theorem exists_hasShortCells (counterexample : ¬CrossingTheorem) : ∃ X : Crossing, X.HasShortCells := by
  unfold CrossingTheorem at counterexample
  push Not at counterexample
  obtain ⟨X, L₁, saving, D, j₀, G, Z, Y, Γ, δ, θ, ends, short, digits, span, hΓ, hδ, Γ1, δ0, δ1, θ0, -, small, gain⟩ :=
    counterexample
  choose S₁ y H T drawn length value using fun s => (short s).1.exists_drawing
  obtain ⟨piece, Q, t, a, splitting, multiple⟩ := exists_splitting value digits span hΓ hδ δ0 (δ1.le.trans Γ1) small
  obtain ⟨τ, S', tree, hτ, legs⟩ := ends.exists_tree
  obtain ⟨p, middle⟩ := X.exists_middle
  -- The wires of a copy in the state `s`, and their length.
  let load (s : Option (Fin D)) := stateBits s • τ + s.elim (loadOf fun e => (X.legs e, p)) y
  have saves (s : Option (Fin D)) :
      len dist (load s) ≤ X.length - 1 + (saving - L₁ * Nat.clog 2 D) * (θ - s.isSome.toNat) := by
    obtain _ | s := s <;> simp only [load, stateBits, len_add, len_nsmul, Option.elim, middle, length] <;> norm_num
    · linarith only [gain, hτ]
    · linarith only [gain, hτ, (short s).2, mul_le_mul_of_nonneg_left hτ (Nat.clog 2 D).cast_nonneg]
  have part (s : Option (Fin D)) : load s ≤ ∑ s, load s := single_le_sum (fun _ _ => Multiset.zero_le _) (mem_univ s)
  obtain ⟨S, sub, within⟩ := exists_within (insert p S' ∪ univ.biUnion S₁) (∑ s, load s)
  simp only [union_subset_iff, insert_subset_iff, biUnion_subset, mem_univ, forall_const] at sub
  obtain ⟨h, draw⟩ := draw_withProfile (loc := X.legs)
    (fun s => (drawn s).mono (sub.2 s) le_rfl (le_sup (mem_univ s))) tree sub.1.2 legs sub.1.1 multiple
  refine ⟨X, S, h + (∑ s, load s).card, saving - L₁ * Nat.clog 2 D, fun N => (N * j₀ + 1) * (N + 1) ^ (D + 1),
    nonneg_of_mul_nonneg_right (by linarith only [gain, hτ, len_dist_nonneg τ]) θ0, by fun_prop,
    fun N N0 => splitting.splits N fun e s => ⟨∑ i, load (s i), ?_, .sum _ fun i => within.of_le (part _), ?_, ?_⟩⟩
  · refine ((draw N N0 e s).mono subset_rfl le_rfl (Nat.mul_le_mul_right N le_self_add)).congr fun x => ?_
    exact congrArg _ (funext₂ fun _ k => by cases k <;> rfl)
  · rw [Multiset.card_sum]
    refine (sum_le_sum fun i _ => (Multiset.card_le_card (part _)).trans (Nat.le_add_left _ h)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  · rw [len_sum]
    refine (sum_le_sum fun i _ => saves _).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end ThresholdCircuits
