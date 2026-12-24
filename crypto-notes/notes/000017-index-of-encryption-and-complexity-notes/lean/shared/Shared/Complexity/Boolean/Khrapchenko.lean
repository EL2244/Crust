import Shared.Complexity.Boolean.Formula

/-! # Khrapchenko's lower bound on formula size -/

noncomputable section

namespace Complexity

open Finset

variable {ι : Type}

open Classical in
/-- The number of pairs in `A × B` that differ in exactly one bit. -/
def cubeEdges (A B : Finset (ι → Bool)) : ℕ := ∑ a ∈ A, ∑ b ∈ B, if ∃! i, a i ≠ b i then 1 else 0

theorem cubeEdges_comm (A B : Finset (ι → Bool)) : cubeEdges A B = cubeEdges B A := by
  rw [cubeEdges, sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [show (fun i => a i ≠ b i) = fun i => b i ≠ a i by simp only [ne_comm]]

/-- If one bit separates the two sets, each point has at most one edge. -/
theorem cubeEdges_le {A B : Finset (ι → Bool)} {i : ι} (h : ∀ a ∈ A, ∀ b ∈ B, a i ≠ b i) : cubeEdges A B ≤ A.card := by
  classical
  rw [card_eq_sum_ones]
  refine sum_le_sum fun a ha => ?_
  rw [← card_filter]
  have flip (b) (hb : b ∈ B.filter fun b => ∃! i, a i ≠ b i) (j) : a j ≠ b j ↔ j = i :=
    have ⟨mem, one⟩ := mem_filter.1 hb
    ⟨fun ne => one.unique ne (h a ha b mem), fun e => e ▸ h a ha b mem⟩
  refine card_le_one.2 fun b hb c hc => funext fun j => ?_
  have := (flip b hb j).trans (flip c hc j).symm
  revert this
  cases a j <;> cases b j <;> cases c j <;> simp

/-- The bound adds up when the second set is cut in two, by the Cauchy–Schwarz inequality. -/
private theorem cubeEdges_split {A B : Finset (ι → Bool)} (p : (ι → Bool) → Prop) [DecidablePred p] {s t : ℕ}
    (h : cubeEdges A (B.filter p) ^ 2 ≤ s * (A.card * (B.filter p).card))
    (h' : cubeEdges A (B.filter (¬p ·)) ^ 2 ≤ t * (A.card * (B.filter (¬p ·)).card)) :
    cubeEdges A B ^ 2 ≤ (s + t) * (A.card * B.card) := by
  have edges : cubeEdges A B = cubeEdges A (B.filter p) + cubeEdges A (B.filter (¬p ·)) := by
    simp only [cubeEdges, ← sum_add_distrib, sum_filter_add_sum_filter_not]
  rw [edges, ← card_filter_add_card_filter_not (s := B) p, Nat.mul_add A.card]
  generalize cubeEdges A (B.filter p) = e, cubeEdges A (B.filter (¬p ·)) = e', A.card * (B.filter p).card = m,
    A.card * (B.filter (¬p ·)).card = m' at h h' ⊢
  have cross : 2 * (e * e') ≤ s * m' + t * m := (Nat.pow_le_pow_iff_left (n := 2) (by omega)).1 <| by
    have := Nat.mul_le_mul h h'
    zify at this ⊢
    linarith [sq_nonneg ((s : ℤ) * m' - t * m)]
  linarith

/-- **Khrapchenko's bound.** A formula that accepts `A` and rejects `B` has size at least `E² / (|A| |B|)`, where `E` is the number
of edges of the cube between the two sets. -/
theorem DeMorganFormula.khrapchenko (F : DeMorganFormula ι) {A B : Finset (ι → Bool)} (hA : ∀ a ∈ A, F.eval a = true)
    (hB : ∀ b ∈ B, F.eval b = false) : cubeEdges A B ^ 2 ≤ F.size * (A.card * B.card) := by
  induction F generalizing A B with
  | const c =>
    rw [show cubeEdges A B = 0 from sum_eq_zero fun a ha => sum_eq_zero fun b hb => nomatch (hA a ha).symm.trans (hB b hb)]
    exact Nat.zero_le _
  | lit i c =>
    have ne (a) (ha : a ∈ A) (b) (hb : b ∈ B) : a i ≠ b i := fun e =>
      nomatch (hA a ha).symm.trans ((congrArg (· == c) e).trans (hB b hb))
    rw [size, Nat.one_mul, sq]
    exact Nat.mul_le_mul (cubeEdges_le ne) (cubeEdges_comm A B ▸ cubeEdges_le fun b hb a ha => (ne a ha b hb).symm)
  | and F G hF hG =>
    simp only [eval] at hA hB
    exact cubeEdges_split (F.eval · = false) (hF (by grind) (by simp)) (hG (by grind) (by simp only [mem_filter]; grind))
  | or F G hF hG =>
    simp only [eval] at hA hB
    rw [cubeEdges_comm, Nat.mul_comm A.card]
    refine cubeEdges_split (F.eval · = true) ?_ ?_ <;> rw [cubeEdges_comm, Nat.mul_comm B.card]
    exacts [hF (by simp) (by grind), hG (by simp only [mem_filter]; grind) (by grind)]

end Complexity
