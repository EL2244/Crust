import OptimalRounds.Sparse.ThreeRounds.Balls
import OptimalRounds.Sparse.ThreeRounds.Joining

/-!
# Joining along the column graph (Lemma 12.6(b), and Step 6 of Lemma 12.7)

A group that contains the alternating groups of many small sets of words contains those of their connected unions. We
use this twice. The columns in a ball join up to the ball. And if the neighbourhoods of all but a few columns are there,
then by (Edge-expansion) they join up to one giant set.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv Finset ColumnGraph

variable {Pos W : Type} [Fintype Pos] [DecidableEq Pos] [Fintype W] [DecidableEq W] [Nonempty W]
  {m a D κ : ℕ} [NeZero a] {H : ColumnGraph Pos m a} {U : Subgroup (Perm (Pos → W))} {faults A : Finset (Fin m)}

/-- The alternating groups of the input and output columns inside a ball generate that of the ball. -/
theorem altOn_ball_le (five : 5 ≤ Fintype.card W) {r : ℕ} {c : Fin m}
    (inputs : ∀ d, H.words {d} ⊆ H.words (H.ball r c) → altOn W (H.words {d}) ≤ U)
    (outputs : ∀ d, H.reverse.words {d} ⊆ H.words (H.ball r c) → altOn W (H.reverse.words {d}) ≤ U) :
    altOn W (H.words (H.ball r c)) ≤ U := by
  obtain ⟨C, start, hC, swallows⟩ := exists_component (P := fun K => altOn W K ≤ U)
    (fun _ _ h h' meet => (altOn_union_le five meet).trans (sup_le h h'))
    (inputs c (words_mono (singleton_subset_iff.2 mem_ball_self)))
  suffices ∀ n ≤ r, H.words (H.ball n c) ⊆ C from (altOn_mono (this r le_rfl)).trans hC
  intro n hn
  induction n with
  | zero => exact start
  | succ n ih =>
    intro l hl
    obtain ⟨j, ⟨i, hi, same⟩, column⟩ := mem_ball_succ.1 (mem_words.1 hl)
    have inside : H.reverse.words {H.output i} ⊆ H.words (H.ball r c) := fun j' hj' =>
      mem_words.2 (ball_mono hn (mem_ball_succ.2 ⟨j', ⟨i, hi, Eq.symm (by simpa using hj')⟩, rfl⟩))
    have hj : j ∈ C := swallows _ (outputs _ inside) (not_disjoint_iff.2 ⟨i, by simp, ih (by omega) (mem_words.2 hi)⟩)
      (by simp [same])
    exact swallows _ (inputs _ (words_mono (singleton_subset_iff.2 (ball_mono hn (mem_words.1 hl)))))
      (not_disjoint_iff.2 ⟨j, by simp [column], hj⟩) (by simp)

/-- `A` cuts through the neighbourhoods of faulty columns only. -/
def CutsOnly (H : ColumnGraph Pos m a) (faults A : Finset (Fin m)) : Prop :=
  ∀ c ∉ faults, ¬Disjoint (H.ball 1 c) A → H.ball 1 c ⊆ A

omit [DecidableEq Pos] in
/-- Such a set has a small boundary, so it is tiny or almost everything. -/
theorem CutsOnly.not_middling (cuts : CutsOnly H faults A) (expands : H.EdgeExpansion D κ)
    (few : κ * (a * #faults) < m) : ¬Middling D A := fun mid => by
  refine (expands A (H.across A) (.inl mid)).not_gt (lt_of_le_of_lt (Nat.mul_le_mul_left κ ?_) few)
  refine (card_le_card fun i boundary => ?_).trans (card_words (H := H)).le
  by_contra sound
  refine (mem_filter.1 boundary).2 ⟨fun h => mem_across.2 ⟨i, h, rfl⟩, fun h => ?_⟩
  obtain ⟨j, hj, same⟩ := mem_across.1 h
  exact cuts _ (mt mem_words.2 sound) (not_disjoint_iff.2 ⟨_, mem_ball_one same.symm, hj⟩) mem_ball_self

/-- **One giant set.** -/
theorem exists_giant (five : 5 ≤ Fintype.card W) (hD : 3 ≤ D) (expands : H.EdgeExpansion D κ)
    (few : κ * (a * #faults) + 2 * #faults < m) (mixed : ∀ c ∉ faults, altOn W (H.words (H.ball 1 c)) ≤ U) :
    ∃ C, D * #Cᶜ ≤ m ∧ altOn W (H.words C) ≤ U := by
  have dichotomy {A} (cuts : CutsOnly H faults A) : D * #A < m ∨ D * #Aᶜ < m := by
    have := cuts.not_middling expands (by omega)
    unfold Middling at this
    omega
  -- Take a largest tiny set `A` of that kind, and the component `C` of a sound column outside it.
  obtain ⟨A, -, ⟨cutsA, tiny⟩, maximal⟩ := Finite.exists_le_maximal (a := ∅)
    (p := fun A => CutsOnly H faults A ∧ D * #A < m) ⟨by simp [CutsOnly], by simp; omega⟩
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (s := A ∪ faults) (t := univ) <| by
    have := card_union_le A faults
    have := Nat.mul_le_mul_right #A hD
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨C, start, hC, swallows⟩ := exists_component (P := fun C => altOn W (H.words C) ≤ U)
    (fun _ _ h h' meet => words_union (H := H) ▸ (altOn_union_le five (not_disjoint_words meet)).trans (sup_le h h'))
    (mixed c fun h => hc (mem_union_right _ h))
  have cutsC : CutsOnly H faults C := fun d hd => swallows _ (mixed d hd)
  have cuts : CutsOnly H faults (A ∪ C) := fun d hd meet =>
    (not_and_or.1 (mt disjoint_union_right.2 meet)).elim (fun h => (cutsA d hd h).trans subset_union_left)
      fun h => (cutsC d hd h).trans subset_union_right
  -- Their union is not tiny, so it is almost everything. Hence `C` is not tiny either.
  have most : D * #(A ∪ C)ᶜ < m := (dichotomy cuts).resolve_left fun h =>
    hc (mem_union_left _ (maximal ⟨cuts, h⟩ subset_union_left (mem_union_right _ (start mem_ball_self))))
  refine ⟨C, ((dichotomy cutsC).resolve_left fun h => ?_).le, hC⟩
  have total : m ≤ #A + #C + #(A ∪ C)ᶜ := by
    have := card_union_le A C
    rw [card_compl, Fintype.card_fin]
    omega
  have := Nat.mul_le_mul hD total
  rw [mul_add, mul_add] at this
  omega

end OptimalRounds.Sparse
