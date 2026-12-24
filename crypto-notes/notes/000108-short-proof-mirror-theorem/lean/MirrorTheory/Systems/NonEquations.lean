import MirrorTheory.Systems.MirrorTheorem
import MirrorTheory.RandomSets.AvoidingEvents
/-!
# Non-equations (Corollary 6.4)

A non-equation between two rigid sets excludes one position of the set that is placed later. These are the events of
Theorem 6.3.
-/
noncomputable section
open Finset
open Fintype (card)
open Real (exp)

namespace MirrorTheory
variable {G V E ι C : Type} [Group G] [Fintype G] [DecidableEq ι]

/-- An equation between two different sets holds for only one position of either, wherever the other is. -/
theorem Glued.pr_holds_le (X : Glued G V ι) (U : System G V E) {i : E} (ne : X.part (U.tail i) ≠ X.part (U.head i)) {j : ι}
    (hj : j = X.part (U.tail i) ∨ j = X.part (U.head i)) (g : ι → G) :
    ((unif G).pr fun x => U.Holds (X.throw (Function.update g j x)) i) ≤ 1 / card G := by
  obtain rfl | rfl := hj
  · rw [← pr_unif_eq (X.throw g (U.head i) * U.const i * (X.offset (U.tail i))⁻¹)]
    exact Law.pr_mono _ fun x h => by simpa [System.Holds, throw, ne.symm, eq_mul_inv_iff_mul_eq] using h
  · rw [← pr_unif_eq (X.throw g (U.tail i) * (U.const i)⁻¹ * (X.offset (U.head i))⁻¹)]
    exact Law.pr_mono _ fun x h => by simpa [throw, ne, eq_mul_inv_iff_mul_eq] using Eq.symm h

namespace Throws
variable [DecidableEq G] [Fintype V] [Fintype E] [Fintype ι] [Fintype C] [DecidableEq C] (T : Throws G V ι C)

/-- The factor `n_j p' / N` of Theorem 6.3, which is the influence of one set on the later ones, is small. -/
theorem influence_le (O : T.Numbering) (hF : T.F = ∅) (short : ∀ j, 16 * (#(T.points j) * card V) ≤ card G) (j : ℕ) :
    letI R := T.randomSets O
    R.n j * (∑ i ∈ Icc 1 R.k, (R.n i : ℝ)) / R.N ≤ 1 / 16 := by
  have total : ∑ i ∈ Icc 1 O.k, ((T.randomSets O).n i : ℝ) ≤ card V := by
    rw [sum_congr rfl fun i hi => by rw [T.n_of_pos O (mem_Icc.1 hi).1], O.sum_large_blocks fun A => #A, ← T.sum_card_points]
    exact_mod_cast sum_le_sum_of_subset (subset_univ _)
  have size : 16 * ((T.randomSets O).n j * card V) ≤ card G := by
    obtain rfl | pos := j.eq_zero_or_pos
    · simp [n_zero, hF]
    rw [T.n_of_pos O pos]
    obtain empty | ⟨a, ha⟩ := (O.block j).eq_empty_or_nonempty
    · simp [empty]
    · rw [← O.mem_block.1 ha, O.block_rank]
      exact short _
  have size : 16 * ((T.randomSets O).n j * card V : ℝ) ≤ card G := by exact_mod_cast size
  refine (div_le_iff₀ (c := (card G : ℝ)) (Nat.cast_pos.2 Fintype.card_pos)).2 ?_
  exact (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _)).trans (by linarith)

/-- Each non-equation costs a factor of at most `exp (-3.2 / N)`. -/
theorem lowerBound_le_pr_nonEquations (U : System G V E) (between : ∀ i, T.part (U.tail i) ≠ T.part (U.head i)) (hF : T.F = ∅)
    (small : T.s ≤ 1 / 8) (few : 2 * card E ≤ card G) (sparse : 4 * card V ≤ card G)
    (short : ∀ j, 16 * (#(T.points j) * card V) ≤ card G) :
    exp (-(16 / 5 * card E / card G)) * T.lowerBound ≤
      (unif (ι → G)).pr fun g => T.Valid (T.throw g) ∧ ∀ i, ¬U.Holds (T.throw g) i := by
  obtain ⟨O⟩ := T.nonempty_numbering
  have pos : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  have room (c : C) : #T.F + #{a | T.cls a = c} ≤ card G := by
    have := card_le_univ ({a | T.cls a = c} : Finset V)
    rw [hF, card_empty]
    omega
  have total : ∑ j ∈ range (O.k' + 1), (T.randomSets O).n j = card V := by
    rw [sum_range_succ_eq_add_sum_Icc, n_zero, hF, card_empty, mul_zero, zero_add,
      sum_congr rfl fun j hj => T.n_of_pos O (mem_Icc.1 hj).1]
    exact (card_eq_sum_card_fiberwise fun a _ => O.rank_mem a).symm
  -- A non-equation is due when the later of its two sets is placed.
  let due (j : Fin (O.k' + 1)) : Finset E := {i | max (O.rank (U.tail i)) (O.rank (U.head i)) = j}
  let violated (j : Fin (O.k' + 1)) (g : Fin (O.k' + 1) → G) : Prop := ∃ i ∈ due j, U.Holds (O.glued.throw g) i
  have adapted (j) : DependsOn (violated j) (Set.Iic j) := fun g g' same =>
    propext <| exists_congr fun i => and_congr_right fun hi => by
      obtain ⟨tail, head⟩ := max_le_iff.1 (mem_filter.1 hi).2.le
      simp only [System.Holds, Glued.throw, Glued.Numbering.glued, same _ tail, same _ head]
  have unlikely (j g) : ((unif G).pr fun x => violated j (Function.update g j x)) ≤ #(due j) / card G := by
    rw [← mul_one_div]
    exact Law.pr_exists_mem_le_card_mul _ _ fun i hi =>
      O.glued.pr_holds_le U (mt (O.rank_eq_iff _ _).1 (between i)) ((mem_filter.1 hi).2 ▸ max_choice _ _) g
  have half (j) : (#(due j) / card G : ℝ) ≤ 1 / 2 := by
    have : #(due j) * 2 ≤ 1 * card G := by have := card_le_univ (due j); omega
    exact (div_le_div_iff₀ pos two_pos).2 (by exact_mod_cast this)
  have cost := calc
    _ ≤ ∑ j, (#(due j) / card G * (1 + 1 / 16) : ℝ) := sum_le_sum fun (j : Fin (O.k' + 1)) _ =>
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (T.influence_le O hF short j)) (div_nonneg (Nat.cast_nonneg _) pos.le)
    _ = card E / card G * (1 + 1 / 16) := by
      rw [← sum_mul, ← sum_div, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _, card_univ]
  have bound := random_sets_avoiding_events G _ C _ (T.hypotheses O room) ((T.s_eq O).trans_le small)
    ((congrArg _ total).trans_le sparse) G (fun _ => unif G) (T.set O ·) violated _ (fun _ => rfl) adapted unlikely half
  rw [← O.pr_throw fun P => T.Valid P ∧ ∀ i, ¬U.Holds P i, unif_fun]
  refine le_trans ?_ (le_trans bound (Law.pr_mono _ fun g h =>
    ⟨T.valid_of_disjoint O h.1, fun i holds => h.2 _ ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩, holds⟩⟩))
  rw [sub_eq_neg_add _ (3 * _ : ℝ), Real.exp_add, mul_assoc (exp _), mul_div_assoc]
  refine mul_le_mul (Real.exp_le_exp.2 (neg_le_neg ?_)) (T.lowerBound_le O room) T.lowerBound_nonneg (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left cost zero_le_three).trans (by linarith [div_nonneg (card E).cast_nonneg pos.le])

end Throws

theorem non_equations : NonEquations := by
  intro G _ _ p e v S U acyclic hS between large small few
  classical
  obtain ⟨k, X, h⟩ := S.exists_describes acyclic
  have short : 16 * (S.maxSize * p) ≤ card G := by linarith [Nat.mul_le_mul_right (S.maxSize * p) large]
  have sparse : 4 * p ≤ card G := by linarith [Nat.mul_le_mul_right p large]
  have cubes := S.sum_cubes_le fun _ => le_rfl
  rw [h.sum_nontrivialComponents, Fintype.card_fin] at cubes
  let T := X.oneClass (h.nonDegenerate hS) ∅ h.card_le_maxSize
  have small : T.s ≤ 1 / 8 := X.oneClass_small _ _ (by rw [card_empty]; linarith)
  have bound := (mul_le_mul_of_nonneg_left (T.loose_le_lowerBound small) (Real.exp_pos _).le).trans
    (T.lowerBound_le_pr_nonEquations U (fun i same => between i (by rw [h.component_eq, h.component_eq]; exact congrArg _ same))
      rfl small (by simpa) (by simpa) fun j =>
        (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (h.card_le_maxSize j) (Fintype.card_fin p).le)).trans short)
  rw [← mul_div_assoc, Fintype.card_fin v] at bound
  rw [System.average, ← mul_div_assoc]
  exact h.le_card_solutions (bound.trans (Law.pr_mono _ fun _ good => ⟨good.1.injective, good.2⟩))

end MirrorTheory
