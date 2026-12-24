import ConstantNoise.Failure.Block
import ConstantNoise.Failure.Tables

/-! # The tables for the classes are upper bounds

The error pattern is fixed here, and the probabilities are over the inner code. -/

noncomputable section
namespace ConstantNoise.Failure
open Finset
variable {Test : Pattern → Prop} {q : ℕ} (hq : (unif Pattern).pr Test ≤ value q) (R : Region) (t : ℕ)

theorem cond_ble {α : Type} (a b : ℕ) (x y : α) : (bif Nat.ble a b then x else y) = if a ≤ b then x else y := by
  simp only [Bool.cond_eq_ite, Nat.ble_eq]

section
include hq

theorem mean_rivals_le : Nat.card R.differences * (unif Pattern).pr Test ≤ value (R.size * q) := by
  rw [R.card_differences, value_mul]
  exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)

/-- Counting independent tuples of rivals, one entry at a time. -/
theorem fewRivals_tuplesBound (factors known : ℕ) :
    FewRivals Test R.differences t known (value (tuplesBound (R.size * q) t factors known)) := by
  induction factors generalizing known with
  | zero => exact fewRivals_one.mono value_one.ge
  | succ factors ih =>
    rw [tuplesBound_succ, cond_ble]
    split_ifs with large
    · exact fewRivals_one.mono value_one.ge
    have room : known ≤ t := by have := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (not_le.1 large)); clear large; omega
    refine ((ih _).step (value_nonneg _) (mean_rivals_le hq R) room).mono
      (le_trans (le_of_eq ?_) (div_le_value_divUp _ _))
    simp only [value, Nat.cast_mul]
    ring

/-- Cantelli's inequality. -/
theorem fewRivals_cantelliBound : FewRivals Test R.differences t 1 (value (cantelliBound (R.size * q) t)) := by
  have average := mean_rivals_le hq R
  generalize R.size * q = mean at average ⊢
  rw [cantelliBound, Nat.add_eq, Nat.pow_eq, Nat.sub_eq, cond_ble]
  split_ifs with large
  · exact fewRivals_one.mono value_one.ge
  have above : mean < one * t := not_le.1 large
  have positive := one_pos'
  refine (fewRivals_cantelli average ((div_lt_iff₀' positive).2 (by exact_mod_cast above))).mono
    (le_trans (le_of_eq ?_) (div_le_value_divUp _ _))
  rw [← mul_div_mul_right _ _ (pow_pos positive 2).ne']
  simp only [value, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub above.le]
  generalize (one : ℝ) = unit at positive
  refine congrArg₂ (· / ·) ?_ ?_ <;> field_simp

/-- The first half of the paper's lemma on wrong symbols: Pr[X ≥ t] ≤ φ(t). -/
theorem fewRivals_rivalsBound : FewRivals Test R.differences t 1 (value (rivalsBound q R t)) := by
  rw [rivalsBound, least_eq]
  split_ifs
  exacts [fewRivals_tuplesBound hq R t 6 1, fewRivals_cantelliBound hq R t]

/-- Its second half, in which some wrong symbol also passes the test `High`. -/
theorem pr_starredBound {High : Pattern → Prop} {q' : ℕ} (hq' : (unif Pattern).pr High ≤ value q') :
    ((unif BlockCode).pr fun ℓ => (∃ δ ≠ 0, High (encodeWith ℓ δ)) ∧ t ≤ rivals Test R.differences ℓ) ≤
      value (2 ^ 30 * q') * value (starredBound q R t) := by
  have b0 := value_nonneg (rivalsBound q R t)
  have b0' := value_nonneg (tuplesBound (R.size * q) t 6 2)
  refine ((fewRivals_rivalsBound hq R t).pr_exists_and (fewRivals_tuplesBound hq R t 6 2) b0 b0' High).trans ?_
  refine (mul_le_mul_of_nonneg_right hq'
    (add_nonneg (mul_nonneg (pow_nonneg zero_le_two _) b0) (mul_nonneg (Nat.cast_nonneg _) b0'))).trans ?_
  have rounded := div_le_value_divUp (R.size * tuplesBound (R.size * q) t 6 2) (2 ^ 30)
  rw [value_mul] at rounded
  delta starredBound
  rw [R.card_differences, Fintype.card_fin, value_mul, value_add]
  generalize divUp _ _ = share, tuplesBound _ t 6 2 = tuples, rivalsBound q R t = plain at rounded ⊢
  push_cast at rounded ⊢
  linarith only [mul_le_mul_of_nonneg_left rounded (value_nonneg q')]

/-- The union bound over all wrong symbols. -/
theorem pr_exists_wrong : ((unif BlockCode).pr fun ℓ => ∃ δ ≠ 0, Test (encodeWith ℓ δ)) ≤ value (2 ^ 30 * q) := by
  refine (pr_exists_encodeWith Test).trans ?_
  rw [Fintype.card_fin, value_mul]
  push_cast
  linarith

end

/-- The last column of the paper's table of rank bounds, together with an event `A` of probability at most `κ`. -/
theorem pr_classTail {e : Pattern} {l : ℕ} (below : l ≤ level (signSum e)) {A : BlockCode → Prop} {κ : ℝ}
    (hA : (unif BlockCode).pr A ≤ κ) {φ : Region → ℕ → ℕ}
    (hφ : ∀ R t, ((unif BlockCode).pr fun ℓ => A ℓ ∧ t ≤ rivals (Reaches e l) R.differences ℓ) ≤ κ * value (φ R t))
    (kind : RankKind) (c : ℕ) :
    ((unif BlockCode).pr fun ℓ => A ℓ ∧ c ≤ Block.classOf (e, ℓ) kind) ≤ κ * value (classTail φ kind c) := by
  have always : ((unif BlockCode).pr fun ℓ => A ℓ ∧ c ≤ Block.classOf (e, ℓ) kind) ≤ κ * value one := by
    rw [value_one, mul_one]; exact (Law.pr_mono _ fun _ => And.left).trans hA
  have union (limits : List (Region × ℕ)) :
      ((unif BlockCode).pr fun ℓ => A ℓ ∧ ∃ limit ∈ limits, limit.2 ≤ Block.count (e, ℓ) limit.1) ≤
        κ * value (limits.map fun limit => φ limit.1 limit.2).sum := by
    induction limits with
    | nil => simp [value]
    | cons first limits ih =>
      rw [List.map_cons, List.sum_cons, value_add, mul_add]
      refine (Law.pr_le_add _ ?_).trans (add_le_add (hφ _ _) ih)
      rintro ℓ ⟨holds, limit, _ | ⟨_, mem⟩, many⟩
      · exact .inl ⟨holds, many.trans (rivals_mono (fun _ h => below.trans h) _ _)⟩
      · exact .inr ⟨holds, limit, mem, many⟩
  obtain _ | c := c
  · exact always
  rw [classTail, least_eq]
  split_ifs
  exacts [always, (Law.pr_mono _ fun ℓ h => ⟨h.1, RankKind.exists_excess h.2⟩).trans (union (kind.excesses c))]

end ConstantNoise.Failure
