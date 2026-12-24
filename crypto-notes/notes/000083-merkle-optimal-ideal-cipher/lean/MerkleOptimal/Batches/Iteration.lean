import MerkleOptimal.Batches.Gain

/-!
# Choosing the rules

While Eve's loss is large, some rule is worth its cost. Such a rule gains at least `ε / 8`, which bounds the number of
batches, and it gains in proportion to its size, which bounds the expected number of queries.
-/

noncomputable section
namespace MerkleOptimal.Stepwise.Family
open Finset

variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K} (F : S.Family) (sandwich : S.Sandwich S.law.mass S.law.mass) (σ : S.Scales)

/-- A rule is *good* if its gain pays for its queries and for one batch. -/
def Good (i : Party) (j : ℕ) : Prop := F.cost σ i j + σ.meanLoad i ≤ σ.meanLoad i * (8 * σ.L * F.gain σ i j)

include sandwich in
/-- If no rule is good, then Eve's loss is at most `10 ε`. -/
theorem loss_le_of_none_good (noneGood : ∀ i j, ¬F.Good σ i j) : F.loss ≤ 10 / σ.L := by
  have little (i : Party) : 8 * σ.L * ∑ j ∈ range σ.k, (1 / 2) ^ j * F.gain σ i j ≤ 4 + 2 * σ.L * F.failure := by
    refine le_of_mul_le_mul_left ?_ (σ.meanLoad_pos i)
    calc _ ≤ ∑ j ∈ range σ.k, (2 * ((1 / 2) ^ (j + 1) * F.cost σ i j) + σ.meanLoad i * (1 / 2) ^ j) := by
          simp only [mul_sum, pow_succ]
          exact sum_le_sum fun j _ => by
            linarith [mul_le_mul_of_nonneg_left (not_le.1 (noneGood i j)).le (show (0 : ℝ) ≤ (1 / 2) ^ j by positivity)]
      _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          linarith [F.sum_cost_le sandwich σ i,
            mul_le_mul_of_nonneg_left (sum_geometric_two_le σ.k) (σ.meanLoad_pos i).le]
  have bound := mul_le_mul_of_nonneg_left (F.le_sum_gain sandwich σ) σ.L_cast_pos.le
  rw [mul_add, mul_div_cancel₀ _ σ.L_cast_pos.ne', Party.sum_both, mul_max_of_nonneg _ _ σ.L_cast_pos.le,
    max_le_iff] at bound
  rw [le_div_iff₀ σ.L_cast_pos]
  linarith [bound.1, bound.2, little .alice, little .bob]

/-- The family after a list of rules. -/
def after (rules : List (Party × ℕ)) : S.Family := rules.foldl (fun F rule => F.apply σ rule.1 rule.2) F

/-- The expected number of queries in the family. -/
def size : ℝ := S.law.ex fun e => #(F.queries e S.T)

theorem size_empty : (empty S).size = 0 := by simp [size, empty]

/-- The progress that can still be made on a party, in units of `ε / 8`. -/
def room (i : Party) : ℝ := 8 * σ.L * ((O.J + O.β) * S.budget i - F.progress i)

theorem room_nonneg (i : Party) : 0 ≤ F.room σ i := mul_nonneg (by positivity) (sub_nonneg.2 (F.progress_le i))

theorem subset_after (rules : List (Party × ℕ)) (e : S.Execution) (s : ℕ) :
    F.queries e s ⊆ (F.after σ rules).queries e s := by
  induction rules generalizing F with
  | nil => exact subset_rfl
  | cons rule rules ih => exact (F.subset_apply σ rule.1 rule.2 e s).trans (ih _)

/-- A good rule uses up room for one batch, and room for its queries. -/
theorem Good.uses_room {F : S.Family} {σ : S.Scales} {i : Party} {j : ℕ} (good : F.Good σ i j) :
    ∑ p, (F.apply σ i j).room σ p + 1 ≤ ∑ p, F.room σ p ∧
      (F.apply σ i j).size + ∑ p, σ.meanLoad p * (F.apply σ i j).room σ p.other ≤
        F.size + ∑ p, σ.meanLoad p * F.room σ p.other := by
  have size : (F.apply σ i j).size ≤ F.size + F.cost σ i j :=
    (S.law.ex_mono fun e => mod_cast card_union_le _ _).trans_eq (S.law.ex_add _ _)
  have gain : 1 ≤ 8 * σ.L * F.gain σ i j := (le_mul_iff_one_le_right (σ.meanLoad_pos i)).1
    ((le_add_of_nonneg_left (S.law.ex_nonneg _ fun _ => Nat.cast_nonneg _)).trans good)
  have own := mul_le_mul_of_nonneg_left (F.progress_le_apply σ i j i) σ.L_cast_pos.le
  simp only [i.sum_eq, Party.other_other, room, Good, Family.gain] at good gain ⊢
  exact ⟨by linarith, by linarith [σ.meanLoad_pos i, mul_le_mul_of_nonneg_left own (σ.meanLoad_pos i.other).le]⟩

include sandwich in
/-- Apply a good rule for as long as there is one. The loss is then at most `10 ε`, and the room bounds both the number
of rules and their expected queries. -/
theorem exists_rules : ∃ rules, (F.after σ rules).loss ≤ 10 / σ.L ∧ rules.length ≤ ∑ i, F.room σ i ∧
    (F.after σ rules).size ≤ F.size + ∑ i, σ.meanLoad i * F.room σ i.other := by
  obtain ⟨n, lt⟩ := exists_nat_gt (∑ i, F.room σ i)
  induction n generalizing F with
  | zero => exact absurd (sum_nonneg fun i _ => F.room_nonneg σ i) (by simpa using lt)
  | succ n ih =>
    by_cases someGood : ∃ i j, F.Good σ i j
    · obtain ⟨i, j, good⟩ := someGood
      obtain ⟨batches, queries⟩ := good.uses_room
      obtain ⟨rules, small, few, size⟩ := ih (F.apply σ i j) (by push_cast at lt; linarith)
      exact ⟨(i, j) :: rules, small, by rw [List.length_cons, Nat.cast_succ]; linarith, size.trans queries⟩
    · exact ⟨[], F.loss_le_of_none_good sandwich σ (by simpa using someGood),
        Nat.cast_zero.trans_le (sum_nonneg fun i _ => F.room_nonneg σ i),
        le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (σ.meanLoad_pos i).le (F.room_nonneg σ _))⟩

end MerkleOptimal.Stepwise.Family
