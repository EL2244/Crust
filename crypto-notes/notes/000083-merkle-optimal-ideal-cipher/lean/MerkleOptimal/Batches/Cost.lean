import MerkleOptimal.Batches.Rules

/-!
# The cost of the rules

This is Lemma 11.1. On average, only about `n / p` queries ever reach the likelihood `p` before the first failure,
however many messages there are. The reason is that each of them, when it first does so, is one of the party's `n`
queries with probability at least `p`.
-/

noncomputable section
namespace MerkleOptimal
open Finset

/-- Something that has happened has happened for the first time exactly once. -/
theorem sum_ind_first (p : ℕ → Prop) (t : ℕ) : ∑ s ∈ range t, 𝟙[p s ∧ ¬∃ r < s, p r] = 𝟙[∃ r < t, p r] := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.exists_lt_succ_right]
    by_cases before : ∃ r < t, p r <;> simp only [before] <;> simp

namespace Stepwise.Family
variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C] {O : Oracle Q E}
  {S : Stepwise O C M K} (F : S.Family) (sandwich : S.Sandwich S.law.mass S.law.mass) (σ : S.Scales) (i : Party)
include sandwich

/-- The chance that `x` reaches the scale `j` by time `τ` is at most `2ʲ⁺¹` times the chance that the party learns its
answer. -/
theorem mean_reached_le (j : ℕ) (x : Q) :
    (F.mean fun e τ => 𝟙[x ∈ reached (fun r => (F.cell e r).likelihood i) j τ] * (1 / 2) ^ (j + 1)) ≤
      S.law.ex fun e => 𝟙[x ∈ O.answered (e.knows i S.T)] := by
  let likely (e : S.Execution) (r : ℕ) := (1 / 2) ^ (j + 1) ≤ (F.cell e r).likelihood i x
  let first (s : ℕ) (e : S.Execution) := likely e s ∧ ¬∃ r < s, likely e r
  have known s : F.KnownAt s (first s) := fun e d hd => by
    have same r (le : r ≤ s) : likely d r ↔ likely e r := by simp only [likely, F.cell_eq hd le]
    exact and_congr (same s le_rfl) (not_congr (exists_congr fun r => and_congr_right fun lt => same r lt.le))
  calc _ = F.mean fun e τ => ∑ s ∈ range (τ + 1), 𝟙[first s e] * (1 / 2) ^ (j + 1) := by
        simp only [← sum_mul, first, sum_ind_first, mem_reached, Nat.lt_add_one_iff, likely]
    _ = ∑ s ∈ range (S.T + 1), S.law.ex fun e => F.alive e s * (𝟙[first s e] * (1 / 2) ^ (j + 1)) := by
        simp only [mean, ex_τ_sum, Law.ex_sum]
    _ ≤ ∑ s ∈ range (S.T + 1), S.law.ex fun e => 𝟙[first s e] * 𝟙[x ∈ O.answered (e.knows i S.T)] :=
        sum_le_sum fun s hs => F.heavy_query sandwich (known s) (mem_range_succ_iff.1 hs) fun _ h => h.1
    _ ≤ _ := by
        simp only [← Law.ex_sum, ← sum_mul, first, sum_ind_first]
        exact S.law.ex_mono fun e => mul_le_of_le_one_left (ind_nonneg _) (ind_le_one _)

theorem mean_load_le : (F.mean fun e τ => load (fun r => (F.cell e r).likelihood i) σ.k τ) ≤ σ.meanLoad i :=
  calc _ = ∑ j ∈ range σ.k, ∑ x,
          F.mean fun e τ => 𝟙[x ∈ reached (fun r => (F.cell e r).likelihood i) j τ] * (1 / 2) ^ (j + 1) := by
        simp only [mean, load, ← Law.ex_sum, ← sum_mul, sum_ind_mem, mul_comm ((1 / 2 : ℝ) ^ _)]
    _ ≤ ∑ _j ∈ range σ.k, (O.J * S.budget i : ℝ) := by
        refine sum_le_sum fun j _ => (sum_le_sum fun x _ => F.mean_reached_le sandwich i j x).trans ?_
        simp only [← Law.ex_sum, sum_ind_mem]
        exact S.law.ex_le_const fun e => mod_cast e.card_answered_le i S.T
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, Scales.meanLoad]
        ring

/-- **Lemma 11.1 (cost), first claim.** By Markov's inequality, the load is rarely too large before a failure. -/
theorem rarely_not_ok : (F.mean fun e τ => 𝟙[¬F.Ok σ i e τ]) ≤ 1 / σ.L := by
  have cap := mul_pos σ.L_cast_pos (σ.meanLoad_pos i)
  calc _ ≤ F.mean fun e τ => load (fun r => (F.cell e r).likelihood i) σ.k τ / (σ.L * σ.meanLoad i) := by
        refine F.mean_mono fun e τ _ => ?_
        by_cases ok : F.Ok σ i e τ
        · exact (ind_of_not (not_not.2 ok)).trans_le (div_nonneg load_nonneg cap.le)
        · exact (ind_le_one _).trans ((one_le_div cap).2 (not_le.1 ok).le)
    _ ≤ σ.meanLoad i / (σ.L * σ.meanLoad i) := by
        simp only [mean, Law.ex_div_const]
        exact div_le_div_of_nonneg_right (F.mean_load_le sandwich σ i) cap.le
    _ = _ := by rw [mul_comm, ← div_div, div_self (σ.meanLoad_pos i).ne']

/-- **Lemma 11.1 (cost), second claim.** -/
theorem sum_cost_le :
    ∑ j ∈ range σ.k, (1 / 2) ^ (j + 1) * F.cost σ i j ≤ σ.meanLoad i + σ.L * σ.meanLoad i * F.failure :=
  calc _ = F.mean fun e _ => ∑ j ∈ range σ.k, (1 / 2) ^ (j + 1) * (#(σ.new (F.cell e) i j S.T) : ℝ) := by
        simp only [mean, cost, Law.ex_const, Law.ex_sum, Law.ex_const_mul]
    _ ≤ F.mean fun e τ => load (fun r => (F.cell e r).likelihood i) σ.k τ + σ.L * σ.meanLoad i * 𝟙[τ < S.T] := by
        refine F.mean_mono fun e τ le => ?_
        obtain rfl | failed := le.eq_or_lt
        · rw [ind_of_not (lt_irrefl _), mul_zero, add_zero]
          exact sum_card_batch_le fun _ le _ => le
        · rw [ind_of failed, mul_one]
          exact le_add_of_nonneg_of_le load_nonneg (sum_card_batch_le_cap (mul_pos σ.L_cast_pos (σ.meanLoad_pos i)).le)
    _ ≤ _ := by
        simp only [mean, Law.ex_add, Law.ex_const_mul]
        exact add_le_add (F.mean_load_le sandwich σ i) le_rfl

end Stepwise.Family
end MerkleOptimal
