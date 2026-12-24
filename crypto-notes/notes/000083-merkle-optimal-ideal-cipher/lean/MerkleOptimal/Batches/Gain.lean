import MerkleOptimal.Batches.Cost

/-!
# The gain of the rules

This is Lemma 11.2. Eve's loss, and the chance of a failure, come from queries of one party that the other is likely to
have asked. Sorted by the scale of that likelihood, these are just the queries that the rules find.
-/

noncomputable section
namespace MerkleOptimal
open Finset

/-- A number up to 1 is below the finest scale, or is within a factor 2 of a scale that it reaches. -/
theorem le_dyadic {z : ℝ} (le_one : z ≤ 1) (k : ℕ) :
    z ≤ (1 / 2) ^ k + ∑ j ∈ range k, (1 / 2) ^ j * 𝟙[(1 / 2) ^ (j + 1) ≤ z] := by
  induction k with
  | zero => simpa
  | succ k ih =>
    obtain reaches | below := le_total ((1 / 2) ^ (k + 1)) z
    · rw [sum_range_succ, ind_of reaches]
      linarith [show (0 : ℝ) ≤ (1 / 2) ^ (k + 1) by positivity]
    · exact le_add_of_le_of_nonneg below (by positivity)

namespace Stepwise.Family
variable {Q E C M K : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E] [Fintype C]
  {O : Oracle Q E} {S : Stepwise O C M K} (F : S.Family) (sandwich : S.Sandwich S.law.mass S.law.mass) (σ : S.Scales)

/-- `1 - bad` for the real views at time `s`, or 0 if that is negative. -/
def unspoiled (e : S.Execution) (s : ℕ) : ℝ := max 0 (1 - (F.cell e s).badIn e)

/-- An execution counts as 1 if it fails, and otherwise as `min 1 bad` for its final views. This is the mean, and it
takes the place of the paper's `η`. -/
def spoiled : ℝ := F.mean fun e τ => 1 - 𝟙[τ = S.T] * F.unspoiled e τ

/-- `ok_s`: the rules of both parties are still adding queries. -/
def BothOk (s : ℕ) (e : S.Execution) : Prop := ∀ i, F.Ok σ i e s

/-- The likelihood of a query for party `i`, on the event `ok_s`. -/
def risk (i : Party) (e : S.Execution) (s : ℕ) (x : Q) : ℝ := 𝟙[F.BothOk σ s e] * (F.cell e s).likelihood i x

theorem risk_nonneg (i : Party) (e : S.Execution) (s : ℕ) (x : Q) : 0 ≤ F.risk σ i e s x :=
  mul_nonneg (ind_nonneg _) (Cell.likelihood_nonneg _ _ _)

theorem unspoiled_nonneg (e : S.Execution) (s : ℕ) : 0 ≤ F.unspoiled e s := le_max_left _ _

positivity_lemma risk_nonneg

theorem unspoiled_le_one (e : S.Execution) (s : ℕ) : F.unspoiled e s ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (Cell.badIn_nonneg _ e))

/-! ## Eve loses only on spoiled executions -/

theorem failure_le_spoiled : F.failure ≤ F.spoiled := F.mean_mono fun e τ le => by
  obtain rfl | failed := le.eq_or_lt
  · simpa using F.unspoiled_le_one e _
  · simp [failed, failed.ne]

include sandwich in
theorem loss_le_spoiled : F.loss ≤ F.spoiled :=
  calc _ ≤ (S.law.pr fun e => e.secret .alice = e.secret .bob) -
          F.mean fun e τ => 𝟙[τ = S.T] * (𝟙[e.secret .alice = e.secret .bob] * F.unspoiled e τ) :=
        sub_le_sub_left ((F.mean_survived _).trans_le (F.output sandwich)) _
    _ = F.mean fun e τ => 𝟙[e.secret .alice = e.secret .bob] * (1 - 𝟙[τ = S.T] * F.unspoiled e τ) := by
        simp only [mean, mul_sub, mul_one, Law.ex_sub, Law.ex_const, pr_eq_ex_ind, mul_left_comm 𝟙[_ = S.T]]
    _ ≤ _ := F.mean_mono fun e τ _ => mul_le_of_le_one_left
        (sub_nonneg.2 (mul_le_one₀ (ind_le_one _) (F.unspoiled_nonneg e τ) (F.unspoiled_le_one e τ))) (ind_le_one _)

/-! ## An execution is spoiled by too large a load, or by queries that are likely for the other party -/

/-- The three terms of `η`. -/
theorem spoiled_le_three_terms : F.spoiled ≤ F.mean fun e τ => ∑ i, 𝟙[¬F.Ok σ i e τ] +
    𝟙[F.BothOk σ τ e] * (F.cell e τ).badIn e + 𝟙[τ < S.T] * (𝟙[F.BothOk σ τ e] * F.unspoiled e τ) := by
  refine F.mean_mono fun e τ le => ?_
  by_cases ok : F.BothOk σ τ e
  · have either : 𝟙[τ < S.T] = 1 - 𝟙[τ = S.T] := by rw [← ind_not, le.lt_iff_ne]
    have rest : 1 - (F.cell e τ).badIn e ≤ F.unspoiled e τ := le_max_right _ _
    rw [ind_of ok, either]
    linarith [sum_nonneg (s := univ) fun i _ => ind_nonneg ¬F.Ok σ i e τ]
  · have large : 𝟙[True] ≤ ∑ i, 𝟙[¬F.Ok σ i e τ] := ind_le_sum fun _ => by simpa [BothOk] using ok
    rw [ind_of_not ok]
    linarith [ind_true, mul_nonneg (ind_nonneg (τ = S.T)) (F.unspoiled_nonneg e τ)]

/-- The second term is made of the parties' queries that are likely at time `τ`. -/
theorem second_term_le : (F.mean fun e τ => 𝟙[F.BothOk σ τ e] * (F.cell e τ).badIn e) ≤
    F.mean fun e τ => ∑ i : Party, ∑ x ∈ O.answered (e.knows i.other S.T), F.risk σ i e τ x := by
  refine F.mean_mono fun e τ le => ?_
  simp only [Cell.badIn, mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
    (O.answered_mono (sdiff_subset.trans (e.knows_mono _ le))) fun x _ _ => F.risk_nonneg σ i e τ x

include sandwich in
/-- By (Time step), the third is made of their queries that are likely at the moment when they are asked. -/
theorem third_term_le : (F.mean fun e τ => 𝟙[τ < S.T] * (𝟙[F.BothOk σ τ e] * F.unspoiled e τ)) ≤
    ∑ i : Party, S.law.ex fun e => ∑ s ∈ range S.T, ∑ q ∈ e.asks i.other s, ∑ x, O.ω q x * F.risk σ i e s x := by
  have known s : F.KnownAt s (F.BothOk σ s) := fun e d hd => forall_congr' fun i => by
    rw [Ok, Ok, load_congr fun r le => congrArg (·.likelihood i) (F.cell_eq hd le)]
  simp only [mean_failed, S.law.ex_sum (range S.T), sum_comm (t := range S.T)]
  refine sum_le_sum fun s hs => ?_
  rw [(S.active s).other.sum_eq]
  exact le_add_of_le_of_nonneg (F.time_step sandwich (known s) (mem_range.1 hs).le (S.active s).other_ne.symm)
    (S.law.ex_nonneg _ fun _ => by positivity)

include sandwich in
theorem spoiled_le : F.spoiled ≤ ∑ i : Party, (1 / σ.L + F.score i.other (F.risk σ i)) := by
  have terms := F.spoiled_le_three_terms σ
  have first := sum_le_sum fun i (_ : i ∈ univ) => F.rarely_not_ok sandwich σ i
  have second := F.second_term_le σ
  have third := F.third_term_le sandwich σ
  simp only [score, mean, sum_add_distrib, Law.ex_add, Law.ex_sum] at terms first second third ⊢
  linarith

/-! ## The rules find those queries -/

/-- Inequality (11.1). A likely query is new to Eve, and the rule of its scale adds it. -/
theorem risk_le (i : Party) (e : S.Execution) (s : ℕ) (x : Q) : F.risk σ i e s x ≤
    (1 / 2) ^ σ.k * 1 + ∑ j ∈ range σ.k, (1 / 2) ^ j * (𝟙[x ∈ (F.apply σ i j).queries e s] - 𝟙[x ∈ F.queries e s]) := by
  have le_one : F.risk σ i e s x ≤ 1 :=
    mul_le_one₀ (ind_le_one _) (Cell.likelihood_nonneg _ _ _) (Cell.likelihood_le_one _ _ _)
  refine (le_dyadic le_one σ.k).trans
    (add_le_add (mul_one _).ge (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)))
  by_cases likely : (1 / 2) ^ (j + 1) ≤ F.risk σ i e s x
  · have pos : 0 < F.risk σ i e s x := lt_of_lt_of_le (by positivity) likely
    have ok : F.BothOk σ s e := by_contra fun large => pos.ne' (by rw [risk, ind_of_not large, zero_mul])
    rw [risk, ind_of ok, one_mul] at likely pos
    have added : x ∈ (F.apply σ i j).queries e s := mem_union_right _ (mem_batch.2 ⟨s, le_rfl, ok i, likely⟩)
    have new : x ∉ F.queries e s := fun old => Cell.entry_notMem_known _ i pos e.table (O.entry_mem_read old _)
    rw [ind_of added, ind_of_not new, sub_zero]
    exact ind_le_one _
  · exact (ind_of_not likely).trans_le (sub_nonneg.2 (ind_mono fun mem => F.subset_apply σ i j e s mem))

theorem score_risk_le (i : Party) : F.score i.other (F.risk σ i) ≤
    (1 / 2) ^ σ.k * ((O.J + O.β) * S.budget i.other) + ∑ j ∈ range σ.k, (1 / 2) ^ j * F.gain σ i j := by
  refine (F.score_mono _ (F.risk_le σ i)).trans ?_
  simp only [score_add, score_sum, score_mul, score_sub]
  gcongr with j
  exacts [F.score_one_le _, sub_le_sub_right (F.score_le_progress _ (F.subset_apply σ i j)) _]

include sandwich in
/-- **Lemma 11.2 (gain).** -/
theorem le_sum_gain : max F.failure F.loss ≤ 4 / σ.L + ∑ i, ∑ j ∈ range σ.k, (1 / 2) ^ j * F.gain σ i j := by
  have finest : (1 / 2) ^ σ.k * ((O.J + O.β) * (S.budget .alice + S.budget .bob) : ℝ) ≤ 2 / σ.L := by
    rw [one_div_pow, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) σ.L_cast_pos]
    exact_mod_cast σ.enough
  refine (max_le F.failure_le_spoiled (F.loss_le_spoiled sandwich)).trans ((F.spoiled_le sandwich σ).trans ?_)
  have alice := F.score_risk_le σ .alice
  have bob := F.score_risk_le σ .bob
  simp only [Party.sum_both, Party.other, div_eq_mul_inv _ (σ.L : ℝ)] at alice bob finest ⊢
  linarith

end Stepwise.Family
end MerkleOptimal
