import OneKey.ThreeRounds.Sample
import OneKey.Game.Martingale

/-!
# A sample does not predict the answers

A rule says which answers to a query count as hits, given the earlier queries. For a fixed rule, an answer is a hit about
as often as chance allows. Here the rule depends on samples of two sets that are chosen with hindsight, and the number of
hits can exceed what chance allows only by the cost of the samples. This is the compression argument, in the economical
form of the paper's two lemmas on relative entropy.

We sample the values that face the interior of a chain, and not whole entries. There are then only `N` candidates to begin
with, so the outer permutations need not be fixed in advance.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Cryptography Finset Real

variable {ι X α : Type}

/-- Which steps are hits, given the steps before them. -/
abbrev Rule (ι X : Type) := History ι X → Step ι X → Prop

open Classical in
/-- The number of hits in a history. -/
def hits (Y : Rule ι X) : History ι X → ℝ := sumAlong fun past s => if Y past s then 1 else 0

/-- The mean number of hits for a random rule, step by step. -/
theorem ex_hits_cons {Z : Type} (μ : Law Z) (Y : Z → Rule ι X) (s : Step ι X) (past : History ι X) :
    (μ.ex fun z => hits (Y z) (s :: past)) = (μ.pr fun z => Y z past s) + μ.ex fun z => hits (Y z) past :=
  μ.ex_add _ _

variable [Fintype X]

open Classical in
/-- The answers to the query of `s` that would have been hits. -/
def predicted (Y : Rule ι X) (past : History ι X) (s : Step ι X) : Finset X := {y | Y past ⟨s.letter, s.query, y⟩}

theorem mem_predicted {Y : Rule ι X} {past : History ι X} {s : Step ι X} {y : X} :
    y ∈ predicted Y past s ↔ Y past ⟨s.letter, s.query, y⟩ := by simp [predicted]

/-- The number of predictions in a history. -/
def predictions (Y : Rule ι X) : History ι X → ℝ := sumAlong fun past s => #(predicted Y past s)

variable [DecidableEq ι] [DecidableEq X]

omit [Fintype X] in
theorem mem_table_cons {s : Step ι X} {past : History ι X} {σ : Letter ι} {e : X × X} :
    e ∈ table (s :: past) σ ↔ e ∈ table [s] σ ∨ e ∈ table past σ := by
  simp only [mem_table, List.mem_cons, List.not_mem_nil, or_false, or_or_or_comm]

omit [Fintype X] in
/-- A step reveals an entry of `σ` by a forward query or by an inverse query. -/
theorem mem_table_single {s : Step ι X} {σ : Letter ι} {e : X × X} :
    e ∈ table [s] σ ↔ s.letter = σ ∧ e = (s.query, s.answer) ∨ s.letter = σ.inv ∧ e = (s.answer, s.query) := by
  simp only [mem_table, List.mem_singleton, Step.ext_iff, Prod.ext_iff (x := e), eq_comm (a := s.letter)]
  tauto

omit [Fintype X] in
theorem eq_of_mem_table_single {s : Step ι X} {σ : Letter ι} {e e' : X × X} (h : e ∈ table [s] σ) (h' : e' ∈ table [s] σ) :
    e = e' := by
  have := σ.inv_ne
  rw [mem_table_single] at h h'
  grind

omit [Fintype X] in
theorem fst_eq_of_mem_table_single {s : Step ι X} {σ : Letter ι} {e : X × X} (h : e ∈ table [s] σ) : s.letter.1 = σ.1 :=
  Letter.fst_eq_iff.2 ((mem_table_single.1 h).imp And.left And.left)

variable [Fintype ι]

/-- **Compression.** Suppose that, on average over samples of `V` and `U`, there are at least `many` hits among at most
`few` predictions. Then `many` is at most the cost of the samples plus a multiple of `few / N'`, where `N'` answers are
possible. -/
theorem compression {D : QueryAlg (ι × Bool × X) X α} {q : ℕ} (hD : Within D fun _ => q) {N' t p p' : ℝ} (pos : 0 < N')
    (room : N' + q ≤ Fintype.card X) (ht : 0 ≤ t) (h0 : 0 ≤ p) (h1 : p ≤ 1) (h0' : 0 ≤ p') (h1' : p' ≤ 1) (l l' : ℝ)
    (Y : Finset X × Finset X → Rule ι X) (V U : World ι X → Finset X) {many few : World ι X → ℝ}
    (lower : ∀ ω, many ω ≤ ((sample p (V ω)).prod (sample p' (U ω))).ex fun z => hits (Y z) (history D ω))
    (upper : ∀ ω, (((sample p (V ω)).prod (sample p' (U ω))).ex fun z => predictions (Y z) (history D ω)) ≤ few ω) :
    t * (unif (World ι X)).ex many ≤ cost (Fintype.card X) p l ((unif _).ex fun ω => #(V ω)) +
      cost (Fintype.card X) p' l' ((unif _).ex fun ω => #(U ω)) + (exp t - 1) / N' * (unif (World ι X)).ex few := by
  classical
  let g (ω : World ι X) (z : Finset X × Finset X) : ℝ :=
    t * hits (Y z) (history D ω) - (exp t - 1) / N' * predictions (Y z) (history D ω)
  have fixed (z : Finset X × Finset X) : ((unif (World ι X)).ex fun ω => exp (g ω z)) ≤ 1 := by
    simpa only [sum_boole] using! ex_exp_score_le_one hD univ (fun past s => if Y z past s then 1 else 0)
      (fun _ _ h => (h (mem_univ _)).elim) (fun _ _ => by split_ifs <;> norm_num)
      (fun _ _ => by split_ifs <;> norm_num) pos (fun _ _ => room) ht
  have both := ex_exp_sample_le_one _ h0 h1 l V _ fun S =>
    ex_exp_sample_le_one (unif (World ι X)) h0' h1' l' U (fun ω T => g ω (S, T)) fun T => fixed (S, T)
  have linear := le_trans (Law.ex_mono _ (φ := fun ω => t * many ω - (exp t - 1) / N' * few ω -
    cost (Fintype.card X) p' l' #(U ω) - cost (Fintype.card X) p l #(V ω) + 1) fun ω => ?_) both
  · simp only [cost, Law.ex_add, Law.ex_sub, Law.ex_const_mul, Law.ex_const] at linear ⊢
    linarith
  · have a := mul_le_mul_of_nonneg_left (lower ω) ht
    have b := mul_le_mul_of_nonneg_left (upper ω) (div_nonneg (sub_nonneg.2 (one_le_exp ht)) pos.le)
    refine le_trans ?_ (add_one_le_exp _)
    simp only [g, Law.ex_prod, Law.ex_sub, Law.ex_const_mul, Law.ex_const] at a b ⊢
    linarith

end OneKey.ThreeRounds
