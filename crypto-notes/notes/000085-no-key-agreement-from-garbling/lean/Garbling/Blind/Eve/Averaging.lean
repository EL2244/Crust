import Garbling.Blind.Eve.Iterations
import Garbling.Blind.Eve.Coins

/-!
# A random iteration is unlikely to be exceptional

Eve performs a random number of iterations, at most `n²`, and outputs the key of the last. She does as well as the
attack by requests, unless this iteration finds a new valid garbled pair. All the iterations together find at most `n`,
so her extra losses add up to at most `2 n`, and are `2 / n` on average.
-/

noncomputable section
namespace Garbling.Blind.Eve
open Cryptography Classical

variable {σ : Setting} {cost v : ℕ} {f : Strategy σ} {fs : List (Strategy σ)} {ω : Execution σ} {ν : Law (Strategy σ)}

section
variable (cost fs ω)

/-- The eavesdropper whose iterations use the strategies `fs`, the last one first. She gives up rather than exceed the
given cost. -/
def attack (tr : List σ.C.Msg) : QueryAlg EveQuery Answer σ.C.Key :=
  (iterate σ (fs.map (· tr))).cutOff EveQuery.length default cost

/-- By how much the test `T` prefers Alice's key to hers. -/
def attackGap (T : σ.C.Outcome → Prop) : ℝ :=
  σ.gap T (outcomeOf ω) ((attack cost fs (outcomeOf ω).1).run (eveOracle σ.F ω.1))

/-- Her queries in the execution `ω`, if she does not give up. -/
def queriesOf : List EveQuery := queries σ ω.1 (fs.map (· (outcomeOf ω).1))

/-- (Collision) occurs, or the parties or Eve guess a garbled circuit. -/
def Unlucky : Prop := ¬CollisionFree σ.x ω.1 ∨
  Guesses σ.F σ.x ω.1 ∅ ((realOf ω).map .ask ++ (attack cost fs (outcomeOf ω).1).asked (eveOracle σ.F ω.1))

/-- The number of valid garbled pairs that she has evaluated, cut off at `n`. -/
def found : ℕ := min σ.n (hits ω.1 (queriesOf fs ω)).card

/-- The entries that the next iteration has to leave alone: the closure, unless bad luck has made it too large. -/
def guarded : Finset Query :=
  if (closure σ.F ω.1 (realOf ω) (queriesOf fs ω)).card ≤ σ.n then closure σ.F ω.1 (realOf ω) (queriesOf fs ω) else ∅

end

/-- Eve's coins: the strategies of a random number of iterations, from 1 to `n²`. -/
def coins (pos : 0 < σ.n) (ν : Law (Strategy σ)) : Law (List (Strategy σ)) :=
  (unifOn (Finset.range (σ.n ^ 2)) (Finset.nonempty_range_iff.2 (Nat.pow_pos pos).ne')).bind fun i => samples ν (i + 1)

/-- The expected number of valid garbled pairs that `i` iterations find. -/
def meanFound (ν : Law (Strategy σ)) (i : ℕ) : ℝ := (samples ν i).ex fun fs => (executions σ).ex fun ω => found fs ω

variable (σ) in
/-- The cost of the small garblings and of `n²` iterations, each with a budget of `v` values. -/
def totalCost (v : ℕ) : ℕ := ∑ q ∈ smallQueries σ.x, q.length + 2 * (σ.n ^ 3 * (v * σ.Λ) + σ.n ^ 5 * v ^ 2)

theorem card_guarded_le (fs : List (Strategy σ)) (ω : Execution σ) : (guarded fs ω).card ≤ σ.n := by
  unfold guarded; split_ifs with h; exacts [h, Nat.zero_le _]

theorem hits_subset_cons : hits ω.1 (queriesOf fs ω) ⊆ hits ω.1 (queriesOf (f :: fs) ω) :=
  hits_mono (by rw [queriesOf, queriesOf, List.map_cons, queries_cons]; exact List.subset_append_left _ _)

/-- The parties followed by Eve are one algorithm with at most `2 n + cost` queries, which is unlikely to guess. -/
theorem pr_unlucky_le (cost : ℕ) (fs : List (Strategy σ)) : (executions σ).pr (Unlucky cost fs) ≤
    σ.table.pr (¬CollisionFree σ.x ·) + (2 * σ.n + cost : ℕ) / (σ.x : ℝ) ^ 18 := by
  rw [executions, Law.pr_prod']
  refine Law.ex_le_const _ fun m => (Law.pr_or_le _ _ _).trans (add_le_add le_rfl ?_)
  have cheap : (((σ.C.rest σ.n [] m).subst fun q => .query (.ask q)).bind fun o => attack cost fs o.1).CostsAtMost
      EveQuery.length (2 * σ.n + cost) :=
    ((σ.C.rest_cost _ _ _).subst fun q => QueryAlg.costsAtMost_query.2 (Nat.le_refl (EveQuery.ask q).length)).bind
      fun _ => QueryAlg.costsAtMost_cutOff _ _ _ _
  have positive : ∀ Q : EveQuery, 1 ≤ Q.length
    | .ask q => le_trans (by decide) q.four_le_length
    | .reveal e _ => le_trans (by decide) ((Query.eval e).four_le_length.trans (Nat.le_add_right _ _))
  have few := QueryAlg.atMost_iff_costsAtMost.2 (cheap.of_le positive le_rfl)
  refine (Law.pr_mono _ fun H h => ?_).trans (pr_guesses_le σ.free σ.x_pos few)
  simp only [QueryAlg.asked_bind, QueryAlg.asked_subst, QueryAlg.run_subst, QueryAlg.asked_query, ← List.map_eq_flatMap]
  exact h

variable (pos : 0 < σ.Λ) (enough : totalCost σ v ≤ cost)
include pos enough

/-- Without a collision, Eve never has to give up. -/
theorem cost_queriesOf_le (free : CollisionFree σ.x ω.1) (few : fs.length ≤ σ.n ^ 2)
    (cheap : ∀ A ∈ fs.map (· (outcomeOf ω).1), A.CostsAtMost (Request.price σ.Λ) (v * σ.Λ)) :
    ((queriesOf fs ω).map EveQuery.length).sum ≤ cost := by
  have served := (served_queries pos free cheap).mono (Nat.mul_le_mul_right _ ((List.length_map _).trans_le few))
  exact le_trans (Nat.le_of_mul_le_mul_left (served.cost.trans_eq (by rw [totalCost]; ring)) (Nat.pow_pos (n := 2) pos))
    enough

/-- The last iteration does as well as its strategy, unless it is exceptional or Eve is unlucky. -/
theorem attackGap_le (few : fs.length < σ.n ^ 2)
    (cheap : ∀ g ∈ f :: fs, ∀ tr, (g tr).CostsAtMost (Request.price σ.Λ) (v * σ.Λ)) (T : σ.C.Outcome → Prop)
    (ω : Execution σ) :
    attackGap cost (f :: fs) ω T ≤ idealGap T (guarded fs ω) ω f + 2 * ((found (f :: fs) ω : ℝ) - found fs ω) +
      2 * if Unlucky cost (f :: fs) ω then 1 else 0 := by
  replace cheap : ∀ A ∈ (f :: fs).map (· (outcomeOf ω).1), A.CostsAtMost (Request.price σ.Λ) (v * σ.Λ) :=
    List.forall_mem_map.2 fun g hg => cheap g hg _
  have grows := hits_subset_cons (f := f) (fs := fs) (ω := ω)
  have more : (found fs ω : ℝ) ≤ found (f :: fs) ω := Nat.cast_le.2 (min_le_min le_rfl (Finset.card_le_card grows))
  -- The two gaps never differ by more than 2.
  have above : attackGap cost (f :: fs) ω T ≤ 1 := σ.gap_le_one _ _ _
  have below : -1 ≤ idealGap T (guarded fs ω) ω f := by
    unfold idealGap score; split_ifs; exacts [σ.neg_one_le_gap _ _ _, by norm_num]
  split_ifs with unlucky
  · linarith
  -- With luck, Eve does not give up, and Lemma A.25 applies.
  obtain ⟨free, honest⟩ := not_or.1 unlucky
  replace free := not_not.1 free
  obtain ⟨run, asked⟩ := QueryAlg.cutOff_of_le (O := eveOracle σ.F ω.1) default
    (A := iterate σ ((f :: fs).map (· (outcomeOf ω).1))) (cost_queriesOf_le pos enough (fs := f :: fs) free few cheap)
  rw [attack, asked] at honest
  obtain ⟨small, bounded⟩ := (served_queries pos free cheap).careful.card_le honest ((σ.C.rest_cost _ _ _).sum_le _)
  by_cases ordinary : (hits ω.1 (queriesOf (f :: fs) ω)).card ≤ (hits ω.1 (queriesOf fs ω)).card
  · -- An iteration that is not exceptional is served correctly, by Lemma A.26.
    rw [idealGap, guarded, ite_eq_left ((Finset.card_le_card (closure_mono grows)).trans small), score]
    split_ifs with harmless
    · rw [attackGap, attack, run, List.map_cons, run_iterate pos free (fun A mem => cheap A (.tail _ mem)) harmless
        (Finset.eq_of_subset_of_card_le grows ordinary).ge]
      linarith
    · linarith
  · -- An exceptional one raises the count.
    have bounded : (hits ω.1 (queriesOf (f :: fs) ω)).card ≤ σ.n := bounded
    have : (found fs ω : ℝ) + 1 ≤ found (f :: fs) ω := by
      exact_mod_cast (by unfold found; omega : found fs ω + 1 ≤ found (f :: fs) ω)
    linarith

variable {δ ε : ℝ} (breaks : Breaks ν (v * σ.Λ) δ) (lucky : ∀ fs, (executions σ).pr (Unlucky cost fs) ≤ ε)
include breaks lucky

/-- The loss when Eve stops after `i + 1` iterations. The guarded entries depend only on the first `i`, so the strategy
of the last is as good as ever. -/
theorem ex_attackGap_le (T : σ.C.Outcome → Prop) {i : ℕ} (lt : i < σ.n ^ 2) :
    ((samples ν (i + 1)).ex fun fs => (executions σ).ex fun ω => attackGap cost fs ω T) ≤
      δ + 2 * ε + 2 * (meanFound ν (i + 1) - meanFound ν i) := by
  simp only [meanFound, samples, Law.ex_bind, Law.ex_map]
  rw [← Law.ex_sub, ← Law.ex_const_mul, ← (samples ν i).ex_const (δ + 2 * ε), ← Law.ex_add]
  refine Law.ex_mono_support _ fun fs hfs => ?_
  obtain ⟨rfl, mem⟩ := of_mem_samples hfs
  refine (ν.ex_mono_support fun f hf => Law.ex_mono _ (attackGap_le pos enough lt
    (List.forall_mem_cons.2 ⟨breaks.cheap f hf, fun g hg => breaks.cheap g (mem g hg)⟩) T)).trans ?_
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const, ← Law.pr_eq]
  have ideal : (ν.ex fun f => (executions σ).ex fun ω => idealGap T (guarded fs ω) ω f) ≤ δ :=
    (Law.ex_comm _ _ _).trans_le (breaks.loss T (guarded fs) (card_guarded_le fs))
  linarith [ν.ex_le_const fun f => lucky (f :: fs)]

/-- The loss when she stops after a random number of iterations. The sum telescopes. -/
theorem ex_coins_le (hn : 0 < σ.n) (T : σ.C.Outcome → Prop) :
    ((coins hn ν).ex fun fs => (executions σ).ex fun ω => attackGap cost fs ω T) ≤ δ + 2 * ε + 2 / σ.n := by
  have start : 0 ≤ meanFound ν 0 := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _
  have finish : meanFound ν (σ.n ^ 2) ≤ σ.n :=
    Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Nat.cast_le.2 (min_le_left _ _)
  rw [coins, Law.ex_bind, ex_unifOn, Finset.card_range, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ i ∈ .range (σ.n ^ 2), (δ + 2 * ε + 2 * (meanFound ν (i + 1) - meanFound ν i)) :=
        Finset.sum_le_sum fun i hi => ex_attackGap_le pos enough breaks lucky T (Finset.mem_range.1 hi)
    _ = σ.n ^ 2 * (δ + 2 * ε) + 2 * (meanFound ν (σ.n ^ 2) - meanFound ν 0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_pow]
    _ ≤ σ.n ^ 2 * (δ + 2 * ε) + 2 * σ.n := by linarith
    _ = _ := by
      have : (σ.n : ℝ) ≠ 0 := by positivity
      push_cast; field_simp

end Garbling.Blind.Eve
