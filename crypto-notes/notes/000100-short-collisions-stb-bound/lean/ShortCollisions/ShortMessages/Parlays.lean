import ShortCollisions.Runs.Exploration

/-!
# Bets on several answers at once

A parlay is won if each of several new answers lands in its target. Let a family of parlays have total winning probability `w`.
They may be won together in great numbers, since they may share positions. But the number that are won at *disjoint* positions has
an exponential tail beyond `2 w`.
-/

noncomputable section
namespace ShortCollisions
open Real Fintype

/-- Every family has a disjoint subfamily that meets every member. This is Vitali's covering lemma when all sizes are equal. -/
theorem exists_maximal_packing {P ι E : Type} [Finite P] [Nonempty ι] (good : P → Prop) (part : P → ι → E) :
    ∃ family : Finset P, (∀ a ∈ family, good a) ∧ (∀ a ∈ family, ∀ a' ∈ family, ∀ i i', part a i = part a' i' → a = a') ∧
      ∀ a, good a → ∃ a' ∈ family, ∃ i i', part a i = part a' i' := by
  obtain ⟨family, all, disjoint, meets⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement (Set.range <| part ·) {a | good a}
    0 2 one_lt_two (by simp) 0 (by simp) fun _ _ => Set.range_nonempty _
  lift family to Finset P using family.toFinite
  refine ⟨family, all, fun a ha a' ha' i i' e => disjoint.elim_set ha ha' _ ⟨i, e⟩ ⟨i', rfl⟩, fun a ha => ?_⟩
  obtain ⟨a', mem, ⟨_, ⟨i, rfl⟩, i', e⟩, -⟩ := meets a ha
  exact ⟨a', mem, i, i', e.symm⟩

namespace Exploration
variable {Ω Q R V I : Type} [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] [Fintype I]
  {M : Model Ω Q R V} (E : Exploration M I)

/-- The target is always known before position `i`. For the oracle `F` the query there is new, and its answer is in the target. -/
structure Foresees (i : I) (target : Ω → R → Prop) (F : Ω) : Prop where
  known : ∀ F F', E.SameBefore i F F' → target F' = target F
  new : E.New F i
  hit : target F (E.answer F i)

/-- The probabilities of the legs multiply, up to the factor of two for each that lazy sampling allows. -/
theorem parlay (few : 2 * (M.excluded * card I) ≤ card R) {σ : Type} (pos : σ → I) {target : σ → Ω → R → Prop} {p : σ → ℝ}
    (rare : ∀ s F, (unif R).pr (target s F) ≤ p s) (legs : Finset σ) (inj : Set.InjOn pos legs) :
    ((unif Ω).pr fun F => ∀ s ∈ legs, E.Foresees (pos s) (target s) F) ≤ ∏ s ∈ legs, 2 * p s := by
  classical
  have nonneg (s) : 0 ≤ 2 * p s := mul_nonneg zero_le_two ((Law.pr_nonneg _ _).trans (rare s (Classical.arbitrary Ω)))
  induction legs using Finset.induction_on_max_value fun s => E.rank (pos s) with
  | empty => simp
  | insert s legs fresh last ih =>
    by_cases known : ∀ F F', E.SameBefore (pos s) F F' → target s F' = target s F
    swap
    · rw [Law.pr_eq_zero _ fun F h => known (h s (Finset.mem_insert_self _ _)).known]
      exact Finset.prod_nonneg fun s _ => nonneg s
    have earlier (j) (hj : j ∈ legs) : E.rank (pos j) < E.rank (pos s) := (last j hj).lt_of_ne fun e =>
      fresh (inj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self _ _) (E.rank_injective e) ▸ hj)
    -- Whether the earlier legs were won is known before the answer to the last one.
    let sofar (F : Ω) : Prop := ∀ j ∈ legs, E.Foresees (pos j) (target j) F
    have lazy := E.ex_new_le few (pos s) (fun F r => ind (sofar F) * ind (target s F r))
      (fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)) fun F F' same => by
        have : sofar F' ↔ sofar F := forall₂_congr fun j hj => by
          have lt := earlier j hj
          constructor <;> refine fun h => ⟨h.known, ?_, ?_⟩
          · exact (same.new_iff lt.le).1 h.new
          · rw [← h.known F F' (same.mono lt.le), ← same.answer_eq lt]; exact h.hit
          · exact (same.new_iff lt.le).2 h.new
          · rw [h.known F F' (same.mono lt.le), same.answer_eq lt]; exact h.hit
        simp only [this, known F F' same]
    calc _ ≤ (unif Ω).ex fun F => ind (E.New F (pos s)) * (ind (sofar F) * ind (target s F (E.answer F (pos s)))) := by
          simp only [← ind_and, ex_ind, Finset.forall_mem_insert]
          exact Law.pr_mono _ fun F h => ⟨h.1.new, h.2, h.1.hit⟩
      _ ≤ 2 * (unif Ω).ex fun F => ind (sofar F) * p s := lazy.trans (mul_le_mul_of_nonneg_left (Law.ex_mono _ fun F => by
          rw [Law.ex_const_mul, ex_ind]
          exact (ind_mul_le _ (mul_nonneg (ind_nonneg _) (Law.pr_nonneg _ _))).trans (ind_mul_le_ind_mul fun _ => rare s F))
          zero_le_two)
      _ = 2 * p s * (unif Ω).pr sofar := by rw [Law.ex_mul_const, ex_ind]; ring
      _ ≤ _ := by
          rw [Finset.prod_insert fresh]
          exact mul_le_mul_of_nonneg_left (ih (inj.mono (by simp))) (nonneg s)

/-- **Few parlays are won at disjoint positions**, even if they are picked with hindsight. -/
theorem disjoint_parlays (few : 2 * (M.excluded * card I) ≤ card R) {P ι : Type} [Fintype P] [Fintype ι] (pos : P → ι → I)
    {target : P → ι → Ω → R → Prop} {p : P → ι → ℝ} (rare : ∀ a i F, (unif R).pr (target a i F) ≤ p a i) (family : Ω → Finset P)
    (disjoint : ∀ F, ∀ a ∈ family F, ∀ a' ∈ family F, ∀ i i', pos a i = pos a' i' → a = a' ∧ i = i')
    (won : ∀ F, ∀ a ∈ family F, ∀ i, E.Foresees (pos a i) (target a i) F) :
    ExpTail fun F => (family F).card - 2 * ∑ a, ∏ i, 2 * p a i := by
  classical
  have nonneg (a) : 0 ≤ ∏ i, 2 * p a i :=
    Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two ((Law.pr_nonneg _ _).trans (rare a i (Classical.arbitrary Ω)))
  -- Several parlays at disjoint positions are one long parlay.
  have each (t : Finset P) : (unif Ω).pr (t ⊆ family ·) ≤ ∏ a ∈ t, ∏ i, 2 * p a i := by
    by_cases possible : ∃ F, t ⊆ family F
    · obtain ⟨F₀, sub⟩ := possible
      have all := E.parlay few (fun s : P × ι => pos s.1 s.2) (fun s => rare s.1 s.2) (t ×ˢ Finset.univ) fun s hs s' hs' e =>
        Prod.ext_iff.2 (disjoint F₀ _ (sub (Finset.mem_product.1 hs).1) _ (sub (Finset.mem_product.1 hs').1) _ _ e)
      rw [Finset.prod_product] at all
      exact le_trans (Law.pr_mono _ fun F sub s hs => won F _ (sub (Finset.mem_product.1 hs).1) _) all
    · rw [Law.pr_eq_zero _ fun F h => possible ⟨F, h⟩]
      exact Finset.prod_nonneg fun a _ => nonneg a
  simp only [ExpTail, exp_sub, Law.ex_div_const]
  rw [div_le_one (exp_pos _)]
  -- Bound `exp n` by `(1 + 2) ^ n`, expand that as a sum over the subfamilies, and take expectations term by term.
  calc ((unif Ω).ex fun F => exp (family F).card)
      ≤ (unif Ω).ex fun F => ∑ t ∈ Finset.univ.powerset, (∏ _a ∈ t, (2 : ℝ)) * ind (t ⊆ family F) := Law.ex_mono _ fun F =>
        calc exp (family F).card ≤ ∏ _a ∈ family F, (1 + 2 : ℝ) := by
              rw [Finset.prod_const, ← exp_one_pow]
              exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _
          _ = ∑ t ∈ (family F).powerset, (∏ _a ∈ t, (2 : ℝ)) * ind (t ⊆ family F) := by
              rw [Finset.prod_one_add]
              exact Finset.sum_congr rfl fun t ht => by rw [ind_of (Finset.mem_powerset.1 ht), mul_one]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.2 (Finset.subset_univ _))
              fun t _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => zero_le_two) (ind_nonneg _)
    _ ≤ ∏ a, (1 + 2 * ∏ i, 2 * p a i) := by
        rw [Law.ex_sum, Finset.prod_one_add]
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Law.ex_const_mul, ex_ind, Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left (each t) (Finset.prod_nonneg fun _ _ => zero_le_two)
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact prod_one_add_le_exp_sum _ fun a => by linarith [nonneg a]

end Exploration
end ShortCollisions
