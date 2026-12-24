import ShortCollisions.ShortMessages.Colouring

/-!
# Deleting a few edges spoils every correct prediction

Take a maximal family of correct predictions with disjoint predicted edges. A random order of the runs turns a fixed fraction of
them into parlays that are won at disjoint positions, and of those there are few.
-/

noncomputable section
namespace ShortCollisions.MD.Short
open Real Fintype

/-- The factor that is lost on predictions of `q` answers in `k` runs, when up to `ν` runs share an edge. -/
def loss (k q : ℕ) (ν : ℝ) : ℝ := 2 * q * (3 * k * q * ν) ^ k

namespace Stage
variable {V Block α ι J : Type} [Fintype V] [Nonempty V] [Fintype Block] [Fintype ι] [Nonempty ι] [Fintype J] {r T k : ℕ}
  {st : Stage V Block α r T} {ν : ℝ}

/-- A family of total weight at most one has a hitting set whose size, divided by `loss`, has an exponential tail. -/
theorem exists_hitting_set (family : J → st.Prediction k ι) (light : ∑ j, (family j).weight ≤ 1) (hk : 1 ≤ k) (hν : 1 ≤ ν) :
    ∃ X : (V × Block → V) → V × Block → Prop, (∀ H, Hits family H (X H)) ∧
      ExpTail fun H => ind (st.SharedBy H ν) * (count (X H) / loss k (card ι) ν) - 2 := by
  classical
  -- The hitting set consists of the predicted edges of a maximal disjoint family of correct predictions.
  choose packing correct disjoint maximal using fun H =>
    exists_maximal_packing (fun j => (family j).Correct H) fun j => (family j).edge H
  refine ⟨fun H x => ∃ j ∈ packing H, ∃ i, x = (family j).edge H i, fun H j h => ?_, ?_⟩
  · obtain ⟨j', mem, i, i', e⟩ := maximal H j h
    exact ⟨i, j', mem, i', e⟩
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hq : (1 : ℝ) ≤ card ι := Nat.one_le_cast.2 card_pos
  have big : (k : ℝ) ≤ k * (card ι * ν) := le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hq hν)
  obtain ⟨W, many, few⟩ : ∃ W : ℕ, 2 * k * (card ι * ν) ≤ W ∧ W ≤ 3 * k * card ι * ν :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  have enough : k ≤ W := Nat.cast_le.1 (by linarith : (k : ℝ) ≤ W)
  have : NeZero W := ⟨by omega⟩
  have pos : (0 : ℝ) < W := by linarith
  -- For a fixed colouring, the members of that family that it suits are parlays won at disjoint positions, so they are few.
  let survivors (c : Fin r → Fin W) (H : V × Block → V) := (packing H).filter fun j => ∀ ρ, (family j).Suits H ρ (c ρ)
  have tail (c : Fin r → Fin W) : ExpTail fun H => (survivors c H).card - 2 * ∑ j, (family j).weight := by
    refine (st.coloured c).disjoint_parlays (by simp) (fun j i => ((family j).seq ((family j).pos i).1, ((family j).pos i).2))
      (target := fun j => (family j).target) (fun j i H => ?_) (survivors c) (fun H j hj j' hj' i i' e => ?_)
      fun H j hj => (correct H j (Finset.mem_filter.1 hj).1).foresees (Finset.mem_filter.1 hj).2
    · rw [pr_unif_eq_count]
      exact div_le_div_of_nonneg_right ((family j).small i H) (Nat.cast_nonneg _)
    · have same : (family j).edge H i = (family j').edge H i' := congrArg (fun p : Fin r × Fin T => (st.runs p.1).query H p.2) e
      obtain rfl := disjoint H j (Finset.mem_filter.1 hj).1 j' (Finset.mem_filter.1 hj').1 i i' same
      have correct := correct H j (Finset.mem_filter.1 hj).1
      exact ⟨rfl, correct.distinct (Prod.ext (le_antisymm (correct.first (same.symm ▸ Prediction.asks_edge i'))
        (correct.first (same ▸ Prediction.asks_edge i))) (Prod.mk.inj e).2)⟩
  -- On average over the colourings, they are a fraction `1 / (2 Wᵏ)` of the family.
  refine (ExpTail.average (unif (Fin r → Fin W)) tail).mono fun H => ?_
  rw [Law.ex_sub, Law.ex_const]
  refine sub_le_sub (le_trans (ind_mul_le_ind_mul fun shared => ?_) (ind_mul_le _ (Law.ex_nonneg _ _ fun _ => Nat.cast_nonneg _)))
    (by linarith)
  have size : (count fun x => ∃ j ∈ packing H, ∃ i, x = (family j).edge H i) ≤ (packing H).card * card ι :=
    count_mem (packing H) ▸ count_le_mul (fun _ h => h) fun j _ => count_le_card_of_surj ((family j).edge H) fun _ h => h
  calc _ ≤ ((packing H).card * card ι : ℝ) / (2 * card ι * W ^ k) :=
        div_le_div₀ (by positivity) size (by positivity) (by unfold loss; gcongr)
    _ = ∑ _j ∈ packing H, 1 / (2 * (W : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    _ ≤ _ := by
        rw [Law.ex_card_filter]
        exact Finset.sum_le_sum fun j hj => (correct H j hj).pr_suits shared enough many

/-- **The hitting set lemma.** Each set of edges `τ` determines a family of predictions of total weight at most one. Except with
probability `exp (-z)`, or if some recent edge is widely shared, each family has a hitting set of size about `z + |τ|`. -/
theorem pr_no_hitting_set (family : (V × Block → Prop) → J → st.Prediction k ι) (light : ∀ τ, ∑ j, (family τ j).weight ≤ 1)
    (hk : 1 ≤ k) (hν : 1 ≤ ν) {L : ℝ} (small : card (V × Block) ≤ exp L) (z : ℝ) :
    ((unif (V × Block → V)).pr fun H => st.SharedBy H ν ∧
      ∃ τ, ¬∃ X, Hits (family τ) H X ∧ count X ≤ loss k (card ι) ν * (z + 3 + L * count τ)) ≤ exp (-z) := by
  choose X hits tail using fun τ => exists_hitting_set (family τ) (light τ) hk hν
  have hq : (0 : ℝ) < card ι := Nat.cast_pos.2 card_pos
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have pos : 0 < loss k (card ι) ν := by unfold loss; positivity
  refine le_trans (Law.pr_mono _ fun H ⟨shared, τ, large⟩ => ⟨τ, ?_⟩) (ExpTail.pr_exists_hint tail small z)
  have := (le_div_iff₀' pos).2 (not_le.1 fun h => large ⟨X τ H, hits τ H, h⟩).le
  rw [ind_of shared]
  linarith

end Stage
end ShortCollisions.MD.Short
