import DualDistance.Expander.Draw.Moment
import Shared.Algebra.Graphs.ConnectedSets
import Shared.LinearAlgebra.Binomial
import Shared.LinearAlgebra.Numerical
import Shared.LinearAlgebra.Sums

/-!
# Few variables lie in bad sets

Step 3 of Lemma 6.3. The term of a set `U` in the union bound is a product over the pools that it meets, and the factor
of one pool is small even when it is summed over all subsets of the pool. The pools of a bad set are connected, and
there are only exponentially many connected sets of pools through a given one.
-/

noncomputable section
namespace DualDistance
open Finset Real

/-- In a graph with degrees at most `Δ`, the sum of `(2 Δ²) ^ (-|T|)` over connected sets `T` is at most the number of
vertices. -/
theorem sum_connectedSets_le {P : Type} [Fintype P] [DecidableEq P] {G : SimpleGraph P} [G.LocallyFinite] {Δ : ℕ}
    (hΔ : 0 < Δ) (degree_le : ∀ p, G.degree p ≤ Δ) {𝒯 : Finset (Finset P)}
    (connected : ∀ T ∈ 𝒯, T.Nonempty ∧ (G.induce T).Preconnected) :
    ∑ T ∈ 𝒯, (1 / (2 * Δ ^ 2) : ℝ) ^ #T ≤ Fintype.card P := by
  have through (p : P) : ∑ T ∈ 𝒯 with p ∈ T, (1 / (2 * Δ ^ 2) : ℝ) ^ #T ≤ 1 := by
    rw [sum_comp (fun j => (1 / (2 * Δ ^ 2) : ℝ) ^ j) card]
    refine (sum_le_sum fun j _ => ?_).trans <| (sum_pow_le_two_mul_pow (x := 1 / 2) (m := 1) (by norm_num) le_rfl
      (forall_mem_image.2 fun T hT => card_pos.2 ⟨p, (mem_filter.1 hT).2⟩)).trans (by norm_num)
    have count : #{T ∈ {T ∈ 𝒯 | p ∈ T} | #T = j} ≤ (Δ ^ 2) ^ j := by
      refine (SimpleGraph.card_connectedSets_le (v := p) (k := j) degree_le _ fun T hT => ?_).trans ?_
      · simp only [mem_filter] at hT
        exact ⟨hT.1.2, hT.2, (connected T hT.1.1).2⟩
      · rw [← pow_mul]
        exact Nat.pow_le_pow_right hΔ (by omega)
    calc _ ≤ ((Δ : ℝ) ^ 2) ^ j * (1 / (2 * Δ ^ 2)) ^ j := by rw [nsmul_eq_mul]; gcongr; exact_mod_cast count
      _ = (1 / 2) ^ j := by rw [← mul_pow]; congr 1; field_simp
  calc ∑ T ∈ 𝒯, (1 / (2 * Δ ^ 2) : ℝ) ^ #T ≤ ∑ T ∈ 𝒯, ∑ _p ∈ T, (1 / (2 * Δ ^ 2) : ℝ) ^ #T :=
        sum_le_sum fun T hT => (connected T hT).1.elim fun _ =>
          single_le_sum (f := fun _ => (1 / (2 * Δ ^ 2) : ℝ) ^ #T) fun _ _ => by positivity
    _ = ∑ p, ∑ T ∈ 𝒯 with p ∈ T, (1 / (2 * Δ ^ 2) : ℝ) ^ #T := sum_comm' (by simp)
    _ ≤ Fintype.card P := (sum_le_sum fun p _ => through p).trans (by simp)

namespace SiteGraph
variable {Q k κ ℓ : ℕ} {Γ : SiteGraph Q} {ρ ε : ℝ}

/-! ## The pools of a bad set are connected -/

/-- The pools that `U` meets. -/
def pools (U : Finset (Γ.Variable k ℓ)) : Finset (Γ.Pool k) := U.image Prod.fst

variable (Γ k) in
/-- Two pools are adjacent if their hubs have a common neighbour. -/
abbrev poolGraph : SimpleGraph (Γ.Pool k) := .fromRel fun p p' => ∃ g, p.2 ∈ Γ.hubs g ∧ p'.2 ∈ Γ.hubs g

theorem degree_poolGraph_le (p : Γ.Pool k) : (Γ.poolGraph k).degree p ≤ k * Q ^ 2 :=
  calc (Γ.poolGraph k).degree p ≤ #((univ : Finset (Fin k)) ×ˢ (Γ.sites p.2).biUnion Γ.hubs) :=
        card_le_card fun p' hp' => by
          simpa [sites, and_comm] using ((SimpleGraph.mem_neighborFinset ..).1 hp').2
    _ ≤ k * Q ^ 2 := by
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_left k (card_biUnion_le.trans (by simp [Γ.card_hubs, sites, Γ.card_sites, sq]))

theorem Outcome.Bad.connected [NeZero Q] [NeZero ℓ] {ω : Γ.Outcome k κ ℓ} {U : Finset (Γ.Variable k ℓ)}
    (bad : ω.Bad ε U) (hω : ω ∈ (Γ.draw k κ ℓ).support) : ((Γ.poolGraph k).induce (pools U)).Preconnected := by
  classical
  rw [SimpleGraph.preconnected_iff_forall_cut]
  intro side p hp p' hp'
  obtain ⟨x, hx, pool_x⟩ := mem_image.1 p.2
  obtain ⟨y, hy, pool_y⟩ := mem_image.1 p'.2
  obtain ⟨e, x, hx, y, hy, ⟨a, ha, pool_x⟩, outside⟩ := bad.2.exists_crossing (fun x => ∃ a ∈ side, x.1 = a.1) hx hy
    ⟨p, hp, pool_x⟩ fun ⟨a, ha, eq⟩ => hp' (Subtype.ext (eq.symm.trans pool_y) ▸ ha)
  rw [mem_inter] at hx hy
  exact ⟨a, ha, ⟨y.1, mem_image_of_mem _ hy.2⟩, fun h => outside ⟨_, h, rfl⟩, fun eq => outside ⟨a, ha, eq.symm⟩,
    .inl ⟨e.1, (pool_x ▸ ω.hub_mem hω hx.1 : a.1.2 ∈ _), ω.hub_mem hω hy.1⟩⟩

/-! ## The sets that meet given pools -/

variable (ℓ ε) in
/-- The factor of a pool with `j` members in the set. -/
def poolFactor (j : ℕ) : ℝ := exp (2 - (1 + ε / 4) * (4 - log (j / ℓ))) ^ j

theorem poolFactor_nonneg (j : ℕ) : 0 ≤ poolFactor ℓ ε j := pow_nonneg (exp_pos _).le j

/-- The cost of `j` members of a pool outweighs the number of ways to choose them. -/
theorem choose_mul_poolFactor_le (hε : 0 < ε) (hε₁ : ε ≤ 1) {j : ℕ} (pos : 0 < j) (le : j ≤ ℓ) :
    ℓ.choose j * poolFactor ℓ ε j ≤ j * exp (-1) ^ j / (ℓ : ℝ) ^ (ε / 4) := by
  have hℓ : 0 < ℓ := pos.trans_le le
  have hf : (0 : ℝ) < j / ℓ := by positivity
  have one_member : exp 1 * ℓ / j * exp (2 - (1 + ε / 4) * (4 - log (j / ℓ))) ≤ exp (-1) * (j / ℓ : ℝ) ^ (ε / 4) := by
    rw [show exp 1 * ℓ / j = exp (1 - log (j / ℓ)) by rw [exp_sub, exp_log hf]; field_simp, rpow_def_of_pos hf,
      ← exp_add, ← exp_add, exp_le_exp]
    linarith
  calc ℓ.choose j * poolFactor ℓ ε j ≤ (exp 1 * ℓ / j) ^ j * poolFactor ℓ ε j :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow ℓ j) (poolFactor_nonneg j)
    _ ≤ exp (-1) ^ j * ((j / ℓ : ℝ) ^ (ε / 4)) ^ j := by
        rw [poolFactor, ← mul_pow, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) one_member j
    _ ≤ exp (-1) ^ j * (j / ℓ : ℝ) ^ (ε / 4) := by
        gcongr
        exact pow_le_of_le_one (by positivity)
          (rpow_le_one hf.le (div_le_one_of_le₀ (Nat.cast_le.2 le) ℓ.cast_nonneg) (by positivity)) pos.ne'
    _ ≤ j * exp (-1) ^ j / (ℓ : ℝ) ^ (ε / 4) := by
        rw [div_rpow j.cast_nonneg ℓ.cast_nonneg, ← mul_div_assoc, mul_comm]
        gcongr
        exact rpow_le_self_of_one_le (Nat.one_le_cast.2 pos) (by linarith)

/-- The factor of one pool, summed over its nonempty subsets, is at most `ℓ ^ (-ε/4)`. -/
theorem sum_poolFactor_le (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∑ s : Finset (Fin ℓ) with 0 < #s, poolFactor ℓ ε #s ≤ 1 / (ℓ : ℝ) ^ (ε / 4) :=
  calc ∑ s : Finset (Fin ℓ) with 0 < #s, poolFactor ℓ ε #s
      ≤ (∑ j ∈ range (ℓ + 1), j * exp (-1) ^ j) / (ℓ : ℝ) ^ (ε / 4) := by
        rw [sum_filter, ← powerset_univ, sum_powerset_apply_card fun j => if 0 < j then poolFactor ℓ ε j else 0,
          card_univ, Fintype.card_fin, sum_div]
        refine sum_le_sum fun j hj => ?_
        rcases j.eq_zero_or_pos with rfl | pos
        · simp
        · rw [ite_eq_left pos, nsmul_eq_mul]
          exact choose_mul_poolFactor_le hε hε₁ pos (Nat.le_of_lt_succ (mem_range.1 hj))
    _ ≤ 1 / (ℓ : ℝ) ^ (ε / 4) := by
        gcongr
        exact (sum_natCast_mul_pow_le (exp_pos (-1)).le (by numerical) _).trans (by numerical)

/-- The sets that meet exactly the pools in `T` are chosen pool by pool. -/
theorem sum_prod_poolFactor_le (T : Finset (Γ.Pool k)) :
    ∑ U : Finset (Γ.Variable k ℓ) with pools U = T, ∏ p, poolFactor ℓ ε #(members U p) ≤
      (∑ s : Finset (Fin ℓ) with 0 < #s, poolFactor ℓ ε #s) ^ #T := by
  let choices (p : Γ.Pool k) : Finset (Finset (Fin ℓ)) := if p ∈ T then univ.filter (0 < #·) else {∅}
  have injective : Function.Injective (members : Finset (Γ.Variable k ℓ) → _) := fun U U' h =>
    Finset.ext fun x => by simpa [members] using Finset.ext_iff.1 (congrFun h x.1) x.2
  calc _ ≤ ∑ s ∈ Fintype.piFinset choices, ∏ p, poolFactor ℓ ε #(s p) := by
        rw [← sum_image (f := fun s : Γ.Pool k → Finset (Fin ℓ) => ∏ p, poolFactor ℓ ε #(s p)) injective.injOn]
        refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun U hU => Fintype.mem_piFinset.2 fun p => ?_)
          fun _ _ _ => prod_nonneg fun _ _ => poolFactor_nonneg _
        have meets : p ∈ T ↔ (members U p).Nonempty := by
          simp [← (mem_filter.1 hU).2, pools, members, Finset.Nonempty]
        by_cases hp : p ∈ T <;> simpa [choices, hp] using meets
    _ = _ := by
        rw [← prod_univ_sum choices fun _ s => poolFactor ℓ ε #s, ← prod_const,
          ← prod_subset (subset_univ T) fun p _ hp => by simp [choices, hp, poolFactor]]
        exact prod_congr rfl fun p hp => by simp only [choices, ite_eq_left hp]

/-! ## The union bound -/

variable [NeZero Q] [NeZero ℓ] (hΓ : Γ.ContractsSmallSets ρ) (hρ : 0 ≤ ρ)
  (hκ : κ * k ^ 2 * exp (4 * k) * ρ ^ (3 / 4 : ℝ) ≤ 1) (hε : 0 < ε)
include hΓ hρ hκ hε

/-- The term of `U` in the union bound is at most a product over the pools. -/
theorem card_mul_pr_bad_le (U : Finset (Γ.Variable k ℓ)) :
    #U * (Γ.draw k κ ℓ).pr (·.Bad ε U) ≤ ∏ p, poolFactor ℓ ε #(members U p) :=
  calc #U * (Γ.draw k κ ℓ).pr (·.Bad ε U) ≤ exp #U * exp (#U - (1 + ε / 4) * ∑ x ∈ U, cost U x) :=
        mul_le_mul (by linarith [add_one_le_exp (#U : ℝ)]) (pr_bad_le U hΓ hρ hκ hε) (Law.pr_nonneg _ _) (exp_pos _).le
    _ = exp (∑ x ∈ U, (2 - (1 + ε / 4) * cost U x)) := by
        rw [← exp_add, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        congr 1
        ring
    _ = exp (∑ p, #(members U p) * (2 - (1 + ε / 4) * (4 - log (fraction U p)))) :=
        congrArg exp (sum_eq_sum_pools U fun p => 2 - (1 + ε / 4) * (4 - log (fraction U p)))
    _ = ∏ p, poolFactor ℓ ε #(members U p) := by simp only [exp_sum, exp_nat_mul, poolFactor, fraction]

/-- **Step 3.** On average, at most `k n` variables lie in bad sets. -/
theorem ex_card_badVars_le (hk : 0 < k) (hε₁ : ε ≤ 1) (hℓ : 2 * (k * Q ^ 2) ^ 2 ≤ (ℓ : ℝ) ^ (ε / 4)) :
    (Γ.draw k κ ℓ).ex (fun ω => #(ω.badVars ε)) ≤ k * Γ.size := by
  classical
  have hQ := NeZero.pos Q
  let connected : Finset (Finset (Γ.Pool k)) := {T | T.Nonempty ∧ ((Γ.poolGraph k).induce T).Preconnected}
  calc (Γ.draw k κ ℓ).ex (fun ω => #(ω.badVars ε))
      ≤ (Γ.draw k κ ℓ).ex fun ω => ∑ U with ω.Bad ε U, (#U : ℝ) :=
        Law.ex_mono _ fun ω => by norm_cast; exact card_biUnion_le
    _ = ∑ U, #U * (Γ.draw k κ ℓ).pr (·.Bad ε U) := by
        simp only [sum_filter, Law.ex_sum, Law.ex_ite, zero_mul, add_zero, mul_comm]
    _ = ∑ T ∈ connected, ∑ U with pools U = T, #U * (Γ.draw k κ ℓ).pr (·.Bad ε U) := by
        rw [sum_fiberwise_eq_sum_filter, sum_filter_of_ne fun U _ ne => ?_]
        obtain ⟨ω, hω, bad⟩ := Law.pr_pos_iff.1 ((Law.pr_nonneg _ _).lt_of_ne' (right_ne_zero_of_mul ne))
        exact mem_filter.2 ⟨mem_univ _, bad.2.nonempty.image _, bad.connected hω⟩
    _ ≤ ∑ T ∈ connected, (1 / (2 * (k * Q ^ 2 : ℕ) ^ 2) : ℝ) ^ #T := sum_le_sum fun T _ => by
        refine ((sum_le_sum fun U _ => card_mul_pr_bad_le hΓ hρ hκ hε U).trans (sum_prod_poolFactor_le T)).trans ?_
        refine pow_le_pow_left₀ (sum_nonneg fun _ _ => poolFactor_nonneg _) ((sum_poolFactor_le hε hε₁).trans ?_) _
        push_cast
        exact one_div_le_one_div_of_le (by positivity) hℓ
    _ ≤ Fintype.card (Γ.Pool k) :=
        sum_connectedSets_le (by positivity) degree_poolGraph_le fun T hT => (mem_filter.1 hT).2
    _ = k * Γ.size := by simp [Γ.card_hub]

end SiteGraph
end DualDistance
