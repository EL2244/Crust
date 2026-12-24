import Lueck.Betti
import Lueck.Graphs.Weighted
import Lueck.Nullity.Cofinal
import Lueck.Statements
import Lueck.Theorem

/-!
# The theorem, its corollaries, and the numbered steps
-/

universe u v

open Filter Topology

namespace Lueck

open Setting

theorem main_theorem : MainTheorem.{u} := fun k _ p char pos =>
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right pos.ne'⟩
  have : CharP k (ofPrime p).p := char
  (ofPrime p).exists_counterexample k

theorem conjecture_fails : ConjectureFails.{u} := by
  intro k _ p _ pos
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, -, large, -⟩, ⟨c₂, h₂, -⟩, small⟩ := main_theorem k p pos
  refine ⟨fun independent => ?_, fun integer => ?_⟩
  · exact (one_pos.trans_le large).ne' (independent _ a b M c₁ c₂ L 0 h₁ h₂)
  · obtain ⟨c₃, L, h₃, -, lower, upper⟩ := small 1 one_pos
    obtain ⟨n, rfl⟩ := integer r a b M c₃ L h₃
    have : 0 < n ∧ n < 1 := ⟨mod_cast lower, mod_cast upper⟩
    omega

theorem betti_growth_depends_on_chain : BettiGrowthDependsOnChain := by
  intro p prime
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, -, large, -⟩, ⟨c₂, h₂, -⟩, -⟩ := main_theorem (ZMod p) p prime.out.pos
  obtain ⟨m, X, x, e, E, finite, connected, dimension, betti⟩ := exists_complex M
  refine ⟨m, X, x, finite, connected, dimension, ⟨r, ⟨e⟩⟩, c₁.comap e.toMonoidHom e.injective,
    c₂.comap e.toMonoidHom e.injective, fun n => E (c₁.term n), fun n => E (c₂.term n), fun i hi => ?_⟩
  obtain ⟨χ, shift⟩ := betti i hi
  exact ⟨L + χ, 0 + χ, by linarith, (h₁.add_const χ).congr fun _ => (shift _).symm,
    (h₂.add_const χ).congr fun _ => (shift _).symm⟩

theorem rank_is_not_local : RankIsNotLocal := by
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, -, large, terms⟩, ⟨c₂, h₂, -⟩, -⟩ := main_theorem (ZMod 2) 2 two_pos
  have : Nonempty (Fin b) := nonempty_of_normalizedNullity_pos M _ (one_pos.trans_le (terms 0))
  refine ⟨_, _, (incidence M).boundedDegree c₁, (incidence M).boundedDegree c₂,
    (incidence M).sameLocalLimit c₁ c₂, _, _, ?_, h₁.tendsto_normalizedRank, h₂.tendsto_normalizedRank⟩
  exact (div_lt_div_of_pos_right (by linarith)
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.2 Fintype.card_pos))).ne

/-- A sequence that alternates between two sequences with different limits has no limit. -/
theorem not_tendsto_alternating {u u' : ℕ → ℝ} {L L' : ℝ} (h : Tendsto u atTop (𝓝 L)) (h' : Tendsto u' atTop (𝓝 L'))
    (ne : L ≠ L') : ¬∃ x, Tendsto (fun n => if Even n then u n else u' n) atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  have even : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have odd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp even
  exact ne <| (tendsto_nhds_unique (h.comp even) ((hx.comp even).congr fun n => ite_eq_left (even_two_mul n))).trans
    (tendsto_nhds_unique ((hx.comp odd).congr fun n => ite_eq_right (Nat.not_even_two_mul_add_one n)) (h'.comp odd))

theorem rank_need_not_converge : RankNeedNotConverge := by
  intro p prime
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, -, large, terms⟩, ⟨c₂, h₂, -⟩, -⟩ := main_theorem (ZMod p) p prime.out.pos
  have : Nonempty (Fin b) := nonempty_of_normalizedNullity_pos M _ (one_pos.trans_le (terms 0))
  let c (n : ℕ) := if Even n then c₁ else c₂
  have alternate (f : WeightedGraph → ℝ) (n : ℕ) : f (weightedIncidence M ((c n).term n)) =
      if Even n then f (weightedIncidence M (c₁.term n)) else f (weightedIncidence M (c₂.term n)) :=
    apply_ite (fun c : ResidualChain _ => f (weightedIncidence M (c.term n))) (Even n) c₁ c₂
  refine ⟨fun n => weightedIncidence M ((c n).term n), ?_, ⟨p, fun n => abs_weight_le M _⟩, fun ρ W B β w => ?_, ?_⟩
  · obtain ⟨Δ₁, bound₁⟩ := (incidence M).boundedDegree c₁
    obtain ⟨Δ₂, bound₂⟩ := (incidence M).boundedDegree c₂
    refine ⟨max Δ₁ Δ₂, fun n => ?_⟩
    obtain e | e : c n = c₁ ∨ c n = c₂ := ite_eq_or_eq ..
    all_goals beta_reduce; rw [e]
    exacts [(bound₁ n).trans (le_max_left ..), (bound₂ n).trans (le_max_right ..)]
  · simp only [alternate (·.frequency ρ B β w)]
    exact ⟨_, ((incidence M).tendsto_weightedFrequency _ _ c₁ ρ B β w).if'
      ((incidence M).tendsto_weightedFrequency _ _ c₂ ρ B β w)⟩
  · simp only [alternate (·.normalizedRank p)]
    simp only [normalizedRank_weightedIncidence]
    refine not_tendsto_alternating (((tendsto_const_nhds.sub h₁).const_mul 2).div_const _)
      (((tendsto_const_nhds.sub h₂).const_mul 2).div_const _) ?_
    exact (div_lt_div_of_pos_right (by linarith)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Nat.cast_pos.2 Fintype.card_pos))).ne

theorem sofic_limit_need_not_exist : SoficLimitNeedNotExist.{u} := by
  intro k _ p _ pos
  obtain ⟨r, a, b, M, ⟨c₁, L, h₁, -, large, -⟩, ⟨c₂, h₂, -⟩, -⟩ := main_theorem k p pos
  let c (n : ℕ) := if Even n then c₁ else c₂
  refine ⟨r, a, b, M, fun n => (c n).term n, inferInstance, inferInstance, fun g ne => ?_, ?_⟩
  · filter_upwards [c₁.eventually_eq_one g, c₂.eventually_eq_one g] with n first second
    simp only [c]
    split_ifs
    exacts [mt first ne, mt second ne]
  · refine fun ⟨x, hx⟩ => not_tendsto_alternating h₁ h₂ (one_pos.trans_le large).ne' ⟨x, hx.congr fun n => ?_⟩
    exact apply_ite (fun c : ResidualChain _ => normalizedNullity M (c.term n)) (Even n) c₁ c₂

theorem monotonicity : Monotonicity.{u, v} := fun _ _ _ _ _ _ _ _ _ _ M _ _ _ _ _ => normalizedNullity_le M

theorem limits_along_pChains : LimitsAlongPChains.{u, v} := by
  intro k _ p _ _ Γ _ I J _ M c hc
  obtain ⟨L, h⟩ := hc.exists_hasLimit M
  refine ⟨L, h, fun c' cofinal => ?_⟩
  obtain ⟨L', h'⟩ := cofinal.1.exists_hasLimit M
  exact ⟨L', h', h'.nonneg, h'.le_of_isCofinal h cofinal hc⟩

theorem settings_exist : SettingsExist := ⟨fun p hp => ⟨@ofPrime p ⟨hp⟩, rfl⟩, ofPrime 2, rfl⟩

theorem group_structure : GroupStructure := fun _ => ⟨toMatrix_injective, bijective_lift_γ, N_two⟩

theorem solutions_are_kernel : SolutionsAreKernel := fun _ _ _ _ => ν_eq

theorem few_solutions : FewSolutions := fun _ _ _ _ _ => ν_le

theorem many_solutions : ManySolutions := fun _ _ hm => ⟨exists_solution hm, one_le_ν hm⟩

theorem explicit_chains : ExplicitChains := by
  refine fun S => ⟨?_, ⟨_, S.zero_limit, S.isPChain_unwoundChain _, fun _ => rfl⟩, fun j => ?_, tendsto_index_K⟩
  · obtain ⟨L, h, large⟩ := S.large_limit
    exact ⟨_, L, h, S.isPChain_congruenceChain, fun _ => rfl, large⟩
  · obtain ⟨L, h, bounds⟩ := S.small_limit j
    exact ⟨_, L, h, S.isPChain_unwoundChain _, fun _ => rfl, bounds⟩

theorem cofinal_chains : CofinalChains := by
  intro S
  have : Group.FG S.H := Group.fg_of_surjective bijective_lift_γ.2
  refine ⟨S.isPChain_congruenceChain.exists_isCofinal, fun c cofinal => ?_⟩
  obtain ⟨L, h⟩ := cofinal.1.exists_hasLimit S.M
  rwa [le_antisymm (h.le_of_isCofinal S.zero_limit cofinal (S.isPChain_unwoundChain _)) h.nonneg] at h

end Lueck
