import CliqueToHypergraph.Clique.Recover
import Shared.LinearAlgebra.GrowthTactic

/-!
# Which planted cliques can be found

Circuits in our model find planted cliques of size `C √N`, as the algorithm of Alon, Krivelevich and Sudakov does.
So the model is not too weak, and the `o(√N)` of the planted clique assumption cannot be replaced by `O(√N)`.
Circuits of unbounded size find cliques of size `C log N`, so the assumption is about cost. And no circuit finds a
clique of one vertex, so the model gives nothing away.
-/

noncomputable section

namespace CliqueToHypergraph

open Filter Finset

/-- A clique of size `6 √(T N)` makes any third of the vertices rich. -/
theorem pr_rich_of_large {N κ : ℕ} {T : ℝ} (hκ : κ ≤ N) (hT : 0 ≤ T) (large : 36 * T * N ≤ κ ^ 2) {U : Finset (Fin N)}
    (nonempty : U.Nonempty) (third : N ≤ 3 * U.card) :
    1 - Real.exp (-(κ / 18)) ≤ (uniformSubset N κ).pr fun X => Rich T X U := by
  have third : (N : ℝ) ≤ 3 * U.card := by exact_mod_cast third
  have few := pr_uniformSubset_few hκ U (q := 1 / 3) (by norm_num) (by linarith)
  rw [show (1 / 3 : ℝ) ^ 2 * κ / 2 = κ / 18 by ring] at few
  refine (sub_le_sub_left few 1).trans <| (Law.pr_not _ _).ge.trans <| Law.pr_mono _ fun X share => ⟨nonempty, ?_⟩
  have size : (U.card : ℝ) ≤ N := mod_cast card_finset_fin_le U
  rw [inter_comm]
  linarith [pow_le_pow_left₀ (by positivity) (not_lt.1 share) 2, mul_le_mul_of_nonneg_left size hT]

/-- Circuits of polynomial size find planted cliques of every size from `C √N` up. -/
theorem large_cliques_findable :
    ∃ C : ℕ, ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ, C * √N ≤ κ → κ ≤ N → Findable N κ withClique (N ^ C) 0.9 := by
  classical
  obtain ⟨K, findable⟩ := findable_of_rich
  obtain ⟨C, constant, exponent⟩ : ∃ C, 600 ≤ C ∧ K ≤ C := ⟨600 + K, by omega, by omega⟩
  have logs : ∀ᶠ N : ℕ in atTop, 10000 * 10000 * Real.log N ^ 2 ≤ √N := by growth
  refine ⟨C, ?_⟩
  filter_upwards [logs, eventually_ge_atTop 1000] with N logs hN κ large hκ
  have root : 1 ≤ √N := Real.one_le_sqrt.2 (Nat.one_le_cast.2 (by omega))
  have large : 600 * √N ≤ κ := le_trans (by gcongr; exact_mod_cast constant) large
  have square := pow_le_pow_left₀ (by positivity) large 2
  rw [mul_pow, Real.sq_sqrt N.cast_nonneg] at square
  obtain ⟨U, -, half⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := N / 2) (by simp [Nat.div_le_self])
  have rich := pr_rich_of_large (T := 10000) (U := U) hκ (by norm_num) (by linarith) (card_pos.1 (by omega)) (by omega)
  have rare : Real.exp (-(κ / 18)) ≤ 0.09 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (κ / 18)]
  obtain ⟨find, small, finds⟩ := findable N κ N 10000 hN le_rfl hκ le_rfl (by linarith [N.cast_nonneg (α := ℝ)])
    (by linarith) U (by omega) Unit (fun _ _ => U) 0.91 (by rw [Fintype.card_unit]; omega)
    (fun _ _ => (Easy.const _).mono N.zero_le) (fun _ => ⟨fun _ => Subset.rfl, fun _ _ _ => rfl⟩) <| by
      simp only [exists_const, Law.pr_eq, Law.ex_const] at rich ⊢
      linarith
  exact ⟨find, small.mono (Nat.pow_le_pow_right (by omega) exponent), le_trans (by norm_num) finds⟩

/-- Exhaustive search finds planted cliques of every size from `32 ln N` up. -/
theorem cliques_findable_by_search :
    ∀ᶠ N : ℕ in atTop, ∀ κ : ℕ, 32 * Real.log N ≤ κ → κ ≤ N → ∃ W, Findable N κ withClique W 0.9 := by
  classical
  have estimates : ∀ᶠ N : ℕ in atTop, (0 : ℝ) < N ∧ Real.log 1000 + 1 ≤ Real.log N := by growth
  filter_upwards [estimates] with N ⟨pos, log⟩ κ large hκ
  have unlikely : 1000 * N ≤ 2 ^ (κ / 8) := by
    have eighth : (κ : ℝ) ≤ 8 * (κ / 8 : ℕ) + 8 := by exact_mod_cast (by omega : κ ≤ 8 * (κ / 8) + 8)
    generalize κ / 8 = j at *
    suffices h : (1000 * N : ℝ) ≤ 2 ^ j by exact_mod_cast h
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) pos.ne', Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos two_pos) j.cast_nonneg]
  refine ⟨_, fun G v => ∃ S, (toSimpleGraph G).IsNClique κ S ∧ v ∈ S, .table _,
    Law.const_le_ex_support _ fun X hX => ?_⟩
  obtain rfl := card_of_mem_uniformSubset hκ hX
  refine le_trans (by norm_num) <| (sub_le_sub_left (pr_other_clique_le X unlikely) 1).trans <|
    (Law.pr_not _ _).ge.trans <| Law.pr_mono_support _ fun G hG unique v => decide_eq_true_iff.trans ?_
  exact ⟨fun ⟨S, clique, hv⟩ => not_not.1 (fun ne => unique ⟨S, ne, clique⟩) ▸ hv,
    fun hv => ⟨X, isNClique_planted hG, hv⟩⟩

/-- A clique of one vertex leaves no trace in the graph, so it is hard to find. -/
theorem single_vertex_hard : CliquesAreHard fun _ => 1 := by
  refine fun C => (eventually_ge_atTop 2).mono fun N hN ⟨find, _, often⟩ => absurd (often.trans ?_)
    (show ¬ (0.9 : ℝ) ≤ 1 / 2 by norm_num)
  have one : 1 ≤ N := by omega
  have no_trace (X) (hX : X ∈ (uniformSubset N 1).support) : withClique X = unif (Graph N) := by
    have outside (e : Edge 2 N) : ¬ e.1 ⊆ X := fun inside => by
      simpa [card_of_mem_uniformSubset one hX] using card_le_card inside
    simp only [withClique, outside, decide_false, Bool.or_false, Law.map_id]
  have guess (S) : (uniformSubset N 1).mass S ≤ 1 / 2 := by
    rw [uniformSubset_eq one, mass_unifOn, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_one_right]
    split_ifs
    exacts [one_div_le_one_div_of_le two_pos (by exact_mod_cast hN), by norm_num]
  calc _ = (uniformSubset N 1).ex fun X => (unif (Graph N)).pr fun G => X = marked (find G) :=
        Law.ex_congr_support _ fun X hX => by simp only [no_trace X hX, Finset.ext_iff, mem_marked, Iff.comm]
    _ = (unif (Graph N)).ex fun G => (uniformSubset N 1).mass (marked (find G)) := Law.ex_comm _ _ _
    _ ≤ 1 / 2 := Law.ex_le_const _ fun _ => guess _

end CliqueToHypergraph
