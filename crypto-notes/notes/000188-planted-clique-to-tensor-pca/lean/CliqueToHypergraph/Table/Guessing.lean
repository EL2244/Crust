import CliqueToHypergraph.Table.Problem
import CliqueToHypergraph.Table.Cloning
import CliqueToHypergraph.Clique.Subsets
import Shared.Complexity.Math.Counting

/-!
# Giving the solver exactly what it expects

The solver expects a hidden set that is uniform and has the size `s`, and the bias `θ`. We have a table with one sign
for each set of vertices, whose hidden set and bias are larger and unknown. So we guess the bias, and an initial segment
of the vertices that has exactly `s` of the hidden ones. We clone the signs in this segment down to the bias `θ`, and
shuffle the vertices.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {d n s : ℕ}

/-- The set of the vertices of a tuple. -/
def Support.of (I : Fin d → Fin n) : Support d n := ⟨univ.image I, I, rfl⟩

theorem Support.card_le : Fintype.card (Support d n) ≤ n ^ d :=
  (Fintype.card_le_of_surjective Support.of fun ⟨_, I, h⟩ => ⟨I, Subtype.ext h⟩).trans (by simp)

theorem Support.card_tuples_le (σ : Support d n) : (univ.filter fun I => Support.of I = σ).card ≤ d ^ d := by
  have subset : (univ.filter fun I => Support.of I = σ) ⊆ Fintype.piFinset fun _ => σ.1 := fun I hI =>
    Fintype.mem_piFinset.2 fun l => (mem_filter.1 hI).2 ▸ mem_image_of_mem I (mem_univ l)
  obtain ⟨I, hI⟩ := σ.2
  refine (card_le_card subset).trans ((Fintype.card_piFinset_const _ _).trans_le (Nat.pow_le_pow_left ?_ d))
  exact hI ▸ card_image_le.trans (by simp)

/-- After a random shuffle of the vertices, the solver works for every hidden set of the right size. -/
theorem TableSolvable.every_set {θ p : ℝ} {W : ℕ} (h : TableSolvable d n s θ W p) :
    ∃ solve : Tensor d n Bool → Law (Fin n → Bool), RandomCirc W solve ∧ ∀ S : Finset (Fin n), S.card = s →
      p ≤ (plantedTable d θ S).ex fun x => (solve x).pr fun V => Rich (√(√n)) S (marked V) := by
  obtain ⟨solve, small, succeeds⟩ := h
  refine ⟨fun x => (unif (Equiv.Perm (Fin n))).map fun π v => solve (fun I => x (π.symm ∘ I)) (π v),
    .coins _ fun π => .pi fun v => localCirc_apply (small.comp_proj (by fun_prop)) _, fun S hS => ?_⟩
  rw [uniformSubset_eq (hS ▸ card_finset_fin_le S), ← law_perm_map_finset _ hS, ex_law] at succeeds
  refine succeeds.trans_eq (Eq.trans (Law.ex_congr _ fun π => ?_) (Law.ex_comm _ _ _))
  have shuffled : plantedTable d θ (S.map π.toEmbedding) = (plantedTable d θ S).map fun x I => x (π.symm ∘ I) := by
    rw [plantedTable, plantedTable, planted_map_comp _ _ π.symm.injective.comp_left]
    simp only [mem_map_equiv, Function.comp]
  rw [shuffled]
  refine (plantedTable d θ S).pr_congr fun x => ?_
  have moved (V : Fin n → Bool) : marked V = (marked fun v => V (π v)).map π.toEmbedding := by
    ext; simp only [mem_map_equiv, mem_marked, Equiv.apply_symm_apply]
  simp only [Rich, moved (solve _), ← map_inter, card_map, map_nonempty]

/-- Some initial segment of the vertices contains exactly `s` elements of `Y`. -/
theorem exists_segment (Y : Finset (Fin n)) (h : s ≤ Y.card) :
    ∃ ℓ : Fin (n + 1), (Y.filter fun v => v.val < ℓ.val).card = s := by
  obtain rfl | lt := h.eq_or_lt
  · exact ⟨Fin.last n, by simp⟩
  · exact ⟨(Y.orderEmbOfFin rfl ⟨s, lt⟩).castSucc, card_filter_lt_orderEmbOfFin rfl ⟨s, lt⟩⟩

private theorem exists_fraction_above {G : ℕ} (hG : 0 < G) {b : ℝ} (nonneg : 0 ≤ b) (le : b ≤ 1) :
    ∃ j : Fin (G + 1), b ≤ j.val / G ∧ j.val / G ≤ b + 1 / G := by
  have hG : (0 : ℝ) < G := Nat.cast_pos.2 hG
  refine ⟨⟨⌈b * G⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.2 (mul_le_of_le_one_left hG.le le))⟩,
    (le_div_iff₀ hG).2 (Nat.le_ceil _), (div_le_iff₀ hG).2 ?_⟩
  rw [add_mul, one_div_mul_cancel hG.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg nonneg hG.le)).le

/-- A solver for planted tables gives a circuit that lists a rich set from a table of independent signs, one for each
set of at most `d` vertices, whose hidden set `Y` and bias `b` are large enough. -/
theorem lists_of_independent (d : ℕ) : ∃ K : ℕ, ∀ (n s Z : ℕ) (θ T p : ℝ), 2 ≤ n → n ≤ Z → T ≤ √(√n) →
    TableSolvable d n s θ Z p → ∃ win : (Support d n → Bool) → Finset (Fin n) → ℝ, Lists (Z ^ K) T win ∧
      ∀ (Y : Finset (Fin n)) (b : ℝ), s ≤ Y.card → 0 < b → b ≤ 1 → 2 * ((d ^ d : ℕ) * |θ|) ≤ b →
        p - 1 / n ≤ (planted b fun σ : Support d n => σ.1 ⊆ Y).ex (win · Y) := by
  apply Exists.intro
  intro n s Z θ T p hn hZ hT solvable
  obtain ⟨solve, small, succeeds⟩ := solvable.every_set
  have hG : 0 < n ^ (d + 1) := pow_pos (by omega) _
  let bias (j : Fin (n ^ (d + 1) + 1)) : ℝ := j.val / (n ^ (d + 1) : ℕ)
  let Bias := {j // 0 < bias j ∧ 2 * ((d ^ d : ℕ) * |θ|) ≤ bias j}
  choose clone cheap clones using fun guess : Bias × Fin (n + 1) =>
    exists_cloning (Support.of (d := d) (n := n)) (m := fun I => if ∀ l, (I l).val < guess.2.val then θ else 0)
      guess.1.2.1 (div_le_one_of_le₀ (Nat.cast_le.2 guess.1.1.is_le) (Nat.cast_nonneg _))
      (fun σ => Nat.cast_le.2 σ.card_tuples_le) (fun I => by split_ifs <;> simp) guess.1.2.2
  obtain ⟨win, lists, best⟩ := Lists.every fun guess => (small.lists T).after (cheap guess)
  refine ⟨win, lists.mono ?_, fun Y b hY pos le faint => ?_⟩
  · rw [Fintype.card_prod]
    refine (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)) 1)).trans ?_
    poly_size
  obtain ⟨ℓ, hℓ⟩ := exists_segment Y hY
  obtain ⟨j, above, near⟩ := exists_fraction_above hG pos.le le
  let guess : Bias × Fin (n + 1) := (⟨j, pos.trans_le above, faint.trans above⟩, ℓ)
  -- If the bias were exactly the guess, the solver would see exactly what it expects.
  have ideal : p ≤ (planted (bias j) fun σ : Support d n => σ.1 ⊆ Y).ex (win · Y) := by
    have expected : plantedTable d θ (Y.filter fun v => v.val < ℓ.val)
        = (planted (bias j) fun σ : Support d n => σ.1 ⊆ Y).bind (clone guess) := by
      rw [clones guess, plantedTable, planted_eq]
      simp only [Support.of, image_subset_iff, mem_univ, true_imp_iff, mem_filter, forall_and, ite_and, guess]
    refine (succeeds _ hℓ).trans ?_
    rw [expected]
    exact Law.ex_mono (planted _ _) fun z =>
      le_trans (Law.ex_mono _ fun x => Law.pr_mono _ fun V h => h.mono hT (filter_subset _ _)) (best guess z Y)
  have close : Close (1 / n) (planted (bias j) fun σ : Support d n => σ.1 ⊆ Y) (planted b fun σ => σ.1 ⊆ Y) := by
    refine (close_signs _ _).mono ((sum_le_sum (g := fun _ => 1 / ((n ^ (d + 1) : ℕ) : ℝ)) fun σ _ => ?_).trans ?_)
    · split_ifs
      · rw [abs_of_nonneg (sub_nonneg.2 above)]; linarith
      · rw [sub_self, abs_zero]; linarith
    · have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 Support.card_le) (by positivity)).trans_eq
        (by push_cast; rw [pow_succ]; field_simp)
  linarith [(abs_le.1 (close.abs_ex_sub_le (lists.nonneg · Y) (lists.le_one · Y))).2]

end CliqueToHypergraph
