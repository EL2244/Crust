import RigidMatrices.SparseProgram.UnionBound
import Shared.LinearAlgebra.Binomial

/-!
# A bipartite expander

Each of at most `2 n` left vertices sends four edges to random vertices among `n` on the right. Then every small set of
left vertices has more than twice as many neighbors as members, and so some neighbor is reached by only one edge.
-/

noncomputable section

namespace RigidMatrices.SparseProgram

open Finset

variable {L : Type} [Fintype L] {n : ℕ}

/-- The chance that the edges of some `s` vertices end in only `2 s` vertices is at most `2⁻ˢ`. -/
theorem chance_of_crowding {m s : ℕ} (hm : m ≤ 2 * n) (pos : 0 < s) (small : 1024 * s ≤ n) :
    (m.choose s : ℝ) * n.choose (2 * s) * ((2 * s : ℕ) / n) ^ (s * 4) ≤ (1 / 2) ^ s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast pos
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have small : (1024 * s : ℝ) ≤ n := by exact_mod_cast small
  have four : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_three]
  have left : (m.choose s : ℝ) ≤ (4 * (2 * n) / s) ^ s := (Nat.choose_le_exp_mul_div_pow m s).trans (by gcongr)
  have right : (n.choose (2 * s) : ℝ) ≤ (4 * n / (2 * s : ℕ)) ^ (2 * s) :=
    (Nat.choose_le_exp_mul_div_pow n (2 * s)).trans (by gcongr)
  calc _ ≤ (4 * (2 * n) / s : ℝ) ^ s * (4 * n / (2 * s : ℕ)) ^ (2 * s) * ((2 * s : ℕ) / n) ^ (s * 4) := by gcongr
    _ = (512 * s / n : ℝ) ^ s := by
      rw [pow_mul, pow_mul', ← mul_pow, ← mul_pow]
      congr 1
      push_cast
      field_simp
      ring
    _ ≤ (1 / 2) ^ s := pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hn]; linarith) s

/-- Every small set of left vertices has more than twice as many neighbors as members. -/
theorem exists_expander [NeZero n] (card : Fintype.card L ≤ 2 * n) : ∃ head : L × Fin 4 → Fin n,
    ∀ S : Finset L, S.Nonempty → 1024 * #S ≤ n → 2 * #S < #((S ×ˢ univ).image head) := by
  classical
  -- A bad event is that all edges of `s + 1` left vertices end in `2 (s + 1)` right vertices.
  let events : Finset (Σ _ : ℕ, Finset L × Finset (Fin n)) :=
    (range (n / 1024)).sigma fun s => powersetCard (s + 1) univ ×ˢ powersetCard (2 * (s + 1)) univ
  let f (t : Σ _ : ℕ, Finset L × Finset (Fin n)) (e : L × Fin 4) (v : Fin n) : ℝ :=
    if e ∈ t.2.1 ×ˢ univ then if v ∈ t.2.2 then 1 else 0 else 1
  have chance (t) : ∏ e, (∑ v, f t e v) / Fintype.card (Fin n) = (#t.2.2 / n : ℝ) ^ (#t.2.1 * 4) := by
    have edge (e) : (∑ v, f t e v) / Fintype.card (Fin n) = if e ∈ t.2.1 ×ˢ univ then (#t.2.2 / n : ℝ) else 1 := by
      dsimp only [f]
      split_ifs <;> simp [NeZero.ne n]
    simp only [edge]
    rw [Fintype.prod_ite_mem, prod_const, card_product, card_univ, Fintype.card_fin]
  have geometric (k : ℕ) : ∑ s ∈ range k, (1 / 2 : ℝ) ^ (s + 1) = 1 - (1 / 2) ^ k := by
    simp only [pow_succ, ← sum_mul, ← geom_sum_mul_neg]
    norm_num
  have total : ∑ t ∈ events, ∏ e, (∑ v, f t e v) / Fintype.card (Fin n) < 1 := by
    rw [sum_sigma]
    refine lt_of_le_of_lt (b := ∑ s ∈ range (n / 1024), (1 / 2 : ℝ) ^ (s + 1)) (sum_le_sum fun s hs => ?_) ?_
    · rw [sum_congr rfl (g := fun _ => ((2 * (s + 1) : ℕ) / n : ℝ) ^ ((s + 1) * 4)) fun t ht => by
        simp only [mem_product, mem_powersetCard] at ht
        rw [chance, ht.1.2, ht.2.2]]
      simp only [sum_const, card_product, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_mul]
      exact chance_of_crowding card s.succ_pos (by have := mem_range.1 hs; omega)
    · rw [geometric]
      exact sub_lt_self _ (by positivity)
  obtain ⟨head, good⟩ := exists_forall_prod_lt events f (fun _ _ _ => by dsimp only [f]; split_ifs <;> norm_num) total
  refine ⟨head, fun S nonempty small => ?_⟩
  by_contra! crowded
  have pos := nonempty.card_pos
  obtain ⟨T, sub, size⟩ := exists_superset_card_eq crowded (by rw [Fintype.card_fin]; omega)
  refine (good ⟨#S - 1, S, T⟩ ?_).ne (prod_eq_one fun e _ => ?_)
  · simp only [events, mem_sigma, mem_range, mem_product, mem_powersetCard, subset_univ, true_and]
    omega
  · dsimp only [f]
    by_cases mem : e ∈ S ×ˢ univ
    · rw [ite_eq_left mem, ite_eq_left (sub (mem_image_of_mem head mem))]
    · rw [ite_eq_right mem]

/-- Every small set of left vertices has a neighbor that only one of its edges reaches. -/
theorem exists_unique_neighbors [NeZero n] (card : Fintype.card L ≤ 2 * n) : ∃ head : L × Fin 4 → Fin n,
    ∀ S : Finset L, S.Nonempty → 1024 * #S ≤ n →
      ∃ e : L × Fin 4, e.1 ∈ S ∧ ∀ e' : L × Fin 4, e'.1 ∈ S → head e' = head e → e' = e := by
  classical
  obtain ⟨head, expands⟩ := exists_expander card
  refine ⟨head, fun S nonempty small => ?_⟩
  by_contra! shared
  have twice := mul_card_image_le_card (f := head) (S ×ˢ univ) 2 fun v hv => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨e', he', same, ne⟩ := shared e (mem_product.1 he).1
    exact one_lt_card.2 ⟨e', by simp [he', same], e, mem_filter.2 ⟨he, rfl⟩, ne⟩
  have := expands S nonempty small
  rw [card_product, card_univ, Fintype.card_fin] at twice
  omega

end RigidMatrices.SparseProgram
