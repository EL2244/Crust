import Superlinear.Selection.Signs
import Shared.LinearAlgebra.Binomial
import Shared.Probability.Uniform

/-! # In a random graph, every small set has a unique neighbor (Step 2 of Lemma 9.2)

Give each left vertex `j` four edges `(j, i)`, which lead to uniformly random right vertices `w (j, i)`. If `s` left
vertices have no unique neighbor, their edges lead to at most `2s` right vertices. This is so unlikely that, in some
graph, it happens to no small set. -/

noncomputable section
namespace Superlinear
open Finset
variable {J : Type} [Fintype J] {m : ℕ}

/-- The probability that all edges in `X` lead into `T`. -/
theorem chance_all_in [NeZero m] {E : Type} [Finite E] (X : Finset E) (T : Finset (Fin m)) :
    ((unif (E → Fin m)).pr fun w => ∀ e ∈ X, w e ∈ T) = (T.card / m : ℝ) ^ X.card := by
  rw [unif_pi, Law.pr_pi_forall_mem _ X fun _ x => x ∈ T, prod_const, pr_unif_mem, Fintype.card_fin]

/-- The union bound over `s` of `N` left vertices and `2s` of `m` right vertices. The usual estimate of binomial
coefficients, with 3 in place of e, gives `(108 N s / m²) ^ s`. -/
theorem crowded_term_le {N s : ℕ} (hs : 0 < s) (hm : 0 < m) (small : 216 * N * s ≤ m ^ 2) :
    N.choose s * (m.choose (2 * s) * ((2 * s : ℕ) / m : ℝ) ^ (s * 4)) ≤ (1 / 2) ^ s := by
  have e := Real.exp_one_lt_three.le
  calc _ ≤ (3 * N / s : ℝ) ^ s * ((3 * m / (2 * s : ℕ) : ℝ) ^ (2 * s) * ((2 * s : ℕ) / m : ℝ) ^ (s * 4)) := by
        gcongr <;> exact (Nat.choose_le_exp_mul_div_pow _ _).trans (by gcongr)
    _ = (108 * N * s / m ^ 2 : ℝ) ^ s := by
        rw [pow_mul, mul_comm s 4, pow_mul, ← mul_pow, ← mul_pow]
        congr 1
        push_cast
        field_simp
        ring
    _ ≤ (1 / 2) ^ s := by
        have : (216 * N * s : ℝ) ≤ m ^ 2 := by exact_mod_cast small
        exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).2 (by linarith)) _

/-- The edges of some `s` left vertices all lead into some `2s` right vertices. -/
def Crowded (s : ℕ) (w : J × Fin 4 → Fin m) : Prop :=
  ∃ S ∈ powersetCard s (univ : Finset J), ∃ T ∈ powersetCard (2 * s) univ, ∀ e ∈ S ×ˢ univ, w e ∈ T

/-- Without a unique neighbor, every right vertex that is reached is reached at least twice. -/
theorem crowded_of_no_uniqueNeighbor (w : J × Fin 4 → Fin m) {S : Finset J} (room : 2 * S.card ≤ m)
    (h : ¬HasUniqueNeighbor (fun j i => w (j, i)) S) : Crowded S.card w := by
  classical
  have shared : 2 * ((S ×ˢ univ).image w).card ≤ (S ×ˢ (univ : Finset (Fin 4))).card := by
    refine mul_card_image_le_card _ _ fun r hr => ?_
    obtain ⟨e, he, rfl⟩ := mem_image.1 hr
    by_contra single
    refine h ⟨e.1, (mem_product.1 he).1, e.2, fun u hu j same => ?_⟩
    exact congrArg Prod.fst (card_le_one.1 (Nat.le_of_lt_succ (Nat.lt_of_not_le single)) (u, j)
      (mem_filter.2 ⟨mem_product.2 ⟨hu, mem_univ _⟩, same⟩) e (mem_filter.2 ⟨he, rfl⟩))
  rw [card_product, card_univ, Fintype.card_fin] at shared
  obtain ⟨T, hT, -, size⟩ :=
    exists_subsuperset_card_eq (subset_univ ((S ×ˢ univ).image w)) (n := 2 * S.card) (by omega) (by simpa using room)
  exact ⟨S, by simp, T, by simpa, fun e he => hT (mem_image_of_mem _ he)⟩

theorem pr_crowded_le [NeZero m] {s : ℕ} (hs : 0 < s) (small : 216 * Fintype.card J * s ≤ m ^ 2) :
    (unif (J × Fin 4 → Fin m)).pr (Crowded s) ≤ (1 / 2) ^ s := by
  refine (Law.pr_exists_mem_le_card_mul _ _ fun S hS =>
    Law.pr_exists_mem_le_card_mul _ _ (p := ((2 * s : ℕ) / m) ^ (s * 4)) fun T hT => ?_).trans ?_
  · rw [chance_all_in, card_product, mem_powersetCard_univ.1 hS, mem_powersetCard_univ.1 hT, card_fin]
  · simpa only [card_powersetCard, card_univ, Fintype.card_fin] using crowded_term_le hs (NeZero.pos m) small

/-- **Step 2 of Lemma 9.2.** There is a graph with `16m` left vertices of degree 4 and `m` right vertices, in which
every nonempty set of at most `m / 4096` left vertices has a unique neighbor. -/
theorem exists_uniqueNeighbor_expander (hm : 0 < m) (hJ : Fintype.card J ≤ 16 * m) :
    ∃ edge : J → Fin 4 → Fin m, ∀ S : Finset J, S.Nonempty → 4096 * S.card ≤ m → HasUniqueNeighbor edge S := by
  have : NeZero m := ⟨hm.ne'⟩
  -- The sizes 1, 2, 3, ... are crowded with probabilities of at most 1/2, 1/4, 1/8, ...
  have unlikely : (unif (J × Fin 4 → Fin m)).pr (fun w => ∃ s ∈ Ico 1 (m / 4096 + 1), Crowded s w) < 1 :=
    calc _ ≤ ∑ s ∈ Ico 1 (m / 4096 + 1), (1 / 2 : ℝ) ^ s := by
          refine (Law.pr_exists_mem_le _ _ _).trans (sum_le_sum fun s hs => ?_)
          obtain ⟨positive, small⟩ := mem_Ico.1 hs
          exact pr_crowded_le positive (by nlinarith [Nat.mul_le_mul hJ (by omega : 4096 * s ≤ m)])
      _ < 1 := by
          rw [geom_sum_Ico' (by norm_num) (by omega), div_lt_one (by norm_num)]
          norm_num
  obtain ⟨w, -, uncrowded⟩ := Law.exists_not_of_pr_lt_one _ unlikely
  exact ⟨fun j i => w (j, i), fun S nonempty small => by_contra fun none =>
    uncrowded ⟨S.card, mem_Ico.2 ⟨nonempty.card_pos, by omega⟩, crowded_of_no_uniqueNeighbor w (by omega) none⟩⟩

end Superlinear
