import FoldTower.LineTables
/-! Lists, formats, decoders. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldTowerTests
open PolyMultLevels
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype F]
namespace Code
variable (c : Code B F) {h a : ℕ}

theorem lists (hJ : c.n * (c.k - 1) < a ^ 2) (hk : c.k ≤ a) (U : c.Oracle h)
    (L : Finset (Tab h c.Row)) (hL : ∀ f ∈ L, a ≤ #(c.fit f U)) : #L ≤ JJ c.n c.k a := by
  rcases L.eq_empty_or_nonempty with rfl | h0
  · simp
  choose! S hS hc using fun f hf => exists_subset_card_eq (hL f hf)
  have := johnson univ L S (a := a) (j := c.k - 1) h0 (fun _ => subset_univ _) hc
    fun f hf f' hf' hne => Nat.le_sub_one_of_lt (not_le.1 fun hh => hne (c.tab_eq hh fun x hx =>
      (c.mem_fit.1 (hS f hf (mem_inter.1 hx).1)).trans (c.mem_fit.1 (hS f' hf' (mem_inter.1 hx).2)).symm))
  rw [card_univ, Fintype.card_coe] at this
  unfold JJ
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h2 := c.two
  have e : a - c.k + 1 = a - (c.k - 1) := by omega
  rw [e]
  zify [hJ.le, show c.k - 1 ≤ a by omega]
  exact this

lemma col_eq (f : Tab h c.Row) (x : c.Dom) :
    c.col f x = ∑ I, (c.X I).eval x.1 • fun b => f b I := by
  funext b
  simp only [col, poly, ev, eval_finsetSum, eval_mul, eval_C, eval_map_algebraMap, Finset.sum_apply,
    Pi.smul_apply, Algebra.smul_def, aeval_algebraMap_apply_eq_algebraMap_eval]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem col_mem {W : Submodule B (Tab h F)} {f : Tab h c.Row} (hf : c.InFormat W f) (x : c.Dom) :
    c.col f x ∈ W := by
  rw [col_eq]; exact W.sum_mem fun I _ => W.smul_mem _ (hf I)

theorem format {U : c.Oracle h} {f : Tab h c.Row} (W : Submodule B (Tab h F)) (hU : ∀ x, U x ∈ W)
    (hf : c.k ≤ #(c.fit f U)) : c.InFormat W f := fun I => by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun φ hφ => ?_
  refine Fintype.linearIndependent_iff.1 c.ind (fun I => φ fun b => f b I) ?_ I
  refine eq_zero_of_ev (S := c.fit f U) (deg_lt_mono (deg_sum_lt _ fun I _ =>
    (degree_smul_le _ _).trans_lt (c.deg I)) hf) fun x hx => ?_
  have := (Submodule.mem_dualAnnihilator φ).1 hφ _ (hU x)
  rw [← c.mem_fit.1 hx, col_eq, map_sum] at this
  simp only [ev, eval_finsetSum, eval_smul, map_smul, smul_eq_mul] at this ⊢
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans this

theorem decoder_exists : ∃ dec, c.Decodes dec := by
  refine ⟨fun W S => Classical.epsilon fun g => c.k + 2 * #(S \ c.fitRow g W) ≤ #S, fun W S g hg => ?_⟩
  have h' := Classical.epsilon_spec (p := fun g => c.k + 2 * #(S \ c.fitRow g W) ≤ #S) ⟨g, hg⟩
  show Classical.epsilon _ = g
  generalize Classical.epsilon (fun g => c.k + 2 * #(S \ c.fitRow g W) ≤ #S) = g' at h' ⊢
  refine c.row_eq (S := S \ ((S \ c.fitRow g W) ∪ (S \ c.fitRow g' W))) ?_ fun x hx => ?_
  · have := le_card_sdiff ((S \ c.fitRow g W) ∪ (S \ c.fitRow g' W)) S
    have := card_union_le (S \ c.fitRow g W) (S \ c.fitRow g' W)
    omega
  · simp only [mem_sdiff, mem_union, not_or, not_and, not_not] at hx
    exact (c.mem_fitRow.1 (hx.2.2 hx.1)).trans (c.mem_fitRow.1 (hx.2.1 hx.1)).symm
end Code
end FoldTowerTests
