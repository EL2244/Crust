import Foundations.Prob.Uniform

/-! Bounds showing that only few events out of an independent family occur. -/

noncomputable section

namespace Pke

open Finset

variable {M : Type} [Finite M] {Ω : M → Type} [∀ m, Finite (Ω m)] [∀ m, Nonempty (Ω m)] (E : ∀ m, Ω m → Prop)

/-- The independent events indexed by `S` all occur with probability the product of their probabilities. -/
theorem pr_unif_forall_mem (S : Finset M) :
    ((unif (∀ m, Ω m)).pr fun ω => ∀ m ∈ S, E m (ω m)) = ∏ m ∈ S, (unif (Ω m)).pr (E m) := by
  classical
  have := Fintype.ofFinite M
  have one (m : M) : ((unif (Ω m)).ex fun a => if m ∈ S → E m a then 1 else 0) =
      if m ∈ S then (unif (Ω m)).pr (E m) else 1 := by
    by_cases hm : m ∈ S <;> simp [hm, Law.pr_eq]
  rw [← Fintype.prod_ite_mem]
  simp only [← one, ← ex_unif_prod]
  simp only [Law.pr_eq, prod_boole, mem_univ, forall_const]

/-- Union bound over the possible positions of `J + 1` occurring events. -/
theorem pr_lt_card_le (S : Finset M) (J : ℕ) [∀ m, DecidablePred (E m)] :
    ((unif (∀ m, Ω m)).pr fun ω => J < #{m ∈ S | E m (ω m)}) ≤ (∑ m ∈ S, (unif (Ω m)).pr (E m)) ^ (J + 1) := by
  classical
  calc ((unif (∀ m, Ω m)).pr fun ω => J < #{m ∈ S | E m (ω m)})
      ≤ (unif (∀ m, Ω m)).pr fun ω => ∃ e : Fin (J + 1) ↪ S,
          ∀ m ∈ univ.map (e.trans (.subtype _)), E m (ω m) := by
        refine Law.pr_mono _ fun ω h => ?_
        obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin (J + 1)) (by simpa using h)
        have he' (i) := mem_filter.1 (mem_coe.1 (he ⟨i, rfl⟩))
        exact ⟨e.codRestrict _ fun i => (he' i).1, forall_mem_map.2 fun i _ => (he' i).2⟩
    _ ≤ ∑ e : Fin (J + 1) ↪ S, ∏ i, (unif (Ω (e i))).pr (E (e i)) :=
        (Law.pr_exists_le ..).trans_eq (sum_congr rfl fun e _ => by rw [pr_unif_forall_mem, prod_map]; rfl)
    _ ≤ ∑ f : Fin (J + 1) → S, ∏ i, (unif (Ω (f i))).pr (E (f i)) :=
        (sum_map univ ⟨DFunLike.coe (F := Fin (J + 1) ↪ S), DFunLike.coe_injective⟩
          fun f => ∏ i, (unif (Ω (f i))).pr (E (f i))).symm.trans_le
            (sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => Law.pr_nonneg ..)
    _ = _ := by rw [← sum_coe_sort S, Fintype.sum_pow]

end Pke
