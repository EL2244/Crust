import Homomorphic.Gate.Gate
import Homomorphic.Tables.Errors

/-! # The gate rarely errs (Lemma 8.2) -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Finset

theorem tensor_dotProduct {ι : Type} [Fintype ι] (v' v'' s' s'' : ι → F2) (y' y'' : F2) :
    ∑ p, tensor v' y' v'' y'' p * tensor s' 1 s'' 1 p = (y' + v' ⬝ᵥ s') * (y'' + v'' ⬝ᵥ s'') := by
  simp only [tensor, Fintype.sum_prod_type, mul_mul_mul_comm (Option.elim _ y' v'), ← sum_mul_sum]
  simp [Fintype.sum_option, dotProduct]

/-- **Equation (8.4).** The output of the gate is a linear function of the products of key bits. -/
theorem expand_dotProduct {D : Shape} (g : F2 → F2 → F2) (c' c'' : Light D) (s' s'' : Key D) :
    expand g c' c'' ⬝ᵥ tensor s' 1 s'' 1 = g (value s' c') (value s'' c'') := by
  rw [dotProduct]
  simp only [expand, add_mul _ _ (tensor s' 1 s'' 1 _), mul_assoc, sum_add_distrib, ← mul_sum, tensor_dotProduct, ← value.eq_def]
  rcases F2.eq_zero_or_one (value s' c') with h' | h' <;> rcases F2.eq_zero_or_one (value s'' c'') with h'' | h'' <;>
    simp only [h', h'', zero_dotProduct] <;> revert g <;> decide

/-- A product squares the weight. -/
theorem weight_expand_le {D : Shape} (g : F2 → F2 → F2) (c' c'' : Light D) :
    hammingNorm (expand g c' c'') ≤ (D.M * D.ℓ + 1) ^ 2 := by
  let factors (c : Light D) : Finset (Option (Variable D)) := insert none (image some {q | vector c q ≠ 0})
  have few (c) : #(factors c) ≤ D.M * D.ℓ + 1 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (weight_vector_le c)))
  refine (hammingNorm_le_card (s := factors c' ×ˢ factors c'') fun ⟨p, q⟩ outside => ?_).trans
    (by rw [card_product, sq]; exact Nat.mul_le_mul (few _) (few _))
  have vanishes {c p} (h : p ∉ factors c) : p.elim c.2 (vector c) = 0 ∧ p.elim 1 (0 : Key D) = 0 := by
    rcases p with _ | q
    exacts [absurd (mem_insert_self _ _) h,
      ⟨by_contra fun ne => h (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ne⟩))), rfl⟩]
  rcases not_and_or.1 (mem_product.not.1 outside) with h | h <;>
    simp only [expand, tensor, (vanishes h).1, (vanishes h).2, mul_zero, zero_mul, add_zero]

variable {D : ℕ → Shape} {I : ℕ}

/-- **Lemma 8.2.** Here `δ` bounds the error of a change of key. -/
theorem pr_gate_errs_le (valid : ∀ i ≤ I, (D i).Valid) {δ : ℝ} (nonneg : 0 ≤ δ)
    (change : ∀ i < I, ((D i).M * (D i).ℓ + 1 : ℕ) * (D (i + 1)).errorRate ≤ δ) (s' s'' : Key (D I)) (σ : GateSecret D I)
    (g : F2 → F2 → F2) (c' c'' : Light (D I)) :
    ((gateTables s' s'' σ).pr fun T => value (stageKey σ I le_rfl) (gate T g c' c'') ≠ g (value s' c') (value s'' c'')) ≤
      I * δ + (((D I).M * (D I).ℓ + 1) ^ 2 : ℕ) * (D 0).errorRate := by
  have product := pr_combine_errs_le (valid 0 I.zero_le) σ.1 (tensor s' 1 s'' 1) _ 0 (Nat.one_le_pow _ _ (Nat.succ_pos _))
    (weight_expand_le g c' c'')
  rw [zero_add, expand_dotProduct] at product
  generalize g (value s' c') (value s'' c'') = x at *
  rw [gateTables, Law.pr_prod]
  refine (Law.ex_le_add_pr _ (mul_nonneg I.cast_nonneg nonneg) (fun _ => Law.pr_le_one _ _) fun T right => ?_).trans
    (add_le_add le_rfl product)
  refine pr_scan_le (X := fun j => Light (D j)) (fun i : Fin I => table (σ.2 i) (stageKey σ i i.2.le))
    (fun _ T c => combine T (vector c) c.2) _ (fun j le c => value (stageKey σ j le) c = x) (not_not.1 right) ?_ I le_rfl
  rintro i c rfl
  exact (pr_combine_errs_le (valid _ i.2) _ _ _ _ (Nat.succ_pos _) (Nat.le_succ_of_le (weight_vector_le c))).trans (change i i.2)

theorem sparseGate_errs (valid : ∀ i ≤ I, (D i).Valid) {δ : ℝ} (nonneg : 0 ≤ δ)
    (change : ∀ i < I, ((D i).M * (D i).ℓ + 1 : ℕ) * (D (i + 1)).errorRate ≤ δ) (fresh : (D I).L * (D I).errorRate ≤ 1 / 10) :
    (sparseGate D I).Errs (I * δ + (((D I).M * (D I).ℓ + 1) ^ 2 : ℕ) * (D 0).errorRate) where
  const s b := by simp [sparseGate, value, vector, dense, dotProduct]
  encrypt s x := by
    refine (Law.ex_comm (table s 0) (unif _) _).trans_le (Law.ex_le_const _ fun u => le_trans ?_ fresh)
    have := pr_combine_errs_le (w := (D I).L) (valid I le_rfl) s 0 u x (Nat.succ_pos _) (hammingNorm_le_card_fintype.trans (by simp))
    rwa [dotProduct_zero, add_zero] at this
  gate := pr_gate_errs_le valid nonneg change

end Homomorphic
