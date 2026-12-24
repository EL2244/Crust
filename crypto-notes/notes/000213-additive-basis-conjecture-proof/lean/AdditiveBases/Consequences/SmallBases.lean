import AdditiveBases.Conjecture.Olson
import AdditiveBases.LinearForms
/-!
# 7.1. Small additive bases

In the variables xᵢ = X^uᵢ - 1, the factor X^v - 1 is a linear form plus terms of higher order, and those disappear in a product
of full length. So Theorem 6.1 gives a nonzero product of full length in the group ring, and that covers everything.
-/
noncomputable section
namespace AdditiveBases
open Finset Module MvPolynomial

/-- At a point with `xᵢ ^ (r + 1) = 0`, only the monomial x₁ʳ ⋯ xₙʳ is left of a homogeneous polynomial of degree `rn`. -/
theorem aeval_of_top_degree {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n r : ℕ} {x : Fin n → A}
    (nil : ∀ i, x i ^ (r + 1) = 0) {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous (r * n)) :
    aeval x f = f.coeff (allExponents n r) • ∏ i, x i ^ r := by
  rw [aeval_def, eval₂_eq', sum_eq_single (allExponents n r)]
  · simp [Algebra.smul_def]
  · intro α hα ne
    obtain ⟨i, large⟩ : ∃ i, r < α i := by
      by_contra! small
      have degree : ∑ i, α i = ∑ _ : Fin n, r := by
        simpa [Finsupp.degree_eq_sum, mul_comm] using not_imp_comm.1 hf.coeff_eq_zero (MvPolynomial.mem_support_iff.1 hα)
      exact ne (Finsupp.ext fun i => by simpa using (sum_eq_sum_iff_of_le fun i _ => small i).1 degree i)
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (pow_eq_zero_of_le large (nil i)))
  · intro h; rw [MvPolynomial.notMem_support_iff.1 h, map_zero, zero_mul]

variable {p q n : ℕ} (divides : p ∣ q)

/-- A vector modulo `q`, taken modulo `p`. -/
def reduce : (Fin n → ZMod q) →+ Fin n → ZMod p := (ZMod.castHom divides (ZMod p)).toAddMonoidHom.compLeft _

/-- A basis modulo `q` spans modulo `p`. -/
theorem span_reduce (b : Basis (Fin n) (ZMod q) (Fin n → ZMod q)) :
    Submodule.span (ZMod p) (Set.range fun j => reduce divides (b j)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => (Submodule.mem_span_range_iff_exists_fun _).2 ?_
  choose v hv using fun i => ZMod.castHom_surjective divides (y i)
  refine ⟨reduce divides (b.repr v), funext fun i => ?_⟩
  rw [← hv, ← congrFun (b.sum_repr v) i, Finset.sum_apply, Finset.sum_apply, map_sum]
  exact sum_congr rfl fun j _ => (map_mul (ZMod.castHom divides (ZMod p)) (b.repr v j) (b j i)).symm

variable (p q) in
/-- The variable xᵢ = X^uᵢ - 1 in the group ring of Z_q^n. -/
def coordinate (i : Fin n) : GroupRing p (Fin n → ZMod q) := factor p (generator (fun _ => q) i)

theorem aeval_linearForm_mem (a : Fin n → ZMod p) :
    aeval (coordinate p q) (linearForm a) ∈ augmentation p (Fin n → ZMod q) := by
  simp only [linearForm_apply, map_sum, map_mul, aeval_X]
  exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (factor_mem_augmentation _)

/-- X^v - 1 is the linear form of `v`, up to terms of order 2. -/
theorem factor_sub_linearForm (v : Fin n → ZMod q) :
    factor p v - aeval (coordinate p q) (linearForm (reduce divides v)) ∈ augmentation p (Fin n → ZMod q) ^ 2 := by
  let error (v : Fin n → ZMod q) := factor p v - aeval (coordinate p q) (linearForm (reduce divides v))
  have zero : error 0 = 0 := by simp only [error, factor_zero, map_zero, sub_self]
  have add (u v) : error (u + v) = error u + (error v + factor p u * factor p v) := by
    simp only [error, factor_add, map_add]; ring
  have square (u v : Fin n → ZMod q) : factor p u * factor p v ∈ augmentation p (Fin n → ZMod q) ^ 2 := by
    rw [pow_two]; exact Submodule.mul_mem_mul (factor_mem_augmentation u) (factor_mem_augmentation v)
  have hv : v ∈ AddSubgroup.closure (Set.range (generator fun _ : Fin n => q)) := by simp [closure_generator]
  change error v ∈ _
  induction hv using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    have : reduce divides (generator (fun _ => q) i) = Pi.single i 1 := by
      ext j; simp [reduce, generator, Pi.single_apply, -ZMod.castHom_apply]
    simp [error, this, coordinate]
  | zero => rw [zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [add]; exact add_mem hu (add_mem hv (square u v))
  | neg v _ hv =>
    rw [← Ideal.add_mem_iff_left _ (add_mem hv (square (-v) v)), ← add, neg_add_cancel, zero]
    exact zero_mem _

variable [hp : Fact p.Prime] {k : ℕ}

omit hp in
theorem isPGroup_zmod (hq : q = p ^ k) : IsPGroup p (Multiplicative (Fin n → ZMod q)) :=
  .of_card (n := k * n) (by simp [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, hq, pow_mul])

/-- By Olson's lemma, the terms of higher order disappear in a product of full length. -/
theorem product_of_full_length {E : Type*} (hq : q = p ^ k) (v : E → Fin n → ZMod q) {U : Finset E} (size : #U = (q - 1) * n) :
    ∏ e ∈ U, factor p (v e) =
      (formProduct (fun e => reduce divides (v e)) U).coeff (allExponents n (q - 1)) • ∏ i, coordinate p q i ^ (q - 1) := by
  have hΓ := isPGroup_zmod (n := n) hq
  have order (i : Fin n) := nsmul_generator (fun _ => q) (i := i) (hq ▸ Nat.pow_pos hp.out.pos)
  have nil := augmentation_pow_of_generators hΓ (closure_generator fun _ : Fin n => q) order
  have higher := prod_sub_prod_mem_pow (fun e => factor_mem_augmentation (p := p) (v e))
    (fun e => aeval_linearForm_mem (reduce divides (v e))) (fun e => factor_sub_linearForm divides (v e)) U
  rw [← aeval_of_top_degree (x := coordinate p q) (fun i => factor_pow_eq_zero hΓ (order i))
    (size ▸ isHomogeneous_formProduct _ U), formProduct, map_prod, ← sub_eq_zero]
  exact eq_zero_of_mem_pow nil (by simp [size, mul_comm]) higher

/-- Any `2(q - 1)` bases of Z_q^n contain a nonzero product of full length in the group ring. -/
theorem exists_nonzero_product (hk : 0 < k) (hq : q = p ^ k)
    (b : Fin (2 * (q - 1)) → Basis (Fin n) (ZMod q) (Fin n → ZMod q)) :
    ∃ U : Finset (Fin (2 * (q - 1)) × Fin n), #U = (q - 1) * n ∧ ∏ e ∈ U, factor p (b e.1 e.2) ≠ 0 := by
  have divides : p ∣ q := hq ▸ dvd_pow_self p hk.ne'
  obtain ⟨U, size, top⟩ := exists_full_product (v := fun e : _ × Fin n => reduce divides (b e.1 e.2)) hq fun W _ =>
    (Nat.sub_le _ 1).trans (mul_codim_le_outside (fun i => span_reduce divides (b i)) W)
  refine ⟨U, size, ?_⟩
  rw [product_of_full_length divides hq _ size]
  exact smul_ne_zero top (standard_product_ne_zero fun _ => q)

/-- **Corollary 7.1.** -/
theorem small_additive_bases : SmallAdditiveBases := by
  intro q n power b
  obtain ⟨p, k, hp, hk, hq⟩ := (isPrimePow_nat_iff q).1 power
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q := ⟨power.ne_zero⟩
  have hΓ := isPGroup_zmod (n := n) hq.symm
  obtain ⟨U, size, nonzero⟩ := exists_nonzero_product hk hq.symm b
  refine ⟨_, pool_eq_map b ▸ Multiset.map_le_map (val_le_iff.2 (subset_univ U)),
    isAdditiveBasis_map.2 (covers_all hΓ nonzero ?_), by simp [size]⟩
  simp [davenport_eq hΓ (q := fun _ => q) (.refl _), size, mul_comm]

end AdditiveBases
