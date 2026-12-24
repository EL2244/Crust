import DegreeFalls.SecondExample.NewVariables

/-!
# Polynomial relations between forms

An element of `Q ⊗ Φ` is a polynomial with one variable for each form. Here it is a finite family of terms, in which the
term `b` has the coefficient `P b` and the set of variables `R b`. This file proves the last two paragraphs of the proof
of Lemma 10.4: a relation between the old forms has a term of low weight, and the new forms satisfy no relation.
-/

namespace DegreeFalls.SecondExample
open Finset Λ

variable {k V G ι B : Type} [Field k] [CharP k 2] [AddCommMonoid G] [PartialOrder G] [CanonicallyOrderedAdd G]
  {w : V → G} {δ : ι → G} {T : Set G} {I : Ideal (Λ k V)} {f F : ι → Λ k V} {S : Finset ι} {A : Finset B}
  {R : B → Finset ι} {P : B → Λ k V}

/-! ## Relations between the old forms -/

/-- In a relation between the members of a regular list, the coefficient of a shortest product lies in their ideal. -/
theorem exists_coefficient_mem [DecidableEq G] [DecidableEq ι] (h : Graded w δ I f) (hT : IsLowerSet T)
    (reg : Regular w δ T I f S) (relation : ∑ b ∈ A, P b * ∏ i ∈ R b, f i ∈ I) (nonempty : A.Nonempty)
    (sub : ∀ b, R b ⊆ S) (deg : ∀ b ∈ A, P b ∈ piece k w (shift T (∑ i ∈ R b, δ i))) :
    ∃ b₀ ∈ A, ∑ b ∈ A with R b = R b₀, P b ∈ I ⊔ idealOf f S := by
  obtain ⟨b₀, h₀, least⟩ := A.exists_min_image (fun b => #(R b)) nonempty
  have shortest : (∑ b ∈ A with R b = R b₀, P b) * ∏ i ∈ R b₀, f i = ∑ b ∈ A with R b = R b₀, P b * ∏ i ∈ R b, f i := by
    rw [sum_mul]
    exact sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]
  have others : ∑ b ∈ A with ¬ R b = R b₀, P b * ∏ i ∈ R b, f i ∈ idealOf f (S \ R b₀) := sum_mem fun b hb => by
    obtain ⟨hb, ne⟩ := mem_filter.1 hb
    obtain ⟨i, hi, hi₀⟩ := not_subset.1 fun le => ne (eq_of_subset_of_card_le le (least b hb))
    exact Ideal.mul_mem_left _ _ (Ideal.prod_mem _ hi (mem_idealOf (mem_sdiff.2 ⟨sub b hi, hi₀⟩)))
  refine ⟨b₀, h₀, reg.cancel h hT (sub b₀) (sum_mem fun b hb => ?_) ?_⟩
  · rw [← (mem_filter.1 hb).2]
    exact deg b (mem_filter.1 hb).1
  · rw [← sum_filter_add_sum_filter_not A fun b => R b = R b₀] at relation
    rw [shortest]
    exact (Ideal.add_mem_iff_left _ (Ideal.mem_sup_right others)).1 (Ideal.mem_sup_left relation)

/-- Let the forms `H` be regular, and let all forms be regular in the degrees that are lower by `ν`. Then every relation
with coefficients outside the ideal of the forms has a term that avoids `H`. -/
theorem exists_low_term [DecidableEq G] (h : Graded w δ I f) (hT : IsLowerSet T) {H : Finset ι} (hH : H ⊆ S) {ν : G}
    (hν : ∀ i, ν ≤ δ i) (high : Regular w δ T I f H) (all : Regular w δ (shift T ν) I f S)
    (nonempty : A.Nonempty) (injective : Function.Injective R) (sub : ∀ b, R b ⊆ S)
    (deg : ∀ b, P b ∈ piece k w (shift T (∑ i ∈ R b, δ i))) (reduced : ∀ b ∈ A, P b ∉ I ⊔ idealOf f S)
    (relation : ∑ b ∈ A, P b * ∏ i ∈ R b, f i ∈ I) : ∃ b ∈ A, ∀ i ∈ R b, i ∉ H := by
  classical
  by_contra! meets
  have degrees (b : B) : ∑ i ∈ R b, δ i = ∑ i ∈ R b \ H, δ i + ∑ i ∈ R b ∩ H, δ i := by
    rw [add_comm, sum_inter_add_sum_sdiff]
  have products (b : B) : ∏ i ∈ R b, f i = (∏ i ∈ R b \ H, f i) * ∏ i ∈ R b ∩ H, f i := by
    rw [mul_comm, prod_inter_mul_prod_sdiff]
  simp only [degrees, ← shift_shift] at deg
  simp only [products, ← mul_assoc] at relation
  -- Read the relation as a polynomial in the forms `H`. One of its coefficients lies in their ideal.
  obtain ⟨b₀, h₀, coefficient⟩ := exists_coefficient_mem h hT high relation nonempty (fun _ => inter_subset_right)
    fun b _ => mul_mem_piece (deg b) (prod_mem_forms h.form (R b \ H))
  -- That coefficient is a relation of lower degree between the other forms, which are regular modulo `H`.
  rw [← union_sdiff_of_subset hH, regular_union h (hT.shift ν) disjoint_sdiff] at all
  have lower (b) (hb : b ∈ A) : shift T (∑ i ∈ R b ∩ H, δ i) ⊆ shift T ν :=
    have ⟨i, hi⟩ := meets b hb
    shift_anti hT ((hν i).trans (single_le_sum_of_canonicallyOrdered (mem_inter.2 hi)))
  obtain ⟨b₁, h₁, mem⟩ := exists_coefficient_mem (h.sup_idealOf H) (hT.shift ν) all.2 coefficient
    ⟨b₀, mem_filter.2 ⟨h₀, rfl⟩⟩ (fun b => sdiff_subset_sdiff (sub b) Subset.rfl)
    fun b hb => piece_mono (Set.preimage_mono (lower b (mem_filter.1 hb).1)) (deg b)
  have unique : {b ∈ {b ∈ A | R b ∩ H = R b₀ ∩ H} | R b \ H = R b₁ \ H} = {b₁} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨h₁, rfl⟩, fun b hb => injective ?_⟩
    simp only [mem_filter] at hb h₁
    rw [← sdiff_union_inter (R b) H, hb.2, hb.1.2, ← h₁.2, sdiff_union_inter]
  rw [unique, sum_singleton, sup_assoc, ← idealOf_union, union_sdiff_of_subset hH] at mem
  exact reduced b₁ (mem_filter.1 h₁).1 mem

/-! ## Relations between the new forms -/

variable [DecidableEq V] {N : Finset V}

/-- Condition (c) of Lemma 10.4: modulo `I`, the members `S` of `F` have no nonzero syzygy with old multipliers. -/
def NoOldSyzygy (w : V → G) (δ : ι → G) (T : Set G) (N : Finset V) (I : Ideal (Λ k V)) (F : ι → Λ k V)
    (S : Finset ι) : Prop :=
  ∀ u : ι → Λ k V, (∀ i, u i ∈ old k N) → (∀ i, u i ∈ piece k w (shift T (δ i))) → ∑ i ∈ S, u i * F i ∈ I →
    ∀ i ∈ S, u i ∈ I

/-- Under condition (c), the gradients of the forms have no nonzero syzygy, with old or new multipliers. -/
theorem NoOldSyzygy.gradients (no_syzygy : NoOldSyzygy w δ T N I F S) (hT : IsLowerSet T) (hI : IsOld N I)
    (linear : ∀ i, F i ∈ linearIn k N) {u : ι → Λ k V} (deg : ∀ i, u i ∈ piece k w (shift T (δ i)))
    (syzygy : ∀ v ∈ N, ∑ i ∈ S, u i * pderiv v (F i) ∈ I) {j : ι} (hj : j ∈ S) : u j ∈ I := by
  refine hI.subset_of_closed (A := {a | ∃ u : ι → Λ k V, (∀ i, u i ∈ piece k w (shift T (δ i))) ∧
    (∀ v ∈ N, ∑ i ∈ S, u i * pderiv v (F i) ∈ I) ∧ u j = a}) ?_ ?_ _ ⟨u, deg, syzygy, rfl⟩
  · -- The derivatives of such a syzygy are again such syzygies,
    rintro v' hv' _ ⟨u, deg, syzygy, rfl⟩
    refine ⟨fun i => pderiv v' (u i), fun i => pderiv_mem_piece (hT.shift _) v' (deg i), fun v hv => ?_, rfl⟩
    have := hI v' hv' _ (syzygy v hv)
    rwa [map_sum, sum_congr rfl fun i _ => pderiv_mul_old _ (pderiv_mem_old (linear i) hv) hv'] at this
  · -- and its old part is a syzygy of the forms themselves.
    rintro _ ⟨u, deg, syzygy, rfl⟩
    choose u₀ hold deg₀ near using fun i => exists_old_part N (deg i)
    have each (v) (hv : v ∈ N) : ∑ i ∈ S, u₀ i * pderiv v (F i) ∈ I := by
      refine hI.mem_of_old (sum_mem fun i _ => mul_mem (hold i) (pderiv_mem_old (linear i) hv)) ?_
      simpa [sub_mul] using sub_mem (Ideal.mem_sup_left (syzygy v hv))
        (Ideal.mem_sup_right (sum_mem fun i (_ : i ∈ S) => Ideal.mul_mem_right (pderiv v (F i)) _ (near i)))
    have : ∑ i ∈ S, u₀ i * F i ∈ I := by
      convert sum_mem fun v hv => I.mul_mem_right (var v) (each v hv) using 1
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← mul_sum, sum_pderiv_mul_var (linear i)]
    exact Submodule.mem_sup.2 ⟨_, no_syzygy u₀ hold deg₀ this j hj, _, near j, add_sub_cancel _ _⟩

/-- The chain rule, for a polynomial in the forms with old coefficients. -/
theorem pderiv_polynomial [DecidableEq ι] {v : V} (hv : v ∈ N) (hold : ∀ b, P b ∈ old k N) (sub : ∀ b ∈ A, R b ⊆ S) :
    pderiv v (∑ b ∈ A, P b * ∏ i ∈ R b, F i) =
      ∑ i ∈ S, (∑ b ∈ A with i ∈ R b, P b * ∏ j ∈ (R b).erase i, F j) * pderiv v (F i) := by
  simp only [sum_mul]
  simp only [sum_filter, map_sum]
  refine (sum_congr rfl fun b hb => ?_).trans sum_comm
  rw [sum_ite_mem, inter_eq_right.2 (sub b hb), pderiv_mul, pderiv_eq_zero (hold b) hv, derivation_prod, mul_sum]
  simp only [zero_mul, zero_add, mul_assoc]

/-- Under condition (c), the new forms satisfy no nonzero polynomial relation with old coefficients. -/
theorem NoOldSyzygy.no_relation (no_syzygy : NoOldSyzygy w δ T N I F S) (hT : IsLowerSet T) (hI : IsOld N I)
    (linear : ∀ i, F i ∈ linearIn k N) (hF : ∀ i, F i ∈ forms k w (δ i)) (hold : ∀ b, P b ∈ old k N)
    (injective : ∀ b ∈ A, ∀ b' ∈ A, R b = R b' → b = b') (sub : ∀ b ∈ A, R b ⊆ S)
    (deg : ∀ b ∈ A, P b ∈ piece k w (shift T (∑ i ∈ R b, δ i))) (relation : ∑ b ∈ A, P b * ∏ i ∈ R b, F i ∈ I) :
    ∀ b ∈ A, P b ∈ I := by
  classical
  obtain ⟨n, short⟩ : ∃ n, ∀ b ∈ A, #(R b) < n := ⟨#S + 1, fun b hb => Nat.lt_succ_of_le (card_le_card (sub b hb))⟩
  induction n generalizing A R with
  | zero => exact fun b hb => absurd (short b hb) (Nat.not_lt_zero _)
  | succ n ih =>
    have deg' (i : ι) (b) (hb : b ∈ {b ∈ A | i ∈ R b}) :
        P b ∈ piece k w (shift (shift T (δ i)) (∑ j ∈ (R b).erase i, δ j)) := by
      rw [shift_shift, sum_erase_add _ _ (mem_filter.1 hb).2]
      exact deg b (mem_filter.1 hb).1
    -- By the chain rule, the partial derivatives of the relation are a syzygy of the gradients. So they are relations.
    have partials {i : ι} (hi : i ∈ S) : ∑ b ∈ A with i ∈ R b, P b * ∏ j ∈ (R b).erase i, F j ∈ I := by
      refine no_syzygy.gradients hT hI linear (u := fun i => ∑ b ∈ A with i ∈ R b, P b * ∏ j ∈ (R b).erase i, F j)
        (fun i => sum_mem fun b hb => mul_mem_piece (deg' i b hb) (prod_mem_forms hF _)) (fun v hv => ?_) hi
      rw [← pderiv_polynomial hv hold sub]
      exact hI v hv _ relation
    have nonconstant (b) (hb : b ∈ A) : (R b).Nonempty → P b ∈ I := by
      rintro ⟨i, hi⟩
      refine ih (A := {b ∈ A | i ∈ R b}) (R := fun b => (R b).erase i) (fun b hb b' hb' e => ?_)
        (fun b hb => (erase_subset _ _).trans (sub b (mem_filter.1 hb).1))
        (fun b hb => piece_mono (Set.preimage_mono (hT.shift_subset (δ i))) (deg' i b hb)) (partials (sub b hb hi))
        (fun b hb => ?_) b (mem_filter.2 ⟨hb, hi⟩)
      · rw [mem_filter] at hb hb'
        exact injective b hb.1 b' hb'.1 (erase_injOn' i hb.2 hb'.2 e)
      · exact (card_erase_lt_of_mem (mem_filter.1 hb).2).trans_le (Nat.le_of_lt_succ (short b (mem_filter.1 hb).1))
    intro b hb
    rcases (R b).eq_empty_or_nonempty with constant | nonempty
    · rw [← sum_erase_add _ _ hb, constant, prod_empty, mul_one] at relation
      refine (I.add_mem_iff_right (sum_mem fun b' hb' => I.mul_mem_right _ ?_)).1 relation
      obtain ⟨ne, hb'⟩ := mem_erase.1 hb'
      exact nonconstant b' hb' (nonempty_iff_ne_empty.2 fun e => ne (injective b' hb' b hb (e.trans constant.symm)))
    · exact nonconstant b hb nonempty

end DegreeFalls.SecondExample
