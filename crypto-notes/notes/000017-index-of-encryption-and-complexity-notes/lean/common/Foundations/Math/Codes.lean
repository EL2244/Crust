import Foundations.Math.F2

/-! Binary linear codes by the Gilbert–Varshamov argument, and their unique decoding. -/

noncomputable section

namespace Pke

open Finset

section Greedy
variable {ι V : Type} [AddCommGroup V] [Fintype V] {B : Finset V}

/-- A family with no nonempty subset sum in `B` can be extended by one further vector, keeping this property. -/
theorem exists_subsetSum_update_notMem [DecidableEq ι] {s : Finset ι} {a : ι} {G : ι → V} (ha : a ∉ s)
    (h : #B * 2 ^ (#s + 1) ≤ Fintype.card V) (hG : ∀ T ⊆ s, T.Nonempty → ∑ j ∈ T, G j ∉ B) :
    ∃ v, ∀ T ⊆ insert a s, T.Nonempty → ∑ j ∈ T, Function.update G a v j ∉ B := by
  classical
  have hlt : #((B ×ˢ s.powerset).image fun p => p.1 - ∑ j ∈ p.2, G j) < #(univ : Finset V) := by
    refine card_image_le.trans_lt ?_
    have := Fintype.card_pos (α := V)
    rw [pow_succ, ← mul_assoc] at h
    rw [card_product, card_powerset, card_univ]
    omega
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hsum (T : Finset ι) (hT : T ⊆ s) : ∑ j ∈ T, Function.update G a v j = ∑ j ∈ T, G j :=
    sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem (hT hj) ha) _ _
  refine ⟨v, fun T hT hne hB => ?_⟩
  by_cases haT : a ∈ T
  · have hT' : T.erase a ⊆ s := subset_insert_iff.1 hT
    rw [← add_sum_erase T _ haT, hsum _ hT', Function.update_self] at hB
    exact hv (mem_image.2 ⟨(_, T.erase a), mem_product.2 ⟨hB, mem_powerset.2 hT'⟩, add_sub_cancel_right _ _⟩)
  · have hT' : T ⊆ s := (subset_insert_iff_of_notMem haT).1 hT
    exact hG T hT' hne (hsum T hT' ▸ hB)

/-- Vectors chosen greedily so that no nonempty subset sum belongs to `B`. -/
theorem exists_subsetSum_notMem (B : Finset V) (s : Finset ι) (h : #B * 2 ^ #s ≤ Fintype.card V) :
    ∃ G : ι → V, ∀ T ⊆ s, T.Nonempty → ∑ j ∈ T, G j ∉ B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun T hT hne => absurd (subset_empty.1 hT) hne.ne_empty⟩
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha] at h
    obtain ⟨G, hG⟩ := ih ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _))).trans h)
    exact let ⟨_, hv⟩ := exists_subsetSum_update_notMem ha h hG; ⟨_, hv⟩
end Greedy

/-- The set of words of length `m` whose Hamming weight is at most `k`. -/
def hammingBall (m k : ℕ) : Finset (Fin m → F2) := {y | hammingNorm y ≤ k}

/-- A Hamming ball of radius `k` contains at most `4 ^ m / 3 ^ (m - k)` words. -/
theorem card_hammingBall_mul_le (m k : ℕ) : #(hammingBall m k) * 3 ^ m ≤ 4 ^ m * 3 ^ k := by
  have hsum : ∑ y : Fin m → F2, ∏ i, (if y i ≠ 0 then 1 else 3 : ℕ) = 4 ^ m := by
    have h4 : ∑ a : F2, (if a ≠ 0 then 1 else 3 : ℕ) = 4 := by decide
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun _ a => if a ≠ 0 then 1 else 3]
    simp only [h4, prod_const, card_univ, Fintype.card_fin]
  rw [← hsum, sum_mul, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun y hy => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  have hc := card_filter_add_card_filter_not (s := univ) fun i => y i ≠ 0
  rw [card_univ, Fintype.card_fin] at hc
  rw [prod_ite, prod_const_one, one_mul, prod_const, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by have : #{i | y i ≠ 0} ≤ k := (mem_filter.1 hy).2; omega)

/-- The Gilbert–Varshamov inequality for a code of dimension `d`, length `m` and distance greater than `2 k`. -/
theorem card_hammingBall_mul_two_pow_le {d k m : ℕ} (h : 8 * (d + k) ≤ m) :
    #(hammingBall m (2 * k)) * 2 ^ d ≤ Fintype.card (Fin m → F2) := by
  obtain ⟨r, hm⟩ := Nat.exists_eq_add_of_le h
  have hnum : 4 ^ m * 3 ^ (2 * k) * 2 ^ d ≤ 2 ^ m * 3 ^ m := by
    have h1 : 4 ^ m * 3 ^ (2 * k) * 2 ^ d = 2 ^ m * ((2 ^ 9) ^ d * (2 ^ 8 * 3 ^ 2) ^ k * 2 ^ r) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow 2 2 m, mul_pow (2 ^ 8)]
      simp only [hm, ← pow_mul]
      ring
    have h2 : 3 ^ m = (3 ^ 8) ^ d * (3 ^ 8) ^ k * 3 ^ r := by
      simp only [hm, ← pow_mul]
      ring
    rw [h1, h2]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) <;>
      exact Nat.pow_le_pow_left (by norm_num) _
  refine Nat.le_of_mul_le_mul_right (c := 3 ^ m) ?_ (by positivity)
  rw [mul_right_comm, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (card_hammingBall_mul_le m (2 * k))).trans hnum

/-- If no nonempty subset sum of the vectors lies in the Hamming ball of radius `k`, then in the code they
generate the codeword of every nonzero message has weight greater than `k`. -/
theorem lt_weight_of_subsetSum_notMem {ι : Type} [Fintype ι] {m k : ℕ} {G : ι → Fin m → F2}
    (hG : ∀ T : Finset ι, T.Nonempty → ∑ j ∈ T, G j ∉ hammingBall m k) {t : ι → F2} (ht : t ≠ 0) :
    k < #{i | ∑ j, t j * G j i ≠ 0} := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ht
  have hval (i : Fin m) : ∑ j, t j * G j i = (∑ j with t j = 1, G j) i := by
    rw [← F2.sum_smul_eq, Finset.sum_apply]
    rfl
  simpa only [hval, hammingBall, hammingNorm, mem_filter, mem_univ, true_and, not_le] using
    hG _ ⟨j, mem_filter.2 ⟨mem_univ j, F2.eq_one_of_ne_zero hj⟩⟩

/-- Gilbert–Varshamov: there is a binary linear code of length `m` with distance greater than `2 e`. -/
theorem exists_linearCode {ι : Type} [Fintype ι] {e m : ℕ} (h : 8 * (Fintype.card ι + e) ≤ m) :
    ∃ ℓ : Fin m → (ι → F2) →ₗ[F2] F2, ∀ t, t ≠ 0 → 2 * e < #{i | ℓ i t ≠ 0} := by
  obtain ⟨G, hG⟩ := exists_subsetSum_notMem _ (univ : Finset ι) (card_hammingBall_mul_two_pow_le h)
  refine ⟨fun i => ∑ j, G j i • LinearMap.proj j, fun t ht => ?_⟩
  simpa [mul_comm] using lt_weight_of_subsetSum_notMem (fun T => hG T (subset_univ T)) ht

/-- Unique decoding: some function of the received word returns `φ` of the message whenever at most `e`
errors occurred. -/
theorem exists_decoding {ι : Type} {e m : ℕ} {ℓ : Fin m → (ι → F2) →ₗ[F2] F2}
    (hℓ : ∀ t, t ≠ 0 → 2 * e < #{i | ℓ i t ≠ 0}) (φ : (ι → F2) → F2) :
    ∃ Φ : (Fin m → F2) → F2, ∀ t z, #{i | ℓ i t ≠ z i} ≤ e → Φ z = φ t := by
  classical
  refine ⟨fun z => if ∃ t, #{i | ℓ i t ≠ z i} ≤ e ∧ φ t = 1 then 1 else 0, fun t z hz => ?_⟩
  refine (if_congr ⟨?_, fun h => ⟨t, hz, h⟩⟩ rfl rfl).trans (F2.eq_ite _).symm
  rintro ⟨t', hz', h⟩
  obtain rfl : t = t' := by
    by_contra hne
    have hsub : ({i | ℓ i (t - t') ≠ 0} : Finset (Fin m)) ⊆
        ({i | ℓ i t ≠ z i} : Finset (Fin m)) ∪ ({i | ℓ i t' ≠ z i} : Finset (Fin m)) := by
      intro i hi
      simp only [mem_union, mem_filter, mem_univ, true_and, map_sub] at hi ⊢
      by_contra! hc
      exact hi (by rw [hc.1, hc.2, sub_self])
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hℓ _ (sub_ne_zero.2 hne)
    omega
  exact h

end Pke
