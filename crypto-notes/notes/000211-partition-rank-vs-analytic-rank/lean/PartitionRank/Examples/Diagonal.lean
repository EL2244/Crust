import PartitionRank.Examples.Ranks
import PartitionRank.Consequences.DirectSums

/-!
# The diagonal form (Section 2.6)

Naslund's lemma: the direct sum of `m` products of coordinates has partition rank `m`. Fix one argument to a vector that
kills every factor in that argument alone, and has as many nonzero entries as possible.
-/

namespace PartitionRank

open Function Finset

variable {ι σ α : Type} [DecidableEq ι] {K : Type} [Field K]

/-- A product of two forms, in nonempty sets of arguments that make up `A`. -/
def IsProductIn (A : Finset ι) (P : (ι → σ → K) → K) : Prop :=
  ∃ (S T : Finset ι) (a b : (ι → σ → K) → K), S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ S ∪ T = A ∧
    IsMultilinearIn K S a ∧ IsMultilinearIn K T b ∧ ∀ x, P x = a x * b x

theorem IsMultilinearIn.fix {S : Finset ι} {a : (ι → σ → K) → K} (ha : IsMultilinearIn K S a) (i : ι) (v : σ → K) :
    IsMultilinearIn K (S.erase i) fun x => a (update x i v) := by
  refine .of_linear (fun l hl x => ?_) fun x y h => ha.dependsOn fun l hl => ?_
  · simp only [update_comm (ne_of_mem_erase hl)]
    exact ha.isLinearMap (mem_of_mem_erase hl) _
  · obtain rfl | ne := eq_or_ne l i
    · simp
    · simpa [ne] using h l (by simpa [ne] using hl)

/-- Fixing one argument leaves a product, unless one factor is a linear form in that argument alone. -/
theorem IsProductIn.fix {A : Finset ι} {P : (ι → σ → K) → K} (h : IsProductIn A P) (i : ι) :
    (∀ v, IsProductIn (A.erase i) fun x => P (update x i v)) ∨
      ∃ φ : (σ → K) →ₗ[K] K, ∀ x v, φ v = 0 → P (update x i v) = 0 := by
  obtain ⟨S, T, a, b, hS, hT, disjoint, rfl, ha, hb, eq⟩ := h
  have alone {S a} (hS : S.Nonempty) (ha : IsMultilinearIn K S a) (empty : ¬(S.erase i).Nonempty) :
      ∃ φ : (σ → K) →ₗ[K] K, ∀ (x : ι → σ → K) v, a (update x i v) = φ v := by
    obtain rfl : S = {i} := hS.subset_singleton_iff.1 fun l hl =>
      mem_singleton.2 (of_not_not fun ne => empty ⟨l, mem_erase.2 ⟨ne, hl⟩⟩)
    refine ⟨(ha.isLinearMap (mem_singleton_self i) 0).mk', fun x v => ha.dependsOn fun l hl => ?_⟩
    simp [mem_singleton.1 hl]
  by_cases left : (S.erase i).Nonempty
  · by_cases right : (T.erase i).Nonempty
    · exact .inl fun v => ⟨_, _, _, _, left, right, disjoint.mono (erase_subset ..) (erase_subset ..),
        (erase_union_distrib ..).symm, ha.fix i v, hb.fix i v, fun _ => eq _⟩
    · exact .inr ((alone hT hb right).imp fun φ h x v zero => by rw [eq, h, zero, mul_zero])
  · exact .inr ((alone hS ha left).imp fun φ h x v zero => by rw [eq, h, zero, zero_mul])

variable [Fintype σ] [DecidableEq K]

/-- Some common zero of the linear forms `φ j` vanishes in at most as many places as there are forms. -/
theorem exists_large_support (s : Finset α) (φ : α → (σ → K) →ₗ[K] K) :
    ∃ v, (∀ j ∈ s, φ j v = 0) ∧ #{a | v a = 0} ≤ #s := by
  classical
  obtain ⟨⟨v, hv⟩, least⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True)
    (fun v : {v // ∀ j ∈ s, φ j v = 0} => #{a | v.1 a = 0}) ⟨⟨0, by simp⟩, trivial⟩
  refine ⟨v, hv, le_of_not_gt fun many => ?_⟩
  let extend : ({a // v a = 0} → K) →ₗ[K] σ → K := .pi fun a => if h : v a = 0 then .proj ⟨a, h⟩ else 0
  let values : ({a // v a = 0} → K) →ₗ[K] s → K := .pi fun j => φ j ∘ₗ extend
  obtain ⟨w, zero, ne⟩ := (Submodule.ne_bot_iff _).1 (values.ker_ne_bot_of_finrank_lt (by simpa [Fintype.card_subtype]))
  obtain ⟨a, ha⟩ := ne_iff.1 ne
  have common (j) (hj : j ∈ s) : φ j (v + extend w) = 0 := by simpa [hv j hj, values] using congrFun zero ⟨j, hj⟩
  refine least.not_lt (j := ⟨v + extend w, common⟩) trivial (card_lt_card ⟨fun b hb => ?_, fun h => ?_⟩)
  · refine mem_filter.2 ⟨mem_univ b, of_not_not fun h => ?_⟩
    simpa [extend, show v b ≠ 0 from h] using (mem_filter.1 hb).2
  · simpa [extend, a.2, show w a ≠ 0 from ha] using (mem_filter.1 (h (mem_filter.2 ⟨mem_univ a.1, a.2⟩))).2

/-- **Naslund's lemma.** A diagonal form needs as many products as it has nonzero coefficients. -/
theorem card_le_of_diagonal {A : Finset ι} (hA : A.Nonempty) (c : σ → K) (s : Finset α) (P : α → (ι → σ → K) → K)
    (products : ∀ j ∈ s, IsProductIn A (P j)) (sum : ∀ x, ∑ a, c a * ∏ i ∈ A, x i a = ∑ j ∈ s, P j x) :
    #{a | c a ≠ 0} ≤ #s := by
  classical
  induction hA using Finset.Nonempty.cons_induction generalizing c s P with
  | singleton i =>
    obtain rfl : s = ∅ := eq_empty_of_forall_notMem fun j hj => by
      obtain ⟨S, T, -, -, hS, hT, disjoint, union, -⟩ := products j hj
      have := card_union_of_disjoint disjoint
      rw [union, card_singleton] at this
      have := hS.card_pos
      have := hT.card_pos
      omega
    simpa using fun a => by simpa [Pi.single_apply] using sum fun _ => Pi.single a 1
  | cons i A hi _ ih =>
    let stays (j : α) := ∀ v, IsProductIn A fun x => P j (update x i v)
    have (j : α) : ∃ φ : (σ → K) →ₗ[K] K, j ∈ s.filter (¬stays ·) → ∀ x v, φ v = 0 → P j (update x i v) = 0 := by
      by_cases hj : j ∈ s.filter (¬stays ·)
      · obtain ⟨mem, moves⟩ := mem_filter.1 hj
        exact (((products j mem).fix i).resolve_left (by simpa only [erase_cons] using moves)).imp fun _ h _ => h
      · exact ⟨0, (absurd · hj)⟩
    choose φ kills using this
    obtain ⟨v, zero, few⟩ := exists_large_support (s.filter (¬stays ·)) φ
    have := ih (c * v) (s.filter stays) (fun j x => P j (update x i v)) (fun j hj => (mem_filter.1 hj).2 v) fun x => by
      have fixed (a) : ∏ l ∈ A, update x i v l a = ∏ l ∈ A, x l a :=
        prod_congr rfl fun l hl => by rw [update_of_ne (ne_of_mem_of_not_mem hl hi)]
      have := sum (update x i v)
      rw [← sum_filter_add_sum_filter_not s stays, sum_eq_zero fun j hj => kills j hj x v (zero j hj)] at this
      simpa [prod_insert hi, fixed, mul_assoc] using this
    have cover : #{a | c a ≠ 0} ≤ #{a | (c * v) a ≠ 0} + #{a | v a = 0} :=
      (card_le_card fun a => by simp; tauto).trans (card_union_le ..)
    have := card_filter_add_card_filter_not (s := s) stays
    omega

theorem exponential_at_every_rank : ExponentialAtEveryRank := by
  intro k hk m
  have := Fin.nontrivial_iff_two_le.2 hk
  obtain ⟨T, hT, one, -, small, -⟩ := constant_is_exponential k hk
  have value (x) : directSum (fun _ : Fin m => T) x = ∑ j, ∏ i, x i j := by simp [directSum, hT]
  have short : IsSumOfProducts (directSum fun _ : Fin m => T) m := by
    obtain ⟨P, hP, eq⟩ := one ▸ (partition_rank_is_attained k hk _ _ T).1
    obtain ⟨S, a, b, hS, hS', ha, hb, product⟩ := isProduct_iff.1 (hP 0)
    refine ⟨fun j x => ∏ i, x i j, fun j => isProduct_iff.2 ⟨S, _, _, hS, hS', ha.comp fun _ => .proj j,
      hb.comp fun _ => .proj j, fun x => ?_⟩, value⟩
    simpa [hT, product] using eq fun i => x i j
  refine ⟨_, value, short.prank_le.antisymm ?_, ?_⟩
  · obtain ⟨P, hP, eq⟩ := short.shortest
    simpa using card_le_of_diagonal univ_nonempty 1 univ P (fun j _ => by
      obtain ⟨S, a, b, hS, hS', ha, hb, product⟩ := isProduct_iff.1 (hP j)
      exact ⟨S, Sᶜ, a, b, hS, hS', disjoint_compl_right, union_compl S, ha, hb, product⟩)
      fun x => by simpa [value] using eq x
  · rw [arank_directSum]
    simpa using mul_le_mul_of_nonneg_left small m.cast_nonneg

end PartitionRank
