import Mathlib
/-! The skew Bollobas set-pair bound (Theorem 5(d) of consensus-checks-swaps, Lemma 11 of routed-nullifiers), and its corollary for key ratchets. -/
namespace SkewSetPairs
open Polynomial Finset

def mono {T W : ℕ} (a : Fin T → Fin (W+1) → ℚ) {k : ℕ} (m : Sym (Fin (W+1)) k) : Fin T → ℚ :=
  fun i => (m.1.map (a i)).prod

theorem prod_mem_span {T W : ℕ} (a : Fin T → Fin (W+1) → ℚ) (l : List ℚ) :
    (fun i => (l.map (fun p => ∑ c, a i c * p ^ (c : ℕ))).prod) ∈
      Submodule.span ℚ (Set.range (mono a (k := l.length))) := by
  induction l with
  | nil =>
    apply Submodule.subset_span
    exact ⟨Sym.nil, by funext i; simp [mono, Sym.nil]⟩
  | cons p l ih =>
    have key : ∀ g ∈ Submodule.span ℚ (Set.range (mono a (k := l.length))),
        (fun i => (∑ c, a i c * p ^ (c : ℕ)) * g i) ∈
          Submodule.span ℚ (Set.range (mono a (k := l.length + 1))) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        have : (fun i => (∑ c, a i c * p ^ (c : ℕ)) * mono a m i)
            = ∑ c : Fin (W+1), (p ^ (c : ℕ)) • mono a (Sym.cons c m) := by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mono]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          have : (Sym.cons c m).1 = c ::ₘ m.1 := rfl
          rw [this, Multiset.map_cons, Multiset.prod_cons]; ring
        rw [this]
        exact Submodule.sum_mem _ (fun c _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      | zero => convert Submodule.zero_mem _ using 1; funext i; simp
      | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1; funext i; simp [mul_add]
      | smul r x _ hx => convert Submodule.smul_mem _ r hx using 1; funext i; simp; ring
    simpa using key _ ih

theorem skew_rat {T W K : ℕ} (A B : Fin T → Finset ℚ) (hA : ∀ i, (A i).card ≤ W)
    (hB : ∀ i, (B i).card ≤ K) (hd : ∀ i, Disjoint (A i) (B i))
    (hx : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) : T ≤ (W + K).choose K := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (univ.biUnion A)
  have hz' : ∀ i, z ∉ A i := fun i h => hz (mem_biUnion.2 ⟨i, mem_univ _, h⟩)
  let q : Fin T → ℚ[X] := fun i => ∏ t ∈ A i, (X - C t)
  let a : Fin T → Fin (W+1) → ℚ := fun i c => (q i).coeff c
  have hev : ∀ i p, ∑ c, a i c * p ^ (c : ℕ) = ∏ t ∈ A i, (p - t) := by
    intro i p
    have hdeg : (q i).natDegree < W + 1 := by
      have : (q i).natDegree = (A i).card := by simp [q]
      have := hA i; omega
    have h1 := eval_eq_sum_range' hdeg p
    rw [Finset.sum_range] at h1
    rw [← h1]; simp [q, eval_prod]
  let L : Fin T → List ℚ := fun j => (B j).toList ++ List.replicate (K - (B j).card) z
  have hL : ∀ j, (L j).length = K := fun j => by have := hB j; simp [L]; omega
  let M : Matrix (Fin T) (Fin T) ℚ :=
    fun j i => ((L j).map (fun p => ∑ c, a i c * p ^ (c : ℕ))).prod
  have hM0 : ∀ j i, M j i = 0 ↔ ∃ p ∈ L j, p ∈ A i := by
    intro j i
    simp only [M, hev, List.prod_eq_zero_iff, List.mem_map, prod_eq_zero_iff, sub_eq_zero]
    constructor
    · rintro ⟨p, hp, t, ht, rfl⟩; exact ⟨p, hp, ht⟩
    · rintro ⟨p, hp, ht⟩; exact ⟨p, hp, p, ht, rfl⟩
  have htri : M.BlockTriangular id := by
    intro j i hij
    obtain ⟨p, h1, h2⟩ := not_disjoint_iff.1 (hx i j hij)
    exact (hM0 j i).2 ⟨p, by simp [L, h2], h1⟩
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular htri]
    refine prod_ne_zero_iff.2 (fun i _ h => ?_)
    obtain ⟨p, h1, h2⟩ := (hM0 i i).1 h
    simp only [L, List.mem_append, mem_toList, List.mem_replicate] at h1
    rcases h1 with h1 | ⟨-, rfl⟩
    · exact disjoint_left.1 (hd i) h2 h1
    · exact hz' i h2
  have hli : LinearIndependent ℚ (fun j => M j) := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hsub : Submodule.span ℚ (Set.range (fun j => M j)) ≤
      Submodule.span ℚ (Set.range (mono a (k := K))) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := prod_mem_span a (L j)
    rw [hL j] at this
    exact this
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hsub
  have h3 : Module.finrank ℚ (Submodule.span ℚ (Set.range (mono a (k := K)))) ≤
      Fintype.card (Sym (Fin (W+1)) K) := finrank_range_le_card _
  rw [Sym.card_sym_eq_choose] at h3
  simp only [Fintype.card_fin] at h1 h3
  have : W + 1 + K - 1 = W + K := by omega
  rw [this] at h3
  omega

/-- Write sets A, read sets B over any label type: a read at j meets every earlier write and
does not meet the write at j. Then the horizon is at most choose (W+K) K. -/
theorem skew_bollobas {α : Type*} {T W K : ℕ} (A B : Fin T → Finset α)
    (hA : ∀ i, (A i).card ≤ W) (hB : ∀ i, (B i).card ≤ K) (hd : ∀ i, Disjoint (A i) (B i))
    (hx : ∀ i j, i < j → ¬ Disjoint (A i) (B j)) : T ≤ (W + K).choose K := by
  classical
  let U : Finset α := univ.biUnion (fun i => A i ∪ B i)
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.1 U.countable_toSet
  let g' : α → ℚ := fun x => (g x : ℚ)
  refine skew_rat (fun i => (A i).image g') (fun i => (B i).image g')
    (fun i => card_image_le.trans (hA i)) (fun i => card_image_le.trans (hB i)) ?_ ?_
  · intro i
    rw [disjoint_left]
    intro y h1 h2
    obtain ⟨x1, a1, rfl⟩ := mem_image.1 h1
    obtain ⟨x2, a2, e⟩ := mem_image.1 h2
    have : x2 = x1 := hg (by simp only [U, coe_biUnion]; simp; exact ⟨i, Or.inr a2⟩)
      (by simp only [U, coe_biUnion]; simp; exact ⟨i, Or.inl a1⟩) (by simpa [g'] using e)
    exact disjoint_left.1 (hd i) a1 (this ▸ a2)
  · intro i j hij
    obtain ⟨p, h1, h2⟩ := not_disjoint_iff.1 (hx i j hij)
    exact not_disjoint_iff.2 ⟨g' p, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩

/-- The bound on key ratchets in Theorem 7 of routed-nullifiers. Epoch i publishes at most W seeds and reads at most K labels; each label x is
derivable by the allowed public walk from at most D seeds (near x). -/
theorem ratchet_bound {U X : Type*} {T W K D : ℕ} (pub : Fin T → Finset U) (rd : Fin T → Finset X)
    (near : X → Finset U) (hW : ∀ i, (pub i).card ≤ W) (hK : ∀ i, (rd i).card ≤ K)
    (hD : ∀ x, (near x).card ≤ D)
    (priv : ∀ i, ∀ x ∈ rd i, ∀ u ∈ near x, u ∉ pub i)
    (cov : ∀ i j, i < j → ∃ x ∈ rd j, ∃ u ∈ near x, u ∈ pub i) :
    T ≤ (W + K * D).choose W := by
  classical
  rw [Nat.choose_symm_add]
  refine skew_bollobas pub (fun j => (rd j).biUnion near) hW (fun i => ?_) (fun i => ?_) ?_
  · exact (card_biUnion_le_card_mul _ _ D (fun x _ => hD x)).trans (Nat.mul_le_mul_right _ (hK i))
  · rw [disjoint_right]
    intro u hu
    obtain ⟨x, hx, hu⟩ := mem_biUnion.1 hu
    exact priv i x hx u hu
  · intro i j hij
    obtain ⟨x, hx, u, hu, hp⟩ := cov i j hij
    exact not_disjoint_iff.2 ⟨u, hp, mem_biUnion.2 ⟨x, hx, hu⟩⟩

#print axioms skew_bollobas
#print axioms ratchet_bound
end SkewSetPairs
