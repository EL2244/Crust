import Mathlib
set_option linter.deprecated false
open Module Submodule
namespace ZeroErrorEncodings
variable {F : Type*} [Field F]
/-- Lovász's subspace form of Bollobás' theorem. -/
theorem bollobas {W ι : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W] [Fintype ι]
    (n n' : ℕ) (hW : finrank F W = n + n') (N N' : ι → Submodule F W)
    (hN : ∀ i, finrank F (N i) = n) (hN' : ∀ i, finrank F (N' i) = n')
    (hd : ∀ i j, Disjoint (N i) (N' j) ↔ i = j) : Fintype.card ι ≤ (n + n').choose n := by
  classical
  have hq : ∀ j, finrank F (W ⧸ N' j) = n := fun j => by
    have := (N' j).finrank_quotient_add_finrank; rw [hN', hW] at this; omega
  let e := fun j => finBasisOfFinrankEq F (W ⧸ N' j) (hq j)
  let b := fun i => finBasisOfFinrankEq F (N i) (hN i)
  let a : ι → Fin n → W := fun i => (N i).subtype ∘ b i
  have ali : ∀ i, LinearIndependent F (a i) := fun i =>
    (b i).linearIndependent.map' _ (ker_subtype _)
  have asp : ∀ i, span F (Set.range (a i)) = N i := fun i => by
    rw [Set.range_comp, ← Submodule.map_span, (b i).span_eq, map_subtype_top]
  let f := fun j => exteriorPower.alternatingMapLinearEquiv
    ((e j).det.compLinearMap (N' j).mkQ)
  have hf : ∀ i j, f j (exteriorPower.ιMulti F n (a i)) = (e j).det ((N' j).mkQ ∘ a i) := by
    intro i j; simp only [f, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]; rfl
  have h0 : ∀ i j, i ≠ j → f j (exteriorPower.ιMulti F n (a i)) = 0 := by
    intro i j h; rw [hf]; refine AlternatingMap.map_linearDependent _ _ fun li => h ?_
    have := range_ker_disjoint li
    rwa [asp, ker_mkQ, hd] at this
  have h1 : ∀ i, f i (exteriorPower.ιMulti F n (a i)) ≠ 0 := by
    intro i; rw [hf, ← isUnit_iff_ne_zero, ← Basis.is_basis_iff_det]
    have li : LinearIndependent F ((N' i).mkQ ∘ a i) :=
      (ali i).map (by rw [asp, ker_mkQ, hd])
    exact ⟨li, li.span_eq_top_of_card_eq_finrank' (by simp [hq])⟩
  have li : LinearIndependent F fun i => exteriorPower.ιMulti F n (a i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have := congrArg (f j) hg
    rw [map_sum, map_zero, Finset.sum_eq_single j (fun i _ h => by rw [map_smul, h0 i j h, smul_zero])
      (by simp), map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (h1 j)
  have := li.fintype_card_le_finrank
  rwa [exteriorPower.finrank_eq, hW] at this

/-- Two parties hold noise subspaces N a, N' b and values al a, be b.
If al a + be b is a function φ of W = N a ⊔ N' b on direct pairs, then al takes at most
C(n+n',n) values among direct pairs with a given W. -/
theorem pair_values {V α β Γ : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Add Γ] [IsRightCancelAdd Γ]
    (n n' : ℕ) (N : α → Submodule F V) (N' : β → Submodule F V)
    (hN : ∀ a, finrank F (N a) = n) (hN' : ∀ b, finrank F (N' b) = n')
    (al : α → Γ) (be : β → Γ) (φ : Submodule F V → Γ)
    (hφ : ∀ a b, Disjoint (N a) (N' b) → al a + be b = φ (N a ⊔ N' b)) (W : Submodule F V)
    (T : Finset Γ) (hT : ∀ x ∈ T, ∃ a b, Disjoint (N a) (N' b) ∧ N a ⊔ N' b = W ∧ al a = x) :
    T.card ≤ (n + n').choose n := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  choose a b hd hs ha using hT
  have dim : ∀ a b, Disjoint (N a) (N' b) → finrank F ↥(N a ⊔ N' b) = n + n' := by
    intro a b h
    have := finrank_sup_add_finrank_inf_eq (N a) (N' b)
    rwa [disjoint_iff.1 h, finrank_bot, add_zero, hN, hN'] at this
  have hW : finrank F W = n + n' := by rw [← hs x0 hx0]; exact dim _ _ (hd _ _)
  have la : ∀ x h, N (a x h) ≤ W := fun x h => hs x h ▸ le_sup_left
  have lb : ∀ x h, N' (b x h) ≤ W := fun x h => hs x h ▸ le_sup_right
  rw [← Fintype.card_coe]
  refine bollobas n n' hW (fun x : T => (N (a x x.2)).comap W.subtype)
    (fun x => (N' (b x x.2)).comap W.subtype)
    (fun x => (comapSubtypeEquivOfLe (la _ _)).finrank_eq.trans (hN _))
    (fun x => (comapSubtypeEquivOfLe (lb _ _)).finrank_eq.trans (hN' _)) fun x y => ⟨fun h => ?_, ?_⟩
  · have D : Disjoint (N (a x x.2)) (N' (b y y.2)) := by
      rw [disjoint_def] at h ⊢
      intro v h1 h2
      exact congrArg Subtype.val (h ⟨v, la _ _ h1⟩ h1 h2)
    have E : N (a x x.2) ⊔ N' (b y y.2) = W :=
      eq_of_le_of_finrank_eq (sup_le (la _ _) (lb _ _)) (by rw [dim _ _ D, hW])
    have h1 := hφ _ _ D
    have h2 := hφ _ _ (hd y y.2)
    rw [E, ha] at h1; rw [hs, ha, ← h1] at h2
    exact Subtype.ext (add_right_cancel h2).symm
  · rintro rfl
    have := hd x x.2
    rw [disjoint_def] at this ⊢
    intro v h1 h2
    exact Subtype.ext (this v h1 h2)

/-- tight instance of the hypotheses of bollobas: two lines in Q², 2 = C(2,1). -/
example : Fintype.card (Fin 2) ≤ (1 + 1).choose 1 :=
  bollobas (F := ℚ) (W := ℚ × ℚ) 1 1 (by simp) ![ℚ ∙ (1,0), ℚ ∙ (0,1)] ![ℚ ∙ (0,1), ℚ ∙ (1,0)]
    (by intro i; fin_cases i <;> exact finrank_span_singleton (by simp))
    (by intro i; fin_cases i <;> exact finrank_span_singleton (by simp))
    (by intro i j; fin_cases i <;> fin_cases j <;>
          simp [disjoint_span_singleton, mem_span_singleton])
end ZeroErrorEncodings
#print axioms ZeroErrorEncodings.bollobas
#print axioms ZeroErrorEncodings.pair_values
