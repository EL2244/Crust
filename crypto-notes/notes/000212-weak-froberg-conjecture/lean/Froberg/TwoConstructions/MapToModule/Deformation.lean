import Froberg.TwoConstructions.AdmissibleMaps
import Froberg.GrowthOfQuotients.Mixing
/-!
# Deforming a map towards a module

Step 2 of Proposition 9.3. Mix both the source and the target of a map with an admissible module Z, in every variable
except yᵢ. For a general mixture κ(ψ) does not grow, and both A and C = X / yᵢ X acquire the small defects of Z.
-/
namespace Froberg.Dual
open Module
open Filter (cofinite)
universe u

variable {F : Type u} [Field F]
variable {n : ℕ} {Λ : Type} [DecidableEq Λ] {i : Λ}

/-- The mixing parameters: `s` for every variable except yᵢ. -/
abbrev allBut (i : Λ) (s : F) : Λ → F := Function.update (fun _ => s) i 0

theorem allBut_cases (i l : Λ) : (∀ s : F, allBut i s l = s) ∨ ∀ s : F, allBut i s l = 0 := by
  by_cases h : l = i <;> simp [allBut, h]

variable (P : AdmissibleMap F n Λ i) (Z : Admissible F n Λ) {r : ℕ}
  {c : End F Z.M → Fin n → Matrix (Fin r) (Fin r) F} (h : RepresentedBy Z r c)

theorem mixedY_allBut (s : F) : mixedY P.A Z c (allBut i s) i = diag (Fin r) (P.A.y i) :=
  mixedY_of_eq_zero P.A Z c (Function.update_self ..)

/-- The map ψ ⊗ 1 between the mixtures. -/
noncomputable def AdmissibleMap.mix (s : F) : AdmissibleMap F n Λ i where
  A := P.A.mix Z h (allBut i s)
  X e := vectors (Fin r) (P.X e)
  ψ := diag (Fin r) P.ψ
  finDim e := inferInstanceAs (FiniteDimensional F (vectors (Fin r) (P.X e)))
  lowers := lowersDegree_of_mem_span (lowersDegree_tensorMaps P.A Z c P.lowers)
  commute := (Commute.span_right (R := F) (commute_tensorMaps P.A Z c P.commute) :)
  zero _ hφ := funext fun w => P.zero _ (mem_vectors.1 hφ w)
  succ e _ hφ := mem_vectors.2 fun w => P.succ e _ (mem_vectors.1 hφ w)
  generated e φ hφ hx hy := funext fun w => P.generated e _ (mem_vectors.1 hφ w) (fun j => congrFun (hx j) w) <|
    congrFun ((LinearMap.congr_fun (mixedY_allBut P Z s) φ).symm.trans hy) w
  le_dim e := by
    show dim (vectors (Fin r) (P.X e)) + dim (vectors (Fin r) (P.X 0)) * _ ≤ dim (vectors (Fin r) (P.X (e + 1)))
    simp only [dim_vectors_fin, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (P.le_dim e) r.cast_nonneg

theorem rank_target_mix (s : F) : (P.mix Z h s).A.rank = Z.rank * P.A.rank := Admissible.mix_rank P.A Z h _

theorem rank_source_mix (s : F) : dim ((P.mix Z h s).X 0) = Z.rank * dim (P.X 0) := by
  rw [← h.rank_eq]
  exact dim_vectors_fin r (P.X 0)

theorem C_mix (s : F) (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) : (P.mix Z h s).C S d D =
    moduloPowers (vectors (Fin r) (P.X D ⊓ LinearMap.ker (P.A.y i))) S (mixedY P.A Z c (allBut i s)) d := by
  show moduloPowers (vectors (Fin r) (P.X D) ⊓ LinearMap.ker (mixedY P.A Z c (allBut i s) i)) S
    (mixedY P.A Z c (allBut i s)) d = _
  rw [mixedY_allBut, vectors_inf_ker]

/-- A general mixture has no larger a defect κ. -/
theorem eventually_cokerDim_mix_le (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) :
    ∀ᶠ s in cofinite, (P.mix Z h s).cokerDim S d D ≤ Z.rank * P.cokerDim S d D := by
  filter_upwards [eventually_dim_moduloPowers_le (vectors (Fin r) (P.A.G D ⊓ LinearMap.ker P.ψ)) S
    (fun s => mixedY P.A Z c (allBut i s)) (fun l _ => isPolynomial_mixedY P.A Z (allBut i) (allBut_cases i l)) d 0]
    with s hs
  rw [moduloPowers_mixedY_zero P.A Z (allBut i) fun l _ => allBut_cases i l, dim_vectors_fin, h.rank_eq,
    ← moduloPowers_inf, ← vectors_inf_ker, ← moduloPowers_inf] at hs
  exact hs

variable [Infinite F]

/-- **Step 2.** Some map `P'` has the same ratio ε and the same bound α on its defect. Up to the error δ, its module
C keeps finitely many given bounds `c₁` on defects, and both its A and its C inherit finitely many bounds `c₂` from
`Z`. The variables `v` and `v'` of these bounds become `w` and `w'`. -/
theorem AdmissibleMap.deform (S : Finset Λ) (d : Λ → ℕ) (D : ℕ) {ε α δ : ℝ} (hδ : 0 < δ)
    (hε : dim (P.X 0) = ε * P.A.rank) (hα : P.cokerDim S d D ≤ α * P.A.rank) {σ ι : Type} [Fintype σ] [Finite ι]
    (v : σ → End F P.A.M) (hv : ∀ q, v q ∈ P.A.maps) (d₁ j₁ : ι → ℕ) (μ₁ b₁ : ι → ℝ) (h₁ : ∀ q, 0 ≤ μ₁ q)
    (c₁ : ∀ q, DefectLE v (P.C (S.erase i) d (d₁ q)) (j₁ q) (μ₁ q) (b₁ q * P.A.rank)) {σ' ι' : Type} [Fintype σ']
    [Finite ι'] (v' : σ' → End F Z.M) (hv' : ∀ q, v' q ∈ Z.maps) (d₂ j₂ : ι' → ℕ) (μ₂ b₂ : ι' → ℝ) (h₂ : ∀ q, 0 ≤ μ₂ q)
    (c₂ : ∀ q, DefectLE v' (Z.quotient (S.erase i) d (d₂ q)) (j₂ q) (μ₂ q) (b₂ q * Z.rank)) :
    ∃ (P' : AdmissibleMap F n Λ i) (w : σ → End F P'.A.M) (w' : σ' → End F P'.A.M),
      dim (P'.X 0) = ε * P'.A.rank ∧ P'.cokerDim S d D ≤ α * P'.A.rank ∧
      (∀ q, w q ∈ P'.A.maps) ∧ (∀ q, w' q ∈ P'.A.maps) ∧
      (∀ q, DefectLE w (P'.C (S.erase i) d (d₁ q)) (j₁ q) (μ₁ q) ((b₁ q + δ) * P'.A.rank)) ∧
      (∀ q, DefectLE w' (P'.A.quotient (S.erase i) d (d₂ q)) (j₂ q) (μ₂ q) ((b₂ q + δ) * P'.A.rank)) ∧
      (∀ q, DefectLE w' (P'.C (S.erase i) d (d₂ q)) (j₂ q) (μ₂ q) ((ε * b₂ q + δ) * P'.A.rank)) := by
  obtain ⟨r, c, h⟩ := Z.exists_representedBy
  have hδ' : 0 < δ * (Z.rank * P.A.rank) := mul_pos hδ (mul_pos Z.rank_pos P.A.rank_pos)
  have ht : ∀ l ∈ S.erase i, ∀ s : F, allBut i s l = s := fun l hl _ =>
    Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
  have kept := Filter.eventually_all.2 fun q => eventually_defectLE_left P.A Z (allBut i) h
    (fun l _ => allBut_cases i l) (h₁ q) hδ' (c₁ q)
  have inA := Filter.eventually_all.2 fun q =>
    eventually_defectLE_right P.A Z (allBut i) h ht P.A.free.isGenerated hv' (h₂ q) hδ' (c₂ q)
  have inC := Filter.eventually_all.2 fun q =>
    eventually_defectLE_right P.A Z (allBut i) h ht P.isGenerated_C hv' (h₂ q) hδ' (c₂ q)
  obtain ⟨s, ⟨defect, kept⟩, inA, inC⟩ := (((eventually_cokerDim_mix_le P Z h S d D).and kept).and (inA.and inC)).exists
  refine ⟨P.mix Z h s, fun q => diag (Fin r) (v q), fun q => matrixOf (c (v' q)) P.A.x, ?_, ?_,
    fun q => left_mem_mix P.A Z h _ (hv q), fun q => right_mem_mix P.A Z h _ (hv' q), fun q => ?_,
    fun q => ?_, fun q => ?_⟩
  · rw [rank_source_mix, rank_target_mix, hε]
    ring
  · rw [rank_target_mix]
    linarith [mul_le_mul_of_nonneg_left hα Z.rank_pos.le]
  · rw [C_mix, rank_target_mix]
    exact (kept q).mono le_rfl le_rfl (le_of_eq (by ring))
  · rw [rank_target_mix]
    exact (inA q).mono le_rfl le_rfl (le_of_eq (by unfold Admissible.rank; ring))
  · rw [C_mix, rank_target_mix]
    exact (inC q).mono le_rfl le_rfl (le_of_eq (by rw [P.rank_C, hε]; ring))

end Froberg.Dual
