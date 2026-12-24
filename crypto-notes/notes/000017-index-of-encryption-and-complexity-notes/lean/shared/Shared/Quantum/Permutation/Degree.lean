import Shared.Quantum.Permutation.Databases

/-! # The degree of a state of the oracle's register

A vector is a function of the oracle `φ`, and degrees add when functions are multiplied. -/

noncomputable section
namespace Shared.Quantum.IdealOracle
open Matrix Finset
variable {Φ Z A E : Type} {O : IdealOracle Φ Z A E} {I K : Finset E} {s t : ℕ} {ψ χ : Ket Φ}

theorem completions_apply (I : Finset E) (φ : Φ) [Decidable (O.Contains φ I)] :
    O.completions I φ = if O.Contains φ I then 1 else 0 := by
  by_cases h : O.Contains φ I <;> simp [completions, h]

theorem completions_mem_degreeLE (h : #I ≤ t) : O.completions I ∈ O.degreeLE t := Submodule.subset_span ⟨I, h, rfl⟩

theorem degreeLE_induction {p : Ket Φ → Prop} (base : ∀ I, #I ≤ t → p (O.completions I))
    (add : ∀ ψ χ, p ψ → p χ → p (ψ + χ)) (smul : ∀ (c : ℂ) ψ, p ψ → p (c • ψ)) : ∀ ψ ∈ O.degreeLE t, p ψ := by
  intro ψ h
  induction h using Submodule.span_induction with
  | mem v hv => obtain ⟨I, hI, rfl⟩ := hv; exact base I hI
  | zero => simpa using smul 0 _ (base ∅ (Nat.zero_le t))
  | add _ _ _ _ h h' => exact add _ _ h h'
  | smul c _ _ h => exact smul c _ h

/-- An amplitude that vanishes for the vectors `|v_I⟩` vanishes on their span. -/
theorem mulVec_eq_zero_of_mem_degreeLE [Fintype Φ] {ι : Type} {B : Matrix ι Φ ℂ} {i : ι} (hψ : ψ ∈ O.degreeLE t)
    (h : ∀ I, #I ≤ t → (B *ᵥ O.completions I) i = 0) : (B *ᵥ ψ) i = 0 :=
  degreeLE_induction (p := fun ψ => (B *ᵥ ψ) i = 0) h (fun _ _ h h' => by rw [mulVec_add, Pi.add_apply, h, h', add_zero])
    (fun _ _ h => by rw [mulVec_smul, Pi.smul_apply, h, smul_zero]) ψ hψ

theorem degreeLE_mono (h : s ≤ t) : O.degreeLE s ≤ O.degreeLE t := Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, hI.trans h, e⟩

@[simp] theorem completions_empty : O.completions ∅ = fun _ => 1 := by ext; simp [completions]

theorem completions_of_not_isDatabase (h : ¬O.IsDatabase I) : O.completions I = 0 := funext fun φ => ite_eq_right fun hφ => h ⟨φ, hφ⟩

theorem const_mem_degreeLE (c : ℂ) (t : ℕ) : (fun _ => c) ∈ O.degreeLE t := by
  have : (fun _ => c) = c • O.completions ∅ := by ext; simp
  exact this ▸ Submodule.smul_mem _ c (completions_mem_degreeLE (Nat.zero_le t))

theorem uniformKet_mem_degreeLE [Fintype Φ] (t : ℕ) : uniformKet Φ ∈ O.degreeLE t := const_mem_degreeLE _ t

theorem eq_const_of_mem_degreeLE_zero (hψ : ψ ∈ O.degreeLE 0) : ∃ c, ψ = fun _ => c :=
  degreeLE_induction (p := fun ψ => ∃ c, ψ = fun _ => c)
    (fun I hI => ⟨1, by rw [card_eq_zero.1 (Nat.le_zero.1 hI), completions_empty]⟩)
    (fun _ _ ⟨c, h⟩ ⟨d, h'⟩ => ⟨c + d, by rw [h, h']; rfl⟩) (fun c _ ⟨d, h⟩ => ⟨c * d, by rw [h]; rfl⟩) ψ hψ

theorem completions_mul [DecidableEq E] (I K : Finset E) : O.completions I * O.completions K = O.completions (I ∪ K) := by
  ext φ
  have : O.Contains φ (I ∪ K) ↔ O.Contains φ I ∧ O.Contains φ K := by simp only [Contains, mem_union, or_imp, forall_and]
  by_cases hI : O.Contains φ I <;> by_cases hK : O.Contains φ K <;> simp [completions, this, hI, hK]

theorem mul_mem_degreeLE (hψ : ψ ∈ O.degreeLE s) (hχ : χ ∈ O.degreeLE t) : ψ * χ ∈ O.degreeLE (s + t) := by
  classical
  have smul (c : ℂ) (ψ χ : Ket Φ) : c • ψ * χ = c • (ψ * χ) := funext fun _ => mul_assoc _ _ _
  refine degreeLE_induction (p := fun ψ => ψ * χ ∈ O.degreeLE (s + t)) (fun I hI => ?_)
    (fun _ _ h h' => by rw [add_mul]; exact add_mem h h') (fun c _ h => by rw [smul]; exact Submodule.smul_mem _ c h) ψ hψ
  refine degreeLE_induction (p := fun χ => O.completions I * χ ∈ O.degreeLE (s + t)) (fun K hK => ?_)
    (fun _ _ h h' => by rw [mul_add]; exact add_mem h h')
    (fun c _ h => by rw [mul_comm, smul, mul_comm]; exact Submodule.smul_mem _ c h) χ hχ
  rw [completions_mul]
  exact completions_mem_degreeLE ((card_union_le I K).trans (add_le_add hI hK))

theorem prod_mem_degreeLE {ι : Type} (S : Finset ι) {ψ : ι → Ket Φ} {t : ι → ℕ} (h : ∀ i, ψ i ∈ O.degreeLE (t i)) :
    (fun φ => ∏ i ∈ S, ψ i φ) ∈ O.degreeLE (∑ i ∈ S, t i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact const_mem_degreeLE 1 _
  | insert i S hi ih => simp only [prod_insert hi, sum_insert hi]; exact mul_mem_degreeLE (h i) ih

theorem sum_mul_mem_degreeLE {ι : Type} (S : Finset ι) (c : ι → ℂ) {ψ : ι → Ket Φ} (h : ∀ i, ψ i ∈ O.degreeLE t) :
    (fun φ => ∑ i ∈ S, c i * ψ i φ) ∈ O.degreeLE t := by
  have : (fun φ => ∑ i ∈ S, c i * ψ i φ) = ∑ i ∈ S, c i • ψ i := by ext; simp [Finset.sum_apply]
  exact this ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

/-- Every oracle gives exactly one answer at `z`. -/
theorem sum_completions_insert [DecidableEq E] [Fintype A] (z : Z) (I : Finset E) :
    ∑ a ∈ O.answers z I, O.completions (insert (O.entry z a) I) = O.completions I := by
  classical
  ext φ
  by_cases h : O.Contains φ I
  · have : O.answer φ z ∈ O.answers z I := mem_answers_iff_exists.2 ⟨φ, rfl, h⟩
    simp [Finset.sum_apply, completions_apply, contains_insert, O.has_entry, h, this]
  · simp [Finset.sum_apply, completions_apply, contains_insert, h]

/-- A function of one answer has degree at most 1. -/
theorem answer_mem_degreeLE [Fintype A] (g : A → ℂ) (z : Z) : (fun φ => g (O.answer φ z)) ∈ O.degreeLE 1 := by
  classical
  have : (fun φ => g (O.answer φ z)) = fun φ => ∑ a, g a * O.completions {O.entry z a} φ := by
    ext φ; simp [completions_apply, Contains, O.has_entry]
  exact this ▸ sum_mul_mem_degreeLE _ _ fun a => completions_mem_degreeLE (card_singleton _).le

theorem answer_mul_mem_degreeLE [Fintype A] (g : A → ℂ) (z : Z) (hψ : ψ ∈ O.degreeLE t) :
    (fun φ => g (O.answer φ z) * ψ φ) ∈ O.degreeLE (t + 1) :=
  Nat.add_comm 1 t ▸ mul_mem_degreeLE (answer_mem_degreeLE g z) hψ

variable [Fintype Φ] [DecidableEq Φ]

/-- Projecting on φ ⊇ K raises the degree by at most the size of `K`. -/
theorem proj_contains_mem_degreeLE (K : Finset E) (hψ : ψ ∈ O.degreeLE t) :
    proj (O.Contains · K) *ᵥ ψ ∈ O.degreeLE (t + #K) := by
  classical
  have : proj (O.Contains · K) *ᵥ ψ = ψ * O.completions K := by
    ext φ; rw [proj_mulVec, Pi.mul_apply, completions_apply]; split_ifs <;> simp
  exact this ▸ mul_mem_degreeLE hψ (completions_mem_degreeLE le_rfl)

variable {R : Type} [Fintype R]

theorem blockDiagonal_mulVec_eq_sum (U : Φ → Op R) (ψ : Ket (R × Φ)) (r : R) (φ : Φ) :
    (blockDiagonal U *ᵥ ψ) (r, φ) = ∑ r', U φ r r' * ψ (r', φ) := by
  simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]

/-- A query raises the degree by at most 1. -/
theorem purifiedQuery_mem_degreeLE [Fintype A] (U : A → Op R) (z : Z) {ψ : Ket (R × Φ)}
    (hψ : ∀ r, (fun φ => ψ (r, φ)) ∈ O.degreeLE t) (r : R) :
    (fun φ => (O.purifiedQuery U z *ᵥ ψ) (r, φ)) ∈ O.degreeLE (t + 1) := by
  simpa only [purifiedQuery, blockDiagonal_mulVec_eq_sum, one_mul] using
    sum_mul_mem_degreeLE univ (fun _ => 1) fun r' => answer_mul_mem_degreeLE (fun a => U a r r') z (hψ r')

end Shared.Quantum.IdealOracle
