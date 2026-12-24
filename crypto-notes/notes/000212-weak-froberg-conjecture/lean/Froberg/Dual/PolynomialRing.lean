import Froberg.Dual.Graded
/-!
# The polynomial ring, transposed

A linear functional on S is a function on the monomials, and a variable acts on it by shifting the exponents.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F] {n : ℕ}

/-! ## Exponents -/

theorem exponent_eq_zero {μ : Fin n → ℕ} (h : ∑ i, μ i = 0) : μ = 0 := by simpa [funext_iff] using h

theorem sum_add_single (μ : Fin n → ℕ) (i : Fin n) : ∑ v, (μ + Pi.single i 1 : Fin n → ℕ) v = ∑ v, μ v + 1 := by
  simp [Finset.sum_add_distrib]

/-- Every monomial of positive degree is a multiple of a variable. -/
theorem exponent_split {d : ℕ} {μ : Fin n → ℕ} (h : ∑ i, μ i = d + 1) :
    ∃ (ν : Fin n → ℕ) (i : Fin n), ∑ v, ν v = d ∧ μ = ν + Pi.single i 1 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne d.succ_ne_zero)
  obtain ⟨ν, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i 1 ≤ μ from fun v => by grind)
  exact ⟨ν, i, Nat.add_right_cancel (sum_add_single ν i ▸ h), rfl⟩

theorem succ_mul_multichoose (n s : ℕ) : (s + 1) * n.multichoose (s + 1) = (n + s) * n.multichoose s := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq, ← Nat.add_assoc, Nat.add_sub_cancel]
  cases n + s with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel, Nat.add_one_mul_choose_eq k, mul_comm]

/-! ## The free module of rank one -/

/-- The dual of the forms of degree `s`: the functions on the monomials of that degree. -/
def ringComponent (F : Type u) [Field F] (n s : ℕ) : Submodule F ((Fin n → ℕ) → F) :=
  supportedOn (Finset.univ.piAntidiag s) ⊤

theorem mem_ringComponent {s : ℕ} {φ : (Fin n → ℕ) → F} :
    φ ∈ ringComponent F n s ↔ ∀ μ : Fin n → ℕ, ∑ i, μ i ≠ s → φ μ = 0 := by
  simp [ringComponent, mem_supportedOn]

instance (n s : ℕ) : FiniteDimensional F (ringComponent F n s) := by rw [ringComponent]; infer_instance

theorem dim_ringComponent (n s : ℕ) : dim (ringComponent F n s) = n.multichoose s := by
  rw [ringComponent, dim_supportedOn, ← Finset.map_sym_eq_piAntidiag]
  simp [dim, Sym.card_sym_eq_multichoose]

/-- The transpose of multiplication by the variable xⱼ. -/
def ringVar (F : Type u) [Field F] (n : ℕ) (j : Fin n) : End F ((Fin n → ℕ) → F) :=
  LinearMap.funLeft F F (· + Pi.single j 1)

theorem ringVar_apply (j : Fin n) (φ : (Fin n → ℕ) → F) (μ : Fin n → ℕ) :
    ringVar F n j φ μ = φ (μ + Pi.single j 1) := rfl

theorem isFree_ring (n : ℕ) : IsFree (ringComponent F n) (ringVar F n) where
  isGenerated.finDim _ := inferInstance
  isGenerated.lowers j :=
    ⟨fun φ hφ => funext fun μ => mem_ringComponent.1 hφ (μ + Pi.single j 1) (by rw [sum_add_single]; omega),
      fun s φ hφ => mem_ringComponent.2 fun μ hμ =>
        mem_ringComponent.1 hφ (μ + Pi.single j 1) (by rw [sum_add_single]; omega)⟩
  isGenerated.commute _ _ := LinearMap.ext fun φ => funext fun μ => congrArg φ (add_right_comm _ _ _)
  isGenerated.generated s φ hφ H := funext fun μ => by
    by_cases hμ : ∑ i, μ i = s + 1
    · obtain ⟨ν, j, _, rfl⟩ := exponent_split hμ
      exact congrFun (H j) ν
    · exact mem_ringComponent.1 hφ μ hμ
  le_dim s := by simp [dim_ringComponent]

/-- The linear forms are commuting maps of degree one. -/
theorem commutingMaps_linearForms (F : Type u) [Field F] (n : ℕ) :
    CommutingMaps (ringComponent F n) (Submodule.span F (Set.range (ringVar F n)) : Set (End F ((Fin n → ℕ) → F))) :=
  CommutingMaps.span ⟨by rintro _ ⟨j, rfl⟩; exact (isFree_ring n).isGenerated.lowers j,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact (isFree_ring n).isGenerated.commute i j⟩

theorem matrixOf_ringVar_apply {r : ℕ} (c : Fin n → Matrix (Fin r) (Fin r) F) (ψ : Fin r → (Fin n → ℕ) → F) (a : Fin r)
    (μ : Fin n → ℕ) : matrixOf c (ringVar F n) ψ a μ = ∑ j, ∑ b, c j a b * ψ b (μ + Pi.single j 1) := by
  simp only [matrixOf_apply, Finset.sum_apply, Pi.smul_apply, ringVar_apply, smul_eq_mul]

/-- A functional on the vectors of linear forms is given by its values on the xⱼ e_b. -/
theorem exists_basis_degree_one (F : Type u) [Field F] (n r : ℕ) :
    ∃ δ : Fin n → Fin r → Fin r → (Fin n → ℕ) → F,
      ∀ ψ ∈ vectors (Fin r) (ringComponent F n 1), ψ = ∑ j, ∑ b, ψ b (Pi.single j 1) • δ j b := by
  refine ⟨fun j b b' ν => if b' = b then if ν = Pi.single j 1 then 1 else 0 else 0, fun ψ hψ => ?_⟩
  ext b ν
  by_cases linear : ∃ j, ν = Pi.single j 1
  · obtain ⟨i, rfl⟩ := linear
    have same (j : Fin n) : (Pi.single i 1 : Fin n → ℕ) = Pi.single j 1 ↔ i = j :=
      ⟨fun h => by simpa [Pi.single_apply] using congrFun h i, fun h => h ▸ rfl⟩
    simp [same]
  · have : ψ b ν = 0 := mem_ringComponent.1 (mem_vectors.1 hψ b) ν fun hν => by
      obtain ⟨μ, i, hμ, rfl⟩ := exponent_split (d := 0) hν
      exact linear ⟨i, by rw [exponent_eq_zero hμ, zero_add]⟩
    simp [this, not_exists.1 linear]

end Froberg.Dual
