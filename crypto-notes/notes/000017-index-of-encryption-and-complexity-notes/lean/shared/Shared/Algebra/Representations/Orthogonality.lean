import Shared.Algebra.Representations.Schur

/-! # The orthogonality relations, for matrix entries and for characters -/

noncomputable section

open Finset Matrix Module

namespace UnitaryRep

variable {G l m n : Type*} [Group G] [Fintype G] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {τ : UnitaryRep G l} {σ : UnitaryRep G m} {ρ : UnitaryRep G n}

/-! ## Matrix entries -/

/-- The sum of the conjugates of a matrix in an irreducible representation. -/
theorem IsIrreducible.sum_conj (hρ : ρ.IsIrreducible) (M : Matrix n n ℂ) :
    ∑ g, ρ g * M * (ρ g)ᴴ = (Fintype.card G * M.trace / Fintype.card n) • 1 := by
  rw [hρ.eq_trace_smul_one (sum_mem_intertwiners ρ ρ M)]
  simp [trace_mul_cycle _ M]

theorem sum_apply_mul_star_apply (σ : UnitaryRep G m) (ρ : UnitaryRep G n) (a b : n) (c d : m) :
    ∑ g, ρ g a b * star (σ g c d) = (∑ g, ρ g * single b d (1 : ℂ) * (σ g)ᴴ) a c := by
  simp [Matrix.sum_apply, mul_apply, single, ite_and]

/-- **Schur orthogonality** within one irreducible representation. -/
theorem IsIrreducible.orthogonality (hρ : ρ.IsIrreducible) (a b c d : n) :
    ∑ g, ρ g a b * star (ρ g c d) = if a = c ∧ b = d then (Fintype.card G / Fintype.card n : ℂ) else 0 := by
  rw [sum_apply_mul_star_apply, hρ.sum_conj]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]

/-- **Schur orthogonality** between inequivalent irreducible representations. -/
theorem IsIrreducible.orthogonality_of_not_equivalent (hσ : σ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (h : ¬σ.Equivalent ρ) (a b : n) (c d : m) : ∑ g, ρ g a b * star (σ g c d) = 0 := by
  rw [sum_apply_mul_star_apply, hσ.eq_zero_of_not_equivalent hρ h (sum_mem_intertwiners σ ρ _), Matrix.zero_apply]

/-- The function on the group that the matrix `A` contributes to the Fourier inversion formula. -/
def inverseFourier (σ : UnitaryRep G m) (A : Matrix m m ℂ) (g : G) : ℂ :=
  Fintype.card m / Fintype.card G * (A * (σ g)ᴴ).trace

theorem fourier_inverseFourier_apply (σ : UnitaryRep G m) (ρ : UnitaryRep G n) (A : Matrix m m ℂ) (a b : n) :
    ρ.fourier (σ.inverseFourier A) a b =
      ∑ c, ∑ d, Fintype.card m / Fintype.card G * A c d * ∑ g, ρ g a b * star (σ g c d) := by
  simp only [fourier_apply, inverseFourier, trace, diag_apply, mul_apply, conjTranspose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun g _ => by ring

/-- **Burnside's theorem.** Every matrix is a linear combination of the matrices of an irreducible representation. -/
theorem IsIrreducible.fourier_inverseFourier (hσ : σ.IsIrreducible) (A : Matrix m m ℂ) :
    σ.fourier (σ.inverseFourier A) = A := by
  have h₁ : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hσ.card_pos.ne'
  have h₂ : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext a b
  simp only [fourier_inverseFourier_apply, hσ.orthogonality]
  simp [ite_and]
  field_simp

theorem IsIrreducible.fourier_inverseFourier_of_not_equivalent (hσ : σ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (h : ¬σ.Equivalent ρ) (A : Matrix m m ℂ) : ρ.fourier (σ.inverseFourier A) = 0 := by
  ext a b
  simp only [fourier_inverseFourier_apply, hσ.orthogonality_of_not_equivalent hρ h]
  simp

/-! ## Characters -/

/-- The dimension of the space of fixed vectors is the mean of the character. -/
theorem finrank_invariants (ρ : UnitaryRep G n) :
    (finrank ℂ ρ.invariants : ℂ) = (∑ g, ρ.character g) / Fintype.card G := by
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  rw [div_eq_inv_mul, ← Nat.card_eq_fintype_card, ← character_toRepresentation]
  exact ρ.toRepresentation.card_inv_mul_sum_char_eq_finrank.symm

/-- The dimension of the space of intertwiners is the inner product of the characters. -/
theorem multiplicity_eq (σ : UnitaryRep G m) (ρ : UnitaryRep G n) :
    (multiplicity σ ρ : ℂ) = (∑ g, ρ.character g * star (σ.character g)) / Fintype.card G := by
  simp only [multiplicity_eq_finrank_invariants, finrank_invariants, character_tensor, character_dual]

theorem sum_character_mul_star (σ : UnitaryRep G m) (ρ : UnitaryRep G n) :
    ∑ g, ρ.character g * star (σ.character g) = Fintype.card G * multiplicity σ ρ := by
  rw [multiplicity_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

theorem multiplicity_comm (σ : UnitaryRep G m) (ρ : UnitaryRep G n) : multiplicity σ ρ = multiplicity ρ σ := by
  rw [← Nat.cast_inj (R := ℂ), multiplicity_eq, multiplicity_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp [character_inv, mul_comm]

theorem multiplicity_congr_right (τ : UnitaryRep G l) (h : σ.character = ρ.character) :
    multiplicity τ σ = multiplicity τ ρ := by
  rw [← Nat.cast_inj (R := ℂ), multiplicity_eq, multiplicity_eq, h]

theorem multiplicity_congr_left (τ : UnitaryRep G l) (h : σ.character = ρ.character) :
    multiplicity σ τ = multiplicity ρ τ := by
  rw [← Nat.cast_inj (R := ℂ), multiplicity_eq, multiplicity_eq, h]

theorem multiplicity_trivial (ρ : UnitaryRep G n) : multiplicity (trivial G) ρ = finrank ℂ ρ.invariants := by
  rw [← Nat.cast_inj (R := ℂ), multiplicity_eq, finrank_invariants]
  simp

/-- An irreducible representation occurs in the regular representation as often as its dimension. -/
theorem multiplicity_regular [DecidableEq G] (σ : UnitaryRep G m) :
    multiplicity σ (ofMulAction G G) = Fintype.card m := by
  rw [← Nat.cast_inj (R := ℂ), multiplicity_eq]
  simp [character_regular]

omit [Fintype G] in
/-- A representation is irreducible exactly when its character has norm one. -/
theorem isIrreducible_iff_multiplicity_self : ρ.IsIrreducible ↔ multiplicity ρ ρ = 1 := by
  have hle : Submodule.span ℂ {1} ≤ intertwiners ρ ρ :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 one_mem_intertwiners)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.nonempty
    rw [multiplicity, ← hle.antisymm fun A hA =>
      Submodule.mem_span_singleton.2 ((h.exists_eq_smul_one hA).imp fun _ => Eq.symm)]
    exact finrank_span_singleton one_ne_zero
  · have : Nonempty n := not_isEmpty_iff.1 fun _ =>
      one_ne_zero (h.symm.trans (multiplicity_eq_zero_iff.2 fun _ _ => Subsingleton.elim _ _))
    have he := Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton one_ne_zero).trans h.symm)
    exact isIrreducible_of_forall_eq_smul_one fun A hA => (Submodule.mem_span_singleton.1 (he.ge hA)).imp fun _ => Eq.symm

omit [Fintype G] in
theorem IsIrreducible.multiplicity_self (h : ρ.IsIrreducible) : multiplicity ρ ρ = 1 :=
  isIrreducible_iff_multiplicity_self.1 h

/-- **Frobenius reciprocity** for a transitive action: the multiplicity of `σ` in the permutation representation is the
dimension of the space of vectors of `σ` that the stabilizer `K` of a point fixes. -/
theorem multiplicity_ofMulAction [MulAction G n] (σ : UnitaryRep G m) {x : n} (hx : ∀ y, ∃ g : G, g • x = y)
    (K : Subgroup G) (hK : ∀ g, g ∈ K ↔ g • x = x) :
    multiplicity σ (ofMulAction G n) = finrank ℂ (σ.comp K.subtype).invariants := by
  classical
  have key (f : G → ℂ) (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
      ∑ g, f g * star ((ofMulAction G n).character g) = Fintype.card n * ∑ g : K, f g := by
    simp only [character_ofMulAction, star_natCast]
    simp only [← sum_boole, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm, ← Finset.mul_sum, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun y _ => ?_
    obtain ⟨h, rfl⟩ := hx y
    rw [← sum_filter]
    refine (sum_bij (fun g _ => h * g.1 * h⁻¹) (fun g _ => ?_) (fun a _ b _ e => by simpa using e) (fun g hg => ?_)
      fun g _ => (hf _ _).symm).symm
    · simp [mul_smul, (hK _).1 g.2]
    · exact ⟨⟨h⁻¹ * g * h, (hK _).2 (by simp [mul_smul, (mem_filter.1 hg).2])⟩, mem_univ _, by simp [mul_assoc]⟩
  have hcard : Fintype.card G = Fintype.card n * Fintype.card K := by
    choose r hr using hx
    rw [← Fintype.card_prod]
    refine Fintype.card_congr ⟨fun g => (g • x, ⟨(r (g • x))⁻¹ * g, ?_⟩), fun p => r p.1 * p.2, fun g => by simp, ?_⟩
    · rw [hK, mul_smul, inv_smul_eq_iff, hr]
    · rintro ⟨y, g⟩
      simp [mul_smul, (hK _).1 g.2, hr]
  have : Nonempty n := ⟨x⟩
  rw [multiplicity_comm, ← Nat.cast_inj (R := ℂ), multiplicity_eq, finrank_invariants, key _ σ.character_conj, hcard,
    Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rfl

end UnitaryRep
