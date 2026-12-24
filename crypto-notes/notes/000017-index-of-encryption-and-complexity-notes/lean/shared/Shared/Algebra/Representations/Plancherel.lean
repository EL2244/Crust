import Shared.Algebra.Representations.Decomposition

/-! # Fourier analysis on a finite group

Sums over a complete family of irreducible representations: inversion, Plancherel's formula, and the isotypic
projections. -/

noncomputable section

open Finset Matrix Module

namespace UnitaryRep

variable {G H ι m n : Type*} [Group G] [Fintype G] [Group H] [Fintype ι] [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {φ : ∀ i, UnitaryRep G (d i)}

theorem isotypicProjection_eq_fourier (σ : UnitaryRep G m) (ρ : UnitaryRep G n) :
    isotypicProjection σ ρ = ρ.fourier (σ.inverseFourier 1) := by
  rw [isotypicProjection, ← fourier_smul]
  congr 1
  ext g
  simp [inverseFourier, character]

namespace IsCompleteFamily

variable (hφ : IsCompleteFamily φ) (σ : UnitaryRep G m) (ρ : UnitaryRep G n) (f f' : G → ℂ)
include hφ

omit [Fintype G] in
theorem character_eq_sum (g : G) : ρ.character g = ∑ i, multiplicity (φ i) ρ * (φ i).character g := by
  obtain ⟨V, hV⟩ := hφ.exists_isDecomposition ρ fun _ => rfl
  rw [hV.character_eq, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (sum_const ((φ i).character g)).trans (by simp)

omit [Fintype G] in
theorem card_eq_sum : Fintype.card n = ∑ i, multiplicity (φ i) ρ * Fintype.card (d i) := by
  rw [← Nat.cast_inj (R := ℂ)]
  simpa using hφ.character_eq_sum ρ 1

theorem multiplicity_eq_sum : multiplicity σ ρ = ∑ i, multiplicity (φ i) σ * multiplicity (φ i) ρ := by
  obtain ⟨V, hV⟩ := hφ.exists_isDecomposition ρ fun _ => rfl
  rw [hV.multiplicity_eq_sum, Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => (sum_const (multiplicity σ (φ i))).trans (by simp [multiplicity_comm σ, mul_comm])

theorem trace_fourier_eq_sum : (ρ.fourier f).trace = ∑ i, multiplicity (φ i) ρ * ((φ i).fourier f).trace := by
  simp only [trace_fourier, hφ.character_eq_sum ρ, Finset.mul_sum, mul_left_comm (f _)]
  exact sum_comm

/-- The squared Hilbert-Schmidt norm of a Fourier transform adds up over the irreducible parts. -/
theorem sum_norm_sq_fourier_eq_sum :
    ∑ a, ∑ b, ‖ρ.fourier f a b‖ ^ 2 = ∑ i, multiplicity (φ i) ρ * ∑ a, ∑ b, ‖(φ i).fourier f a b‖ ^ 2 := by
  have h := hφ.trace_fourier_eq_sum ρ fun x => ∑ g, f g * (fun g => star (f g⁻¹)) (g⁻¹ * x)
  simp only [← fourier_mul_fourier _ f fun g => star (f g⁻¹), ← conjTranspose_fourier] at h
  have hz (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by rw [Complex.sq_norm]; exact Complex.mul_conj z
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, hz] at h
  exact_mod_cast h

theorem sum_card_mul_character [DecidableEq G] (g : G) :
    ∑ i, Fintype.card (d i) * (φ i).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  simp only [← character_regular, hφ.character_eq_sum (ofMulAction G G), multiplicity_regular]

/-- The squares of the dimensions add up to the order of the group. -/
theorem sum_card_sq : ∑ i, Fintype.card (d i) ^ 2 = Fintype.card G := by
  classical
  simp only [hφ.card_eq_sum (ofMulAction G G), multiplicity_regular, sq]

/-- **Fourier inversion.** -/
theorem fourier_inversion (g : G) :
    ∑ i, Fintype.card (d i) * ((φ i).fourier f * φ i g⁻¹).trace = Fintype.card G * f g := by
  classical
  have h := hφ.trace_fourier_eq_sum (ofMulAction G G) fun x => f (x * g⁻¹⁻¹)
  simp only [multiplicity_regular] at h
  simp only [fourier_mul_apply, ← h]
  simp [trace_fourier, character_regular, mul_comm]

/-- **Parseval's formula.** -/
theorem parseval : ∑ i, Fintype.card (d i) * ((φ i).fourier f * ((φ i).fourier f')ᴴ).trace =
    Fintype.card G * ∑ g, f g * star (f' g) := by
  simpa [conjTranspose_fourier, fourier_mul_fourier] using
    hφ.fourier_inversion (fun x => ∑ g, f g * star (f' (g⁻¹ * x)⁻¹)) 1

/-- **Plancherel's formula.** -/
theorem plancherel :
    ∑ i, Fintype.card (d i) * ∑ a, ∑ b, ‖(φ i).fourier f a b‖ ^ 2 = Fintype.card G * ∑ g, ‖f g‖ ^ 2 := by
  have h := hφ.parseval f f
  have hz (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℝ) := by rw [Complex.sq_norm]; exact Complex.mul_conj z
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, hz] at h
  exact_mod_cast h

variable {f f'} in
theorem eq_of_fourier_eq (h : ∀ i, (φ i).fourier f = (φ i).fourier f') : f = f' := funext fun g =>
  mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := G))) (by simp only [← hφ.fourier_inversion, h])

/-- The Fourier coefficients of a function can be prescribed freely. -/
theorem exists_fourier_eq (A : ∀ i, Matrix (d i) (d i) ℂ) : ∃ f : G → ℂ, ∀ i, (φ i).fourier f = A i := by
  refine ⟨fun g => ∑ j, (φ j).inverseFourier (A j) g, fun i => ?_⟩
  simp only [fourier, Finset.sum_smul]
  rw [sum_comm]
  exact (Fintype.sum_eq_single i fun j hj => (hφ.isIrreducible j).fourier_inverseFourier_of_not_equivalent
    (hφ.isIrreducible i) (mt (hφ.eq_of_equivalent j i) hj) _).trans ((hφ.isIrreducible i).fourier_inverseFourier _)

variable {f f'} in
/-- A representation sees exactly the Fourier coefficients at the irreducible representations that occur in it. -/
theorem fourier_eq_iff :
    ρ.fourier f = ρ.fourier f' ↔ ∀ i, multiplicity (φ i) ρ ≠ 0 → (φ i).fourier f = (φ i).fourier f' := by
  refine ⟨fun h i hi => ?_, fun h => ?_⟩
  · obtain ⟨V, hV, hiso⟩ := (hφ.isIrreducible i).multiplicity_ne_zero_iff.1 hi
    have := congrArg (fun A => Vᴴ * (A * V)) h
    simp only [fourier_mul_of_mem_intertwiners _ hV] at this
    simpa only [← Matrix.mul_assoc, hiso, one_mul] using this
  · obtain ⟨V, hV⟩ := hφ.exists_isDecomposition ρ fun _ => rfl
    rw [hV.fourier_eq, hV.fourier_eq]
    exact sum_congr rfl fun p _ => by rw [h p.1 p.2.pos.ne']

/-- The dimension of the algebra that the matrices of a representation span. -/
theorem finrank_span_range :
    finrank ℂ (Submodule.span ℂ (Set.range ρ)) = ∑ i with multiplicity (φ i) ρ ≠ 0, Fintype.card (d i) ^ 2 := by
  let F : (G → ℂ) →ₗ[ℂ] Matrix n n ℂ := ⟨⟨ρ.fourier, ρ.fourier_add⟩, fun c f => ρ.fourier_smul f c⟩
  let E : (G → ℂ) →ₗ[ℂ] ((i : {i // multiplicity (φ i) ρ ≠ 0}) × d i × d i → ℂ) :=
    ⟨⟨fun f p => (φ p.1).fourier f p.2.1 p.2.2, fun f f' => by ext; simp [fourier_add]⟩,
      fun c f => by ext; simp [fourier_smul]⟩
  have hF : Submodule.span ℂ (Set.range ρ) = LinearMap.range F :=
    Submodule.ext fun _ => Submodule.mem_span_range_iff_exists_fun ℂ
  have hker : LinearMap.ker F = LinearMap.ker E := Submodule.ext fun f => by
    have := hφ.fourier_eq_iff ρ (f := f) (f' := 0)
    simp only [fourier_zero] at this
    exact this.trans ⟨fun h => funext fun p => congrFun₂ (h p.1 p.1.2) _ _,
      fun h i hi => Matrix.ext fun a b => congrFun h ⟨⟨i, hi⟩, a, b⟩⟩
  have hE : LinearMap.range E = ⊤ := eq_top_iff.2 fun v _ => by
    obtain ⟨f, hf⟩ := hφ.exists_fourier_eq fun i => of fun a b => if h : _ then v ⟨⟨i, h⟩, a, b⟩ else 0
    exact ⟨f, funext fun p => (congrFun₂ (hf p.1) _ _).trans (dite_eq_left p.1.2)⟩
  have h₁ := F.finrank_range_add_finrank_ker
  rw [hker, ← E.finrank_range_add_finrank_ker, add_left_inj] at h₁
  rw [hF, h₁, hE, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_sigma]
  simp only [Fintype.card_prod, sq]
  exact (sum_subtype _ (by simp) fun i => Fintype.card (d i) * Fintype.card (d i)).symm

/-- The isotypic projections add up to the identity. -/
theorem sum_isotypicProjection : ∑ i, isotypicProjection (φ i) ρ = 1 := by
  classical
  simp only [isotypicProjection, fourier, Finset.smul_sum, smul_smul, ← character_inv, div_mul_eq_mul_div]
  rw [sum_comm]
  simp only [← Finset.sum_smul, ← sum_div, hφ.sum_card_mul_character]
  rw [Fintype.sum_eq_single 1] <;> simp +contextual

omit [Fintype G] [Fintype ι] in
theorem comp (e : H ≃* G) : IsCompleteFamily fun i => (φ i).comp e.toMonoidHom where
  isIrreducible i := (hφ.isIrreducible i).comp e.surjective
  eq_of_equivalent i j h := hφ.eq_of_equivalent i j (h.imp fun _ hU => ⟨e.surjective.forall.2 hU.1, hU.2⟩)
  complete k σ hσ := by
    obtain ⟨i, U, hU, h⟩ := hφ.complete k _ (hσ.comp (f := e.symm.toMonoidHom) e.symm.surjective)
    exact ⟨i, U, fun x => by simpa using hU (e x), h⟩

omit [Fintype G] [Fintype ι] in
variable {σ} in
theorem exists_equivalent (hσ : σ.IsIrreducible) : ∃ i, (φ i).Equivalent σ := by
  have := hσ.nonempty
  obtain ⟨k, τ, hτ, V, hV, hiso, -⟩ :=
    IsInvariant.exists_irreducible (ρ := σ) (W := ⊤) (fun _ _ _ => Submodule.mem_top) top_ne_bot
  refine (hφ.complete k τ hτ).imp fun i h => h.trans ?_
  by_contra hne
  exact hτ.multiplicity_ne_zero_iff.2 ⟨V, hV, hiso⟩ (hτ.multiplicity_eq_zero hσ hne)

end IsCompleteFamily

/-- Inequivalent irreducible representations whose squared dimensions add up to the order of the group are all there are. -/
theorem isCompleteFamily_of_sum_card_sq (hirr : ∀ i, (φ i).IsIrreducible) (hne : ∀ i j, (φ i).Equivalent (φ j) → i = j)
    (hsum : ∑ i, Fintype.card (d i) ^ 2 = Fintype.card G) : IsCompleteFamily φ := by
  classical
  refine ⟨hirr, hne, fun k σ hσ => ?_⟩
  obtain ⟨κ, _, e, ψ, hψ⟩ := exists_isCompleteFamily G
  choose r hr using fun i => hψ.exists_equivalent (hirr i)
  obtain ⟨j, hj⟩ := hψ.complete k σ hσ
  suffices j ∈ univ.image r by obtain ⟨i, -, rfl⟩ := mem_image.1 this; exact ⟨i, (hr i).symm.trans hj⟩
  by_contra hj'
  have := sum_lt_sum_of_subset (f := fun j => Fintype.card (Fin (e j)) ^ 2) (subset_univ _) (mem_univ j) hj'
    (pow_pos (hψ.isIrreducible j).card_pos 2) fun _ _ _ => Nat.zero_le _
  have hinj : Function.Injective r := fun a b h => hne a b ((hr a).symm.trans (by rw [h]; exact hr b))
  rw [sum_image hinj.injOn, hψ.sum_card_sq] at this
  simp only [(hr _).card_eq, hsum, lt_irrefl] at this

/-! ## Isotypic projections -/

variable {l : Type*} [Fintype l] [DecidableEq l] {σ : UnitaryRep G m} {τ : UnitaryRep G l} {ρ : UnitaryRep G n}

theorem isotypicProjection_mul_of_mem_intertwiners (σ : UnitaryRep G m) {T : Matrix n l ℂ} (hT : T ∈ intertwiners τ ρ) :
    isotypicProjection σ ρ * T = T * isotypicProjection σ τ := by
  simp only [isotypicProjection_eq_fourier, fourier_mul_of_mem_intertwiners _ hT]

theorem isotypicProjection_mem_intertwiners : isotypicProjection σ ρ ∈ intertwiners ρ ρ :=
  Submodule.smul_mem _ _ fun g => by simp only [apply_mul_fourier, fourier_mul_apply, σ.character_mul_comm g⁻¹]

theorem isHermitian_isotypicProjection : (isotypicProjection σ ρ).IsHermitian := by
  simp [IsHermitian, isotypicProjection, conjTranspose_fourier, character_inv]

theorem trace_isotypicProjection : (isotypicProjection σ ρ).trace = Fintype.card m * multiplicity σ ρ := by
  simp only [isotypicProjection, trace_smul, trace_fourier, multiplicity_eq, smul_eq_mul, mul_comm (star _)]
  ring

theorem IsIrreducible.isotypicProjection_self (hσ : σ.IsIrreducible) : isotypicProjection σ σ = 1 := by
  rw [isotypicProjection_eq_fourier, hσ.fourier_inverseFourier]

theorem IsIrreducible.isotypicProjection_eq_zero (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible) (h : ¬σ.Equivalent τ) :
    isotypicProjection σ τ = 0 := by
  rw [isotypicProjection_eq_fourier, hσ.fourier_inverseFourier_of_not_equivalent hτ h]

theorem IsIrreducible.isotypicProjection_eq_one (hσ : σ.IsIrreducible) (h : σ.Equivalent τ) :
    isotypicProjection σ τ = 1 := by
  rw [← (h.isIrreducible hσ).isotypicProjection_self, isotypicProjection, isotypicProjection, h.card_eq, h.character_eq]

theorem IsIrreducible.isotypicProjection_mul_self (hσ : σ.IsIrreducible) :
    isotypicProjection σ ρ * isotypicProjection σ ρ = isotypicProjection σ ρ := by
  obtain ⟨κ, _, e, ψ, hψ⟩ := exists_isCompleteFamily G
  rw [isotypicProjection_eq_fourier, fourier_mul_fourier, hψ.fourier_eq_iff]
  intro i _
  rw [← fourier_mul_fourier, ← isotypicProjection_eq_fourier]
  by_cases h : σ.Equivalent (ψ i)
  · rw [hσ.isotypicProjection_eq_one h, one_mul]
  · rw [hσ.isotypicProjection_eq_zero (hψ.isIrreducible i) h, zero_mul]

theorem IsIrreducible.isotypicProjection_mul_eq_zero (hσ : σ.IsIrreducible) (hτ : τ.IsIrreducible)
    (hne : ¬σ.Equivalent τ) : isotypicProjection σ ρ * isotypicProjection τ ρ = 0 := by
  obtain ⟨κ, _, e, ψ, hψ⟩ := exists_isCompleteFamily G
  rw [isotypicProjection_eq_fourier, isotypicProjection_eq_fourier, fourier_mul_fourier, ← ρ.fourier_zero,
    hψ.fourier_eq_iff]
  intro i _
  rw [← fourier_mul_fourier, ← isotypicProjection_eq_fourier, ← isotypicProjection_eq_fourier, fourier_zero]
  by_cases h : σ.Equivalent (ψ i)
  · rw [hτ.isotypicProjection_eq_zero (hψ.isIrreducible i) fun h' => hne (h.trans h'.symm), mul_zero]
  · rw [hσ.isotypicProjection_eq_zero (hψ.isIrreducible i) h, zero_mul]

end UnitaryRep
