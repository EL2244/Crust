import AffineExtractors.Rank.SideBySide

/-!
# Slicing cannot raise `ρ`

This is Lemma 7.4. The number `1 - ρ Q` is the part of the algebra that is left modulo `Q`. One equation `t = 0` halves
the algebra, and because `t² = 0`, it keeps at least half of what is left.

The paper changes coordinates so that the equations of the slice are variables. We adjoin the coordinates of the slice
as new variables, and impose the equations `x i = slice i`. These need not even be linear.
-/

noncomputable section

namespace AffineExtractors

open Exterior Module MvPolynomial
open LinearMap (mulLeft range)

variable {σ τ 𝕃 A B : Type} [Field 𝕃] [CommRing A] [Algebra 𝕃 A] [CommRing B] [Algebra 𝕃 B]

/-- Suppose that `W` spans an algebra modulo `P` and some elements `t i` with square zero. Then what is left modulo `P`
alone is larger than `W` by a factor of at most two for each `t i`, since `W + t W` spans without the help of `t`. -/
theorem finrank_le_of_square_zero [FiniteDimensional 𝕃 A] {t : σ → A} (square_zero : ∀ i, t i ^ 2 = 0) (P : A)
    (s : Finset σ) (W : Submodule 𝕃 A) (spans : ∀ a, ∃ w ∈ W, ∃ b, a - w - P * b ∈ Ideal.span (t '' s)) :
    finrank 𝕃 A ≤ finrank 𝕃 (range (mulLeft 𝕃 P)) + 2 ^ s.card * finrank 𝕃 W := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul, ← finrank_top]
    refine (Submodule.finrank_mono fun a _ => ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    obtain ⟨w, hw, b, h⟩ := spans a
    have h : a - w - P * b = 0 := by simpa using h
    exact Submodule.mem_sup.2 ⟨P * b, ⟨b, rfl⟩, w, hw, by linear_combination -h⟩
  | insert i s new ih =>
    refine (ih (W ⊔ W.map (mulLeft 𝕃 (t i))) fun a => ?_).trans (Nat.add_le_add_left ?_ _)
    · simp only [Finset.coe_insert, Set.image_insert_eq, Ideal.mem_span_insert] at spans
      obtain ⟨w, hw, b, c, z, hz, eq⟩ := spans a
      obtain ⟨w', hw', b', c', z', hz', eq'⟩ := spans c
      refine ⟨w + t i * w', Submodule.add_mem_sup hw ⟨w', hw', rfl⟩, b + t i * b', ?_⟩
      rw [show a - (w + t i * w') - P * (b + t i * b') = z + t i * z' by
        linear_combination eq + t i * eq' + c' * square_zero i]
      exact add_mem hz (Ideal.mul_mem_left _ _ hz')
    · rw [Finset.card_insert_of_notMem new, pow_succ, mul_assoc, two_mul]
      exact Nat.mul_le_mul_left _ <|
        (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left (W.finrank_map_le _) _)

/-- Suppose that the equations `t i = 0` turn the algebra `A` into `B` and the element `P` into `P'`, and that each of
them halves the dimension. Then each of them divides the rank of `P` by at least two. -/
theorem rank_on_slice_le [FiniteDimensional 𝕃 A] [FiniteDimensional 𝕃 B] [Fintype σ] {t : σ → A} {P : A} {P' : B}
    (square_zero : ∀ i, t i ^ 2 = 0) (φ : B →ₐ[𝕃] A) (onto : ∀ a, ∃ b, a - φ b ∈ Ideal.span (.range t))
    (halves : finrank 𝕃 A = 2 ^ Fintype.card σ * finrank 𝕃 B) (congruent : P - φ P' ∈ Ideal.span (.range t)) :
    2 ^ Fintype.card σ * finrank 𝕃 (range (mulLeft 𝕃 P')) ≤ finrank 𝕃 (range (mulLeft 𝕃 P)) := by
  obtain ⟨W, complement⟩ := (range (mulLeft 𝕃 P')).exists_isCompl
  have large := finrank_le_of_square_zero square_zero P .univ (W.map φ.toLinearMap) fun a => by
    obtain ⟨b, hb⟩ := onto a
    obtain ⟨_, ⟨c, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (complement.sup_eq_top.ge (Submodule.mem_top (x := b)))
    refine ⟨φ w, ⟨w, hw, rfl⟩, φ c, ?_⟩
    rw [Finset.coe_univ, Set.image_univ, show a - φ w - P * φ c = a - φ (P' * c + w) - φ c * (P - φ P') by
      rw [map_add, map_mul]; ring]
    exact sub_mem hb (Ideal.mul_mem_left _ _ congruent)
  rw [halves, ← Submodule.finrank_add_eq_of_isCompl complement, mul_add] at large
  exact Nat.le_of_add_le_add_right (large.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (W.finrank_map_le _)) _))

/-- Renaming variables respects the rule `y² = 0`. -/
theorem Exterior.exists_rename (f : σ → τ) :
    ∃ φ : Exterior σ 𝕃 →ₐ[𝕃] Exterior τ 𝕃, ∀ Q, φ (reduce Q) = reduce (rename f Q) :=
  ⟨Ideal.quotientMapₐ _ (rename f) <| Ideal.span_le.2 <| Set.range_subset_iff.2 fun i =>
    Ideal.mem_comap.2 (Ideal.subset_span ⟨f i, by simp⟩), fun _ => rfl⟩

/-- Modulo the equations of the slice, every polynomial equals its restriction to the slice. -/
theorem sub_restriction_mem (ψ : MvPolynomial (σ ⊕ τ) 𝕃 →ₐ[𝕃] A) (slice : σ → MvPolynomial τ 𝕃) (p) :
    ψ p - ψ (rename .inr (bind₁ (Sum.elim slice X) p)) ∈
      Ideal.span (.range fun i => ψ (X (.inl i) - rename .inr (slice i))) := by
  let π := (Ideal.Quotient.mkₐ 𝕃 (.span (.range fun i => ψ (X (.inl i) - rename .inr (slice i))))).comp ψ
  suffices π = π.comp ((rename .inr).comp (bind₁ (Sum.elim slice X))) from Ideal.Quotient.eq.1 (AlgHom.congr_fun this p)
  refine MvPolynomial.algHom_ext ?_
  simp only [AlgHom.comp_apply, bind₁_X_right]
  rintro (i | j)
  · exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, map_sub ψ _ _⟩)
  · rw [Sum.elim_inr, rename_X]

variable [Fintype σ] [Fintype τ] [CharP 𝕃 2]

/-- **Lemma 7.4.** Substituting polynomials without constant terms for the variables cannot raise `ρ`. -/
theorem ρ_bind₁_le {slice : σ → MvPolynomial τ 𝕃} (h : ∀ i, (slice i).coeff 0 = 0) (Q : MvPolynomial σ 𝕃) :
    ρ (bind₁ slice Q) ≤ ρ Q := by
  classical
  obtain ⟨φ, hφ⟩ := Exterior.exists_rename (𝕃 := 𝕃) (Sum.inr : τ → σ ⊕ τ)
  have square_zero (i : σ) : reduce (X (Sum.inl i) - rename .inr (slice i)) ^ 2 = 0 := reduce_sq <| by
    rw [← constantCoeff_eq, map_sub, constantCoeff_X, constantCoeff_rename, constantCoeff_eq, h i, sub_zero]
  have restrict := sub_restriction_mem reduce slice
  simp only [← hφ] at restrict
  have count := rank_on_slice_le square_zero φ (reduce_surjective.forall.2 fun p => ⟨_, restrict p⟩)
    (by rw [Exterior.finrank_eq, Exterior.finrank_eq, Fintype.card_sum, pow_add]) (restrict (rename .inl Q))
  rw [bind₁_rename, Sum.elim_comp_inl] at count
  rw [← ρ_rename_inl (τ := τ) Q, ρ, ρ, Fintype.card_sum, pow_add, ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity)).2 ?_) (by positivity)
  exact_mod_cast count

theorem ρ_rename_le (f : σ → τ) (Q : MvPolynomial σ 𝕃) : ρ (rename f Q) ≤ ρ Q := by
  rw [rename_eq_aeval]
  exact ρ_bind₁_le (slice := X ∘ f) (fun i => coeff_zero_X (f i)) Q

/-- A single variable is a fair coin. -/
theorem ρ_X (i : σ) : ρ (X i : MvPolynomial σ 𝕃) = 1 / 2 := by
  refine le_antisymm (ρ_le_half (coeff_zero_X i)) (le_trans ?_ (ρ_rename_le (fun _ => ()) _))
  have nonzero : mulMatrix (X () : MvPolynomial Unit 𝕃) ≠ 0 := fun h => by
    simpa [X, mulMatrix_monomial] using congrFun₂ h (fun _ => true) fun _ => false
  rw [rename_X, ρ_eq_rank, Fintype.card_unit, pow_one]
  exact div_le_div_of_nonneg_right (mod_cast Matrix.rank_pos_iff.2 nonzero) zero_le_two

end AffineExtractors
