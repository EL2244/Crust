import AndGates.Background.Fields
import AndGates.Background.Subspaces
import AndGates.Monomial.Windows
import Shared.Algebra.Fields.Trace

/-!
# Extending the scalars (Section 3.3)

A subspace `V` of the field gives the space `extension V` of all linear combinations, with coefficients in the whole field,
of the sequences of conjugates of its elements. This file proves that it has the three properties of `IsGabidulin`. The
main one is Lemma 3.6.
-/

noncomputable section

namespace AndGates.Monomial

open Finset Module

variable {n k : ℕ} {L : BinaryField n}

/-! ## The Frobenius map -/

/-- Squaring is an automorphism of the field. The `j`-th conjugate of `x` is `(σ ^ j) x`, for any integer `j`. -/
def σ : L ≃ₐ[𝔽₂] L := FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽₂ L

theorem σ_apply (x : L) : σ x = x ^ 2 := rfl

theorem σ_pow_apply (j : ℕ) (x : L) : (σ ^ j : L ≃ₐ[𝔽₂] L) x = x ^ 2 ^ j := by
  rw [AlgEquiv.coe_pow, σ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

/-- The conjugates form a circle, because `n` squarings lead back to the start. -/
theorem σ_zpow_eq {i j : ℤ} (h : (n : ℤ) ∣ i - j) : (σ ^ i : L ≃ₐ[𝔽₂] L) = σ ^ j := by
  rwa [← orderOf_dvd_sub_iff_zpow_eq_zpow, σ, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, L.finrank_eq]

/-- If `s` is coprime to `n`, then `σ ^ s` fixes only 0 and 1. -/
theorem eq_zero_or_one_of_fixed {s : ℤ} (coprime : IsCoprime s n) (x : L) (fixed : (σ ^ s : L ≃ₐ[𝔽₂] L) x = x) :
    x = 0 ∨ x = 1 := by
  obtain ⟨t, u, bezout⟩ := coprime
  have square : ((σ ^ s) ^ t : L ≃ₐ[𝔽₂] L) x = x := (MulAction.stabilizer (L ≃ₐ[𝔽₂] L) x).zpow_mem fixed t
  rw [← zpow_mul, σ_zpow_eq (j := 1) ⟨-u, by linear_combination bezout⟩, zpow_one, σ_apply] at square
  exact eq_zero_or_one_of_sq_eq_self square

/-! ## Skew polynomials have few roots -/

/-- The heart of **Lemma 3.6**. If the automorphism `τ` fixes only 0 and 1, then no nonzero polynomial in `τ` of degree
less than `k` vanishes on a subspace of dimension `k`. -/
theorem coeff_eq_zero_of_vanishes {τ : L ≃ₐ[𝔽₂] L} (fixed : ∀ x, τ x = x → x = 0 ∨ x = 1) {V : Submodule 𝔽₂ L}
    (dim : k ≤ finrank 𝔽₂ V) {c : ℕ → L} (vanishes : ∀ x ∈ V, ∑ i ∈ range k, c i * (τ ^ i) x = 0) : ∀ i < k, c i = 0 := by
  induction k generalizing V c with
  | zero => nofun
  | succ k ih =>
    obtain ⟨v, mem, nonzero⟩ := V.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at dim)
    -- Divide by the map `φ`, whose kernel is `{0, v}`. The quotient and the remainder are given by partial sums.
    let φ : L →ₗ[𝔽₂] L := (.id - τ.toLinearMap) ∘ₗ .mulLeft 𝔽₂ v⁻¹
    let sums (j : ℕ) : L := ∑ i ∈ range j, c i * (τ ^ i) v
    have division (x : L) (j : ℕ) : ∑ i ∈ range (j + 1), c i * (τ ^ i) x =
        ∑ i ∈ range j, sums (i + 1) * (τ ^ i) (φ x) + sums (j + 1) * (τ ^ j) (v⁻¹ * x) := by
      obtain ⟨y, rfl⟩ : ∃ y, x = v * y := ⟨v⁻¹ * x, by simp [nonzero]⟩
      rw [show φ (v * y) = v⁻¹ * (v * y) - τ (v⁻¹ * (v * y)) from rfl, inv_mul_cancel_left₀ nonzero]
      induction j with
      | zero => simp [sums, mul_assoc]
      | succ j ih =>
        rw [sum_range_succ, ih]
        simp only [sums, sum_range_succ, map_sub, map_mul, pow_succ, AlgEquiv.mul_apply]
        ring
    have kernel (x : L) (h : φ x = 0) : x = 0 ∨ x = v := by
      simpa [nonzero, inv_mul_eq_iff_eq_mul₀] using fixed (v⁻¹ * x) (sub_eq_zero.1 h).symm
    have remainder : sums (k + 1) = 0 := vanishes v mem
    have quotient := ih (V := V.map φ) (c := fun i => sums (i + 1))
      (by have := finrank_le_of_two_to_one φ v kernel V; omega) <| by
        rintro _ ⟨x, hx, rfl⟩
        simpa only [division, remainder, zero_mul, add_zero] using vanishes x hx
    have all : ∀ j ≤ k + 1, sums j = 0
      | 0, _ => rfl
      | j + 1, le => (Nat.le_of_succ_le_succ le).lt_or_eq.elim (quotient j) (· ▸ remainder)
    intro i hi
    have step : sums (i + 1) = sums i + c i * (τ ^ i) v := sum_range_succ ..
    rw [all i hi.le, all _ hi, zero_add] at step
    exact (mul_eq_zero.1 step.symm).resolve_right ((map_ne_zero_iff _ (τ ^ i).injective).2 nonzero)

/-! ## The space of sequences -/

/-- The sequence of the conjugates of `x`. -/
def conjugates (x : L) (j : ℤ) : L := (σ ^ j : L ≃ₐ[𝔽₂] L) x

theorem conjugates_add (x : L) (i j : ℤ) : conjugates x (i + j) = (σ ^ i : L ≃ₐ[𝔽₂] L) (conjugates x j) := by
  rw [conjugates, zpow_add]
  rfl

/-- The paper's `V ⊗ L`, as a space of sequences. -/
def extension (V : Submodule 𝔽₂ L) : Submodule L (ℤ → L) := .span L (Set.range fun v : V => conjugates v.val)

/-- Any values can be prescribed on a progression, because no linear relation holds there. -/
private theorem exists_values {V : Submodule 𝔽₂ L} (dim : k ≤ finrank 𝔽₂ V) {s : ℤ} (coprime : IsCoprime s n) (a : ℤ)
    (y : Fin k → L) : ∃ w ∈ extension V, ∀ i : Fin k, w (a + s * i.val) = y i := by
  have := Fintype.ofFinite V
  let values : Matrix (Fin k) V L := .of fun i v => conjugates v.val (a + s * i.val)
  obtain ⟨x, rfl⟩ := (values.exists_mulVec_eq_iff y).2 <| by
    intro c relation
    have zero := coeff_eq_zero_of_vanishes (eq_zero_or_one_of_fixed coprime)
      (dim.trans_eq ((σ ^ a : L ≃ₐ[𝔽₂] L).toLinearEquiv.finrank_map_eq V).symm)
      (c := fun i => if h : i < k then c ⟨i, h⟩ else 0) <| by
        rintro _ ⟨v, hv, rfl⟩
        rw [sum_range]
        refine Eq.trans (sum_congr rfl fun i _ => ?_) (congrFun relation ⟨v, hv⟩)
        rw [dite_eq_left i.2, ← zpow_natCast, ← zpow_mul]
        simp only [values, Matrix.of_apply, add_comm a, conjugates_add]
        rfl
    rw [show c = 0 from funext fun i => by simpa using zero i i.2, zero_dotProduct]
  exact ⟨_, (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x, rfl⟩, fun i => by
    simp [values, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]⟩

/-- **Lemma 3.6**, together with the two symmetries of the circle. -/
theorem isGabidulin_extension {V : Submodule 𝔽₂ L} (dim : k ≤ finrank 𝔽₂ V) : IsGabidulin n k (extension V) := by
  have := Fintype.ofFinite V
  have combination {w} : w ∈ extension V ↔ ∃ c : V → L, ∑ v, c v • conjugates v.val = w :=
    Submodule.mem_span_range_iff_exists_fun L
  refine ⟨fun w mem i j congruent => ?_, fun w mem t => ?_, fun s coprime a y => ?_⟩
  · obtain ⟨c, rfl⟩ := combination.1 mem
    simp only [Finset.sum_apply, Pi.smul_apply, conjugates, σ_zpow_eq congruent]
  · -- To rotate the zeros, conjugate the coefficients.
    obtain ⟨c, rfl⟩ := combination.1 mem
    refine ⟨_, combination.2 ⟨fun v => (σ ^ t : L ≃ₐ[𝔽₂] L).symm (c v), rfl⟩, fun j => ?_⟩
    rw [← map_eq_zero_iff _ (σ ^ t : L ≃ₐ[𝔽₂] L).injective]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, AlgEquiv.apply_symm_apply, add_comm j,
      conjugates_add]
  · obtain ⟨w, mem, values⟩ := exists_values dim coprime a fun i => y (a + s * i.val)
    exact ⟨w, mem, fun i hi => values ⟨i, hi⟩⟩

end AndGates.Monomial
