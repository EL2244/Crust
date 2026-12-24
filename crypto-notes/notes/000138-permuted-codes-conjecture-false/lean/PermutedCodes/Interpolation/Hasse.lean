import Shared.Algebra.MvPolynomial.Multiplicity
import Shared.Algebra.MvPolynomial.Dimension
import Shared.Algebra.Polynomial.Taylor
import Shared.LinearAlgebra.Subspaces

/-!
# Polynomials with multiplicities (Section 6.2)

Vanishing to order `m` at a point is a list of linear conditions on a polynomial, one for each Hasse derivative of order
below `m`. Every test computes the space of solutions of such conditions, and then looks at its common zeros.
-/

noncomputable section

namespace PermutedCodes

open Finset Module MvPolynomial

variable {K : Type} [Field K] {T τ m j : ℕ} {Ψ : MvPolynomial (Fin T) K} {a : Fin T → K} {β : Fin T → ℕ}

variable (K T) in
/-- The polynomials of degree at most `τ` in `T` variables. -/
abbrev polys (τ : ℕ) : Submodule K (MvPolynomial (Fin T) K) := restrictTotalDegree (Fin T) K τ

variable (K T) in
/-- The homogeneous polynomials of degree `τ`. -/
abbrev forms (τ : ℕ) : Submodule K (MvPolynomial (Fin T) K) := homogeneousSubmodule (Fin T) K τ

/-- The exponent vectors of degree at most `τ`. -/
def exponents (T τ : ℕ) : Finset (Fin T → ℕ) := (monomialsUpToDegree (Fin T) τ).map Finsupp.equivFunOnFinite.toEmbedding

@[simp] theorem mem_exponents : β ∈ exponents T τ ↔ ∑ t, β t ≤ τ := by
  simp [exponents, mem_map_equiv, mem_monomialsUpToDegree]

theorem card_exponents (T τ : ℕ) : #(exponents T τ) = (T + τ).choose T := by
  rw [exponents, card_map, card_monomialsUpToDegree, Fintype.card_fin, Nat.choose_symm_add]

theorem finrank_polys : finrank K (polys K T τ) = (T + τ).choose T := by
  rw [finrank_restrictTotalDegree, Fintype.card_fin, Nat.choose_symm_add]

theorem finrank_forms (hT : 0 < T) : (T + τ) * finrank K (forms K T τ) = (T + τ).choose T * T := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
  rw [finrank_homogeneousSubmodule, Fintype.card_fin, Nat.succ_add, Nat.succ_sub_one, ← Nat.choose_symm_add]
  exact Nat.add_one_mul_choose_eq _ _

/-- The Hasse derivative `Ψ⁽ᵝ⁾(a)`, the coefficient of `Z ^ β` in `Ψ(a + Z)`. -/
def hasse (β : Fin T → ℕ) (a : Fin T → K) : MvPolynomial (Fin T) K →ₗ[K] K where
  toFun Ψ := (taylor a Ψ).coeff (Finsupp.equivFunOnFinite.symm β)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem hasse_apply : hasse β a Ψ = (taylor a Ψ).coeff (Finsupp.equivFunOnFinite.symm β) := rfl

theorem hasse_eq_sum : hasse β a Ψ = ∑ s ∈ Ψ.support, Ψ.coeff s * ∏ t, a t ^ (s t - β t) * (s t).choose (β t) := by
  simp [hasse_apply, coeff_taylor, Polynomial.coeff_X_add_C_pow]

theorem hasse_taylor (a b : Fin T → K) : hasse β a (taylor b Ψ) = hasse β (a + b) Ψ := by
  simp only [hasse_apply, taylor_taylor]

theorem hasse_eq_zero_of_lt (hΨ : Ψ ∈ polys K T τ) (h : τ < ∑ t, β t) : hasse β a Ψ = 0 := by
  by_contra ne
  have := sum_le_totalDegree (MvPolynomial.mem_support_iff.2 ne)
  have := (mem_restrictTotalDegree ..).1 hΨ
  simp_all
  omega

theorem vanishesToOrder_iff : Ψ.VanishesToOrder a m ↔ ∀ β, ∑ t, β t < m → hasse β a Ψ = 0 := by
  rw [VanishesToOrder, Finsupp.equivFunOnFinite.symm.surjective.forall]
  refine forall_congr' fun β => ?_
  rw [MvPolynomial.mem_support_iff, Finsupp.sum_id_eq_sum, ← not_imp_not, not_le, not_not]
  rfl

/-- A polynomial change of variables does not lower multiplicities. -/
theorem vanishesToOrder_bind₁ {q : Fin T → MvPolynomial (Fin T) K} (h : Ψ.VanishesToOrder (fun t => eval a (q t)) m) :
    (bind₁ q Ψ).VanishesToOrder a m := by
  have recenter : bind₁ q Ψ = bind₁ (fun t => q t - C (eval a (q t))) (taylor (fun t => eval a (q t)) Ψ) := by
    simp [MvPolynomial.taylor, bind₁_bind₁]
  have power (t k) : VanishesToOrder ((q t - C (eval a (q t))) ^ k) a k := by
    induction k with
    | zero => exact vanishesToOrder_zero _ _
    | succ k ih => exact pow_succ (q t - _) k ▸ ih.mul (vanishesToOrder_one_iff.2 (by simp))
  rw [recenter, bind₁, aeval_def, eval₂_eq']
  exact .sum fun s hs => .mul_left (.mono (.prod fun t _ => power t (s t)) (Finsupp.sum_id_eq_sum s ▸ h s hs)) _

/-! ## Spaces cut out by conditions -/

/-- The polynomials with `Ψ⁽ᵝ⁾(a) = 0` for all the pairs `(β, a)` in `E`. -/
def solutions (E : Finset ((Fin T → ℕ) × (Fin T → K))) : Submodule K (MvPolynomial (Fin T) K) :=
  LinearMap.ker (LinearMap.pi fun c : E => hasse c.1.1 c.1.2)

theorem mem_solutions {E : Finset ((Fin T → ℕ) × (Fin T → K))} : Ψ ∈ solutions E ↔ ∀ c ∈ E, hasse c.1 c.2 Ψ = 0 := by
  simp [solutions, _root_.funext_iff]

/-- Each condition costs at most one dimension. -/
theorem finrank_le_inf_solutions (W : Submodule K (MvPolynomial (Fin T) K)) [FiniteDimensional K W]
    (E : Finset ((Fin T → ℕ) × (Fin T → K))) : finrank K W ≤ finrank K ↥(W ⊓ solutions E) + #E := by
  rw [← W.finrank_map_add_finrank_inf_ker (LinearMap.pi fun c : E => hasse c.1.1 c.1.2), add_comm]
  exact Nat.add_le_add_left ((Submodule.finrank_le _).trans (by simp)) _

theorem solutions_union [DecidableEq K] (E E' : Finset ((Fin T → ℕ) × (Fin T → K))) :
    solutions (E ∪ E') = solutions E ⊓ solutions E' :=
  Submodule.ext fun Ψ => by simp only [Submodule.mem_inf, mem_solutions, mem_union, or_imp, forall_and]

/-- The polynomials that vanish to order `m` at all the points of `S`. -/
def vanishing (m : ℕ) (S : Finset (Fin T → K)) : Submodule K (MvPolynomial (Fin T) K) :=
  solutions ({β ∈ exponents T m | ∑ t, β t < m} ×ˢ S)

theorem mem_vanishing {S : Finset (Fin T → K)} : Ψ ∈ vanishing m S ↔ ∀ a ∈ S, Ψ.VanishesToOrder a m := by
  simp only [vanishing, mem_solutions, vanishesToOrder_iff, Prod.forall, mem_product, mem_filter, mem_exponents]
  exact ⟨fun h a ha β hβ => h β a ⟨⟨hβ.le, hβ⟩, ha⟩, fun h β a hc => h a hc.2 β hc.1.2⟩

theorem finrank_le_inf_vanishing (W : Submodule K (MvPolynomial (Fin T) K)) [FiniteDimensional K W] (m : ℕ)
    (S : Finset (Fin T → K)) : finrank K W ≤ finrank K ↥(W ⊓ vanishing m S) + (T + (m - 1)).choose T * #S := by
  refine (finrank_le_inf_solutions W _).trans (Nat.add_le_add_left ?_ _)
  rw [card_product, ← card_exponents]
  exact Nat.mul_le_mul_right _ (card_le_card fun β hβ => mem_exponents.2 (Nat.le_sub_one_of_lt (mem_filter.1 hβ).2))

/-- Being homogeneous is a condition of the same kind. -/
theorem forms_eq : forms K T τ = polys K T τ ⊓ vanishing τ {0} := Submodule.ext fun Ψ => by
  simp only [Submodule.mem_inf, mem_vanishing, mem_singleton, forall_eq, VanishesToOrder, MvPolynomial.taylor_zero,
    mem_homogeneousSubmodule, mem_restrictTotalDegree]
  exact ⟨fun h => ⟨h.totalDegree_le, fun s hs => (isHomogeneous_iff.1 h s hs).ge⟩,
    fun h => isHomogeneous_iff.2 fun s hs => ((le_totalDegree hs).trans h.1).antisymm (h.2 s hs)⟩

/-- `Z_j(V)`: the points at which all of `V` vanishes to order `j`. -/
def commonZeros (j : ℕ) (V : Submodule K (MvPolynomial (Fin T) K)) : Set (Fin T → K) :=
  {a | ∀ Ψ ∈ V, Ψ.VanishesToOrder a j}

end PermutedCodes
