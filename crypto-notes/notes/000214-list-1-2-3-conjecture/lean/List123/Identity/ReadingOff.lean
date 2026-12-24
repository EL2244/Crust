import List123.Identity.AllRoutes

/-!
# Reading off a basis from the identity (Section 5.6)

The paper discards the Laurent monomials that have a nonnegative exponent. We discard a little more, namely every function
that some nonzero differential operator kills. The left side of the identity is still kept, so some fraction on its right
side is kept too.
-/

open Finset MvPolynomial

namespace List123

variable {σ K E : Type*} [Field K]

variable (σ K) in
/-- The functions that satisfy a differential equation with constant coefficients. They take the place of the paper's `V`. -/
noncomputable def discarded : Submodule (DiffOp σ K) (RatFun σ K) := Submodule.torsion _ _

theorem mem_discarded {g : RatFun σ K} : g ∈ discarded σ K ↔ ∃ D : DiffOp σ K, D ≠ 0 ∧ D • g = 0 := by
  simp [discarded, Submodule.mem_torsion_iff]

theorem mem_discarded_of_smul {D : DiffOp σ K} {g : RatFun σ K} (hD : D ≠ 0) (h : D • g ∈ discarded σ K) :
    g ∈ discarded σ K :=
  let ⟨D', hD', h⟩ := mem_discarded.1 h
  mem_discarded.2 ⟨D' * D, mul_ne_zero hD' hD, by rwa [mul_smul]⟩

variable [Fintype σ] [Arrangement K σ E]

/-- If `D` kills `g`, then `D²` kills its product with a linear form. -/
theorem form_mul_mem_discarded (e : E) {g : RatFun σ K} (hg : g ∈ discarded σ K) : form e * g ∈ discarded σ K := by
  classical
  have commutator (D : DiffOp σ K) : ∃ D' : DiffOp σ K, ∀ g, D • (form e * g) = form e * D • g + D' • g := by
    induction D using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q hP hQ =>
      obtain ⟨⟨P', hP⟩, Q', hQ⟩ := hP, hQ
      exact ⟨P' + Q', fun g => by simp only [add_smul, hP, hQ]; ring⟩
    | mul_X P i hP =>
      obtain ⟨P', hP⟩ := hP
      refine ⟨P * C (f e ⬝ᵥ Pi.single i 1) + P' * X i, fun g => ?_⟩
      simp only [add_smul, mul_smul, ← linear_single, ξ_smul_mul, ξ_smul_form, smul_add, hP, C_smul, ← Algebra.smul_def]
      ring
  obtain ⟨D, hD, hg⟩ := mem_discarded.1 hg
  obtain ⟨D', hD'⟩ := commutator D
  exact mem_discarded.2
    ⟨D * D, mul_ne_zero hD hD, by rw [mul_smul, hD' g, hg, mul_zero, zero_add, smul_comm, hg, smul_zero]⟩

variable [Fintype E] [DecidableEq E] {B₀ B : Finset E} {w : E → ℤ} {j₀ : E}

/-- A Laurent monomial in the forms of `B` is discarded if one of its exponents is nonnegative. -/
theorem power_mem_discarded (hB : Independent B) {x : E} (hx : x ∈ B) {u : E → ℤ} (hu : ∀ e ∉ B, u e = 0) (h : 0 ≤ u x) :
    power u ∈ discarded σ K := by
  induction hn : (u x).toNat using Nat.strong_induction_on generalizing u with | _ n ih
  have hne : dual B x ≠ 0 := fun h => by simpa [h] using hB.apply_dual hx hx
  refine mem_discarded_of_smul (D := ξ (dual B x)) (linear_ne_zero hne) ?_
  rw [ξ_dual_smul_power hB hx hu, ← C_smul]
  obtain h | h := h.eq_or_lt
  · simp [← h]
  have hux : (u - ε x) x = u x - 1 := by simp [ε]
  exact Submodule.smul_mem _ _ <|
    ih _ (by omega) (fun e he => by simp [ε, hu e he, (ne_of_mem_of_not_mem hx he).symm]) (by omega) rfl

variable [CharZero K]

/-- The first assertion: the identity shows that some `f^w / f_B` is not discarded. -/
theorem exists_basis_kept (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) : ∃ B, IsBasis B ∧ frac w B ∉ discarded σ K := by
  by_contra! h
  obtain ⟨D, hD, P, identity⟩ := exists_identity hB₀ hw
  have : D • frac 0 B₀ ∈ discarded σ K := identity ▸ sum_mem fun r _ => Submodule.smul_mem _ _ (h _ r.2.isBasis)
  obtain ⟨D', hD', h⟩ := mem_discarded.1 this
  exact hB₀.smul_frac_ne_zero (mul_ne_zero hD' hD) (by rwa [mul_smul])

/-- The second assertion: the basis can be chosen without a given form `j₀`. -/
theorem exists_basis_kept_without (hB₀ : IsBasis B₀) (hw : CanExchange B₀ w) (hj₀ : j₀ ∉ B₀) (hwj₀ : w j₀ ≠ 0) :
    ∃ B, IsBasis B ∧ j₀ ∉ B ∧ frac w B ∉ discarded σ K := by
  by_contra! h
  obtain ⟨B, hB, kept⟩ := exists_basis_kept hB₀ hw
  have hj : j₀ ∈ B := by_contra fun hj => kept (h B hB hj)
  have hv := hB.independent.vanishes_dual hj
  have hone : f j₀ ⬝ᵥ dual B j₀ = 1 := by simpa using hB.independent.apply_dual hj hj
  have others (e) (he : e ≠ j₀) (hev : f e ⬝ᵥ dual B j₀ ≠ 0) := h _ (hB.exchange hj hev) (by simp [he.symm])
  -- Some variable can take the place of `j₀` in `B`, so `f^w / f_{B - j₀}` is discarded.
  obtain ⟨i, hi, hiv⟩ : ∃ i ∈ B₀, f i ⬝ᵥ dual B j₀ ≠ 0 := by
    simpa [Vanishes, hone] using mem_flat.1 (hB₀.mem_flat j₀) (dual B j₀)
  have short : frac w (B.erase j₀) ∈ discarded σ K :=
    frac_eq_insert w (mt (hv i) hiv) ▸ form_mul_mem_discarded i (others i (ne_of_mem_of_not_mem hi hj₀) hiv)
  -- So is its derivative, and so is every term of the derivative but that of `j₀`.
  have derivative : ∑ e, (w e * f e ⬝ᵥ dual B j₀ : K) • frac w (insert e (B.erase j₀)) ∈ discarded σ K := by
    convert Submodule.smul_mem _ (ξ (dual B j₀)) short using 1
    simp [ξ_smul_frac w hv, sum_mul, mul_assoc, dlog_mul_frac w hv, Algebra.smul_def]
  rw [← add_sum_erase _ _ (mem_univ j₀), Submodule.add_mem_iff_left, hone, insert_erase hj] at derivative
  · exact kept (by simpa [hwj₀] using Submodule.smul_of_tower_mem _ (w j₀ : K)⁻¹ derivative)
  refine sum_mem fun e he => ?_
  by_cases hev : f e ⬝ᵥ dual B j₀ = 0
  · simp [hev]
  · exact Submodule.smul_of_tower_mem _ _ (others e (ne_of_mem_erase he) hev)

end List123
