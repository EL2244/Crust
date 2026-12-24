import AC0OfParities.Coefficients

/-!
# Masking the errors

This is the short proof of Section 2, in the form of Section 2.4. A mask is a function in the kernel of multiplication by
`J - F`, where `J` is the sign of the hard function. The paper first shows that the kernel is small. Here we show, equivalently,
that the image is large.

The ring `Λ` has a basis on which `J` acts by powers of `ϖ`. Let `ϖ ^ κ * F` lie in `Λ`, and apply `J - F` to a basis vector that
`J` divides by more than `ϖ ^ κ`. After clearing the denominator, the term `F` vanishes modulo `ϖ` and the term `J` is a basis
vector. So each such vector adds one to the rank of multiplication by `J - F`, and that rank is the number of errors.
-/

noncomputable section

namespace AC0OfParities

open Submodule Module Matrix Finset

variable {Ω : Type} {D : ℕ} {f : Ω → ZMod 2}

/-- The function `f` with the values `1` and `-1`. For the hard function this is the paper's `J`. -/
def asSign (f : Ω → ZMod 2) : Ω → ℝ := fun z => bitSign (f z)

/-- The function `f` with the values `0` and `1`. -/
def asBit (f : Ω → ZMod 2) : Ω → ℝ := fun z => (f z).val

theorem asSign_eq (f : Ω → ZMod 2) : asSign f = 1 - (2 : ℝ) • asBit f := funext fun _ => bitSign_eq_one_sub _

/-- A basis `u` of a ring of functions, which the sign of `f` permutes up to powers of `ϖ`. It has as many members as there
are points, so we index it by the points. -/
structure AdaptedBasis (D : ℕ) (f : Ω → ZMod 2) where
  u : Ω → Ω → ℝ
  /-- The net number of halvings. -/
  δ : Ω → ℤ
  /-- The exchange of `+` and `-`. -/
  bar : Ω → Ω
  bar_bar : ∀ τ, bar (bar τ) = τ
  δ_bar : ∀ τ, δ (bar τ) = -δ τ
  /-- Equation (2.1). -/
  sign_mul : ∀ τ, asSign f * u τ = ϖ D ^ (-δ τ) • u (bar τ)
  spans : span ℝ (Set.range u) = ⊤
  one_mem : 1 ∈ span (𝓡 D) (Set.range u)
  mul_mem : ∀ σ τ, u σ * u τ ∈ span (𝓡 D) (Set.range u)

/-- A span is closed under multiplication if it contains the products of its generators. -/
theorem mul_mem_span {ι : Type} {u : ι → Ω → ℝ} (h : ∀ i j, u i * u j ∈ span (𝓡 D) (Set.range u)) {p q : Ω → ℝ}
    (hp : p ∈ span (𝓡 D) (Set.range u)) (hq : q ∈ span (𝓡 D) (Set.range u)) : p * q ∈ span (𝓡 D) (Set.range u) := by
  have product := mul_mem_mul hp hq
  rw [span_mul_span] at product
  exact span_le.2 (Set.mul_subset_iff.2 (by simpa using h)) product

/-- **The number of errors is a rank.** -/
theorem pr_eq_eq_one_sub_rank [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (F G : Ω → ℝ) :
    ((unif Ω).pr fun z => F z = G z) = 1 - (diagonal (G - F)).rank / Fintype.card Ω := by
  classical
  rw [rank_diagonal, Fintype.card_subtype, ← pr_unif, ← Law.pr_not]
  exact Law.pr_congr _ fun z => by simp [sub_eq_zero, eq_comm (a := F z)]

namespace AdaptedBasis

variable (b : AdaptedBasis D f)

/-- The ring that the basis spans over `𝓡`. For inner product and `D = 1`, its members are the functions with integer Fourier
coefficients. We need only one inclusion, `Granular.smul_mem`. -/
def Λ : Subalgebra (𝓡 D) (Ω → ℝ) := (span (𝓡 D) (Set.range b.u)).toSubalgebra b.one_mem fun _ _ => mul_mem_span b.mul_mem

theorem u_mem (τ : Ω) : b.u τ ∈ b.Λ := subset_span (R := 𝓡 D) ⟨τ, rfl⟩

theorem smul_mem {r : ℝ} {p : Ω → ℝ} (hr : r ∈ 𝓡 D) (hp : p ∈ b.Λ) : r • p ∈ b.Λ := smul_mem_of_mem hr hp

variable [NeZero D] [Fintype Ω] [DecidableEq Ω] {F : Ω → ℝ} {κ : ℕ}

/-- The multiples of `J - F` and the basis vectors `u (bar τ)` with `δ τ ≤ κ` span all functions. -/
theorem multiples_sup_span_eq_top (hF : ϖ D ^ κ • F ∈ b.Λ) :
    LinearMap.range (diagonal (asSign f - F)).mulVecLin ⊔ span ℝ (Set.range fun τ : {τ // b.δ τ ≤ κ} => b.u (b.bar τ)) = ⊤ := by
  refine nakayama (D := D) (isLattice_span (Set.finite_range _) b.spans) ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, b.bar τ = σ := ⟨_, b.bar_bar σ⟩
  obtain small | large := le_or_gt (b.δ τ) κ
  · exact ⟨0, zero_mem _, mem_sup_right (subset_span ⟨⟨τ, small⟩, by simp⟩)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b.δ τ = (κ + n + 1 : ℕ) := ⟨(b.δ τ - κ - 1).toNat, by omega⟩
  have hJ : b.u (b.bar τ) = ϖ D ^ (κ + n + 1) • (asSign f * b.u τ) := by
    rw [b.sign_mul, hn, _root_.zpow_neg, zpow_natCast, smul_inv_smul₀ (pow_ne_zero _ ϖ_ne_zero)]
  refine ⟨-(ϖ D ^ n • (ϖ D ^ κ • F * b.u τ)), b.Λ.neg_mem (b.smul_mem (ϖ_pow_mem n) (b.Λ.mul_mem hF (b.u_mem τ))),
    mem_sup_left ⟨ϖ D ^ (κ + n + 1) • b.u τ, funext fun z => ?_⟩⟩
  simp only [hJ, mulVecLin_apply, mulVec_diagonal, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
    smul_eq_mul]
  ring

/-- **Lemma 2.3 and inequality (7.1).** There is an error for every basis vector with `δ > κ`. -/
theorem pr_eq_sign_le [Nonempty Ω] (hF : ϖ D ^ κ • F ∈ b.Λ) :
    ((unif Ω).pr fun z => F z = asSign f z) ≤ (unif Ω).pr fun τ => b.δ τ ≤ κ := by
  classical
  have count : Fintype.card Ω ≤ (diagonal (asSign f - F)).rank + Fintype.card {τ // b.δ τ ≤ κ} := by
    rw [← finrank_fintype_fun_eq_card ℝ (η := Ω), ← finrank_top, ← b.multiples_sup_span_eq_top hF]
    exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left (finrank_range_le_card _) _)
  rw [pr_eq_eq_one_sub_rank F (asSign f), pr_unif, ← Fintype.card_subtype, sub_le_iff_le_add', ← add_div,
    one_le_div (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast count

end AdaptedBasis

end AC0OfParities
