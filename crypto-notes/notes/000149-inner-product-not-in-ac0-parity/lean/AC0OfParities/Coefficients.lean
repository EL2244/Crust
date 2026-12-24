import AC0OfParities.Basic

/-!
# The coefficients

The proofs are given once, in the generality of Section 7, over the ring `𝓡 = ℤ[ϖ]` with `ϖ = 2 ^ (1 / D)`. On a first reading
take `D = 1`, so that `ϖ = 2` and `𝓡 = ℤ`. A *lattice* (Mathlib's `Submodule.IsLattice`) is a finitely generated
`𝓡`-module of functions that spans all functions over `ℝ`.

Both counting arguments end by observing that reduction modulo `ϖ` cannot raise a rank. We use this in the form of Nakayama's
lemma, which needs no basis: a space that contains a lattice modulo `ϖ` contains the lattice.
-/

namespace AC0OfParities

open Submodule

variable {D : ℕ} {Ω : Type}

theorem ϖ_pos : 0 < ϖ D := Real.rpow_pos_of_pos two_pos _

theorem ϖ_ne_zero : ϖ D ≠ 0 := ϖ_pos.ne'

theorem ϖ_pow [NeZero D] : ϖ D ^ D = 2 := Real.rpow_inv_natCast_pow zero_le_two (NeZero.ne D)

theorem ϖ_mem : ϖ D ∈ 𝓡 D := Subring.subset_closure rfl

theorem ϖ_pow_mem (n : ℕ) : ϖ D ^ n ∈ 𝓡 D := pow_mem ϖ_mem n

theorem ϖ_zpow_mem {n : ℤ} (hn : 0 ≤ n) : ϖ D ^ n ∈ 𝓡 D := by
  lift n to ℕ using hn
  exact zpow_natCast (ϖ D) n ▸ ϖ_pow_mem n

theorem smul_mem_of_mem {M : Submodule (𝓡 D) (Ω → ℝ)} {r : ℝ} {x : Ω → ℝ} (hr : r ∈ 𝓡 D) (hx : x ∈ M) : r • x ∈ M :=
  M.smul_mem ⟨r, hr⟩ hx

/-- The indicators of the points span all functions. -/
theorem eq_top_of_indicators [Fintype Ω] [DecidableEq Ω] {W : Submodule ℝ (Ω → ℝ)}
    (h : ∀ a, (fun z => if z = a then 1 else 0) ∈ W) : W = ⊤ :=
  (eq_top_iff_forall_basis_mem (Pi.basisFun ℝ Ω)).2 fun a => by simpa only [Pi.basisFun_apply, ← Pi.single_apply] using h a

theorem isLattice_span {s : Set (Ω → ℝ)} (finite : s.Finite) (spans : span ℝ s = ⊤) : (span (𝓡 D) s).IsLattice ℝ :=
  ⟨fg_span finite, (span_span_of_tower ..).trans spans⟩

variable [NeZero D]

/-- `ϖ` has no inverse in `𝓡`. Otherwise `1/2` would be an algebraic integer. -/
theorem one_add_ϖ_mul_ne_zero {r : ℝ} (hr : r ∈ 𝓡 D) : 1 + ϖ D * r ≠ 0 := by
  intro zero
  have root : IsIntegral ℤ (ϖ D) := .of_pow (NeZero.pos D) (by simpa [ϖ_pow] using isIntegral_algebraMap (A := ℝ) (x := (2 : ℤ)))
  have all : 𝓡 D ≤ (integralClosure ℤ ℝ).toSubring := Subring.closure_le.2 (Set.singleton_subset_iff.2 root)
  have half : IsIntegral ℤ (algebraMap ℚ ℝ 2⁻¹) := by
    have : IsIntegral ℤ ((-r) ^ D) := all (pow_mem (neg_mem hr) D)
    simpa [eq_inv_of_mul_eq_one_right (by linarith : ϖ D * -r = 1), ϖ_pow] using this
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (B := ℝ)).1 half)
  simpa using congrArg Rat.den hn

/-- **Nakayama's lemma.** A real subspace that contains each generator of a lattice, up to `ϖ` times the lattice, is the whole
space. -/
theorem nakayama {s : Set (Ω → ℝ)} (lattice : (span (𝓡 D) s).IsLattice ℝ) {W : Submodule ℝ (Ω → ℝ)}
    (h : ∀ x ∈ s, ∃ y ∈ span (𝓡 D) s, x + ϖ D • y ∈ W) : W = ⊤ := by
  let p : 𝓡 D := ⟨ϖ D, ϖ_mem⟩
  have modulo : span (𝓡 D) s ≤ W.restrictScalars (𝓡 D) ⊔ Ideal.span {p} • span (𝓡 D) s := span_le.2 fun x hx => by
    obtain ⟨y, hy, mem⟩ := h x hx
    exact add_sub_cancel_right x (p • y) ▸ sub_mem_sup mem (smul_mem_smul (Ideal.mem_span_singleton_self p) hy)
  obtain ⟨r, congruent, le⟩ := exists_sub_one_mem_and_smul_le_of_fg_of_le_sup lattice.fg le_rfl modulo
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 congruent
  obtain rfl : r = 1 + p * a := eq_add_of_sub_eq' ha
  rw [eq_top_iff, ← lattice.span_eq_top, span_le]
  exact fun x hx => (W.smul_mem_iff (one_add_ϖ_mul_ne_zero a.2)).1 (le (smul_mem_pointwise_smul x _ _ hx))

end AC0OfParities
