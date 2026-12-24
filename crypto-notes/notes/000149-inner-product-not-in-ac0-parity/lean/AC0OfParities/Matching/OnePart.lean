import AC0OfParities.Matching.Switch

/-!
# The switch is extrapolation

This is Section 3.2, and Step 1 of the proof of Lemma 3.1. Choose a representative with `δ ≥ 0` from each pair `{τ, bar τ}`.
The switch `∂` extends a function from the side `f = 0` to a combination of the representatives, and returns its values on the
side `f = 1`. For `g ∈ Λ`, the *ambiguity* `f g - ∂ g` is a member of `Λ` that vanishes on the side `f = 0`. The lattice `M`
is just fine enough that every ambiguity lies in `c² M`, and therefore `∂` commutes with `Λ` modulo `c²`.

We never need a basis of `M`. In the basis `u` the switch has the closed form `∂ u_τ = ± f u_τ`, with `+` for the
representatives, and what is left over is exactly the span of the `u_τ` with `|δ τ| ≤ θ`. Here `θ` is the threshold for
having a partner, which is `2w` in Section 3.
-/

noncomputable section

namespace AC0OfParities

open Submodule Module Matrix

variable {Ω : Type} {D : ℕ} {f : Ω → ZMod 2} {g : Ω → ℝ}

theorem bit_mul_bit_mul (f : Ω → ZMod 2) (g : Ω → ℝ) : asBit f * (asBit f * g) = asBit f * g :=
  funext fun z => by obtain h | h := bit_cases (f z) <;> simp [asBit, h]

theorem one_sub_bit_mul_sign (f : Ω → ZMod 2) : (1 - asBit f) * asSign f = 1 - asBit f :=
  funext fun z => by obtain h | h := bit_cases (f z) <;> simp [asBit, asSign, h]

variable [Fintype Ω] [DecidableEq Ω]

theorem diagonal_mulVec (p g : Ω → ℝ) : diagonal p *ᵥ g = p * g := funext (mulVec_diagonal p g)

theorem Flips.diagonal_mul {T : Matrix Ω Ω ℝ} (h : Flips f T) (p : Ω → ℝ) : Flips f (diagonal p * T) := by
  rw [Flips, mul_assoc, h, mul_neg, J, (commute_diagonal p _).left_comm]

theorem Flips.mulVec_bit_mul {T : Matrix Ω Ω ℝ} (h : Flips f T) (g : Ω → ℝ) : T *ᵥ (asBit f * g) = (1 - asBit f) * T *ᵥ g := by
  simpa only [sub_mulVec, ← mulVec_mulVec, diagonal_mulVec, sub_mul, one_mul] using congrArg (· *ᵥ g) h.mul_bit

namespace AdaptedBasis

variable (b : AdaptedBasis D f)

/-! ## Operators that are diagonal in the basis -/

theorem ext_u {S T : Matrix Ω Ω ℝ} (h : ∀ τ, S *ᵥ b.u τ = T *ᵥ b.u τ) : S = T :=
  toLin'.injective (LinearMap.ext_on_range b.spans h)

/-- The vectors `u τ` span all functions, and there are just enough of them. -/
def toBasis : Basis Ω ℝ (Ω → ℝ) := basisOfTopLeSpanOfCardEqFinrank b.u b.spans.ge (by simp)

/-- The operator that multiplies `u τ` by `s τ`. -/
def scale (s : Ω → ℝ) : Matrix Ω Ω ℝ := (toLin b.toBasis b.toBasis (diagonal s)).toMatrix'

theorem scale_u (s : Ω → ℝ) (τ : Ω) : b.scale s *ᵥ b.u τ = s τ • b.u τ := by
  simpa [scale, toBasis, diagonal_apply] using toLin_self b.toBasis b.toBasis (diagonal s) τ

theorem rank_scale (s : Ω → ℝ) : (b.scale s).rank = (diagonal s).rank := by
  rw [rank_eq_finrank_range_toLin (diagonal s) b.toBasis b.toBasis, Matrix.rank, scale, ← toLin'_apply', toLin'_toMatrix']

theorem flips_scale {s : Ω → ℝ} (odd : ∀ τ, s (b.bar τ) = -s τ) : Flips f (b.scale s) := b.ext_u fun τ => by
  simp only [neg_mulVec, ← mulVec_mulVec, J, diagonal_mulVec, b.sign_mul, mulVec_smul, scale_u, odd]
  module

/-! ## Representatives -/

/-- This is `1` for a representative and `-1` for its mirror image, and `0` if `bar τ = τ`. A numbering breaks the ties. -/
def orientation (τ : Ω) : ℤ :=
  if b.δ τ = 0 then Int.sign ((Fintype.equivFin Ω τ).val - (Fintype.equivFin Ω (b.bar τ)).val) else (b.δ τ).sign

omit [DecidableEq Ω] in
theorem orientation_bar (τ : Ω) : b.orientation (b.bar τ) = -b.orientation τ := by
  simp only [orientation, b.δ_bar, b.bar_bar, neg_eq_zero]
  split_ifs <;> simp only [← Int.sign_neg, neg_sub]

omit [DecidableEq Ω] in
theorem orientation_cases (τ : Ω) :
    b.orientation τ = 1 ∨ b.orientation τ = -1 ∧ b.δ τ ≤ 0 ∨ b.orientation τ = 0 ∧ b.δ τ = 0 ∧ b.bar τ = τ := by
  rw [← (Fintype.equivFin Ω).injective.eq_iff (b := τ), Fin.ext_iff, orientation]
  split_ifs <;> simp only [Int.sign_eq_one_iff_pos, Int.sign_eq_neg_one_iff_neg, Int.sign_eq_zero_iff_zero] <;> omega

/-! ## Extrapolation and its ambiguity -/

/-- The switch `∂`. -/
def extrapolate : Matrix Ω Ω ℝ := diagonal (asBit f) * b.scale fun τ => b.orientation τ

theorem flips_orientation : Flips f (b.scale fun τ => b.orientation τ) := b.flips_scale fun τ => by simp [orientation_bar]

theorem extrapolate_apply (g : Ω → ℝ) : b.extrapolate *ᵥ g = asBit f * (b.scale fun τ => b.orientation τ) *ᵥ g := by
  rw [extrapolate, ← mulVec_mulVec, diagonal_mulVec]

theorem extrapolate_u (τ : Ω) : b.extrapolate *ᵥ b.u τ = (b.orientation τ : ℝ) • (asBit f * b.u τ) := by
  rw [extrapolate_apply, scale_u, mul_smul_comm]

/-- The switch looks only at the side `f = 0`. -/
theorem extrapolate_bit_mul (g : Ω → ℝ) : b.extrapolate *ᵥ (asBit f * g) = 0 := by
  rw [extrapolate_apply, b.flips_orientation.mulVec_bit_mul, sub_mul, one_mul, mul_sub, bit_mul_bit_mul, sub_self]

/-- The difference between the true values of a function on the side `f = 1` and the extrapolated ones. -/
def ambiguity : Matrix Ω Ω ℝ := diagonal (asBit f) - b.extrapolate

theorem ambiguity_apply (g : Ω → ℝ) : b.ambiguity *ᵥ g = asBit f * g - b.extrapolate *ᵥ g := by
  rw [ambiguity, sub_mulVec, diagonal_mulVec]

theorem bit_mul_ambiguity (g : Ω → ℝ) : asBit f * b.ambiguity *ᵥ g = b.ambiguity *ᵥ g := by
  simp only [ambiguity_apply, extrapolate_apply, mul_sub, bit_mul_bit_mul]

theorem ambiguity_u (τ : Ω) : b.ambiguity *ᵥ b.u τ = (1 - b.orientation τ : ℝ) • (asBit f * b.u τ) := by
  rw [ambiguity_apply, extrapolate_u, sub_smul, one_smul]

omit [DecidableEq Ω] in
theorem mulVec_mem {N : Submodule (𝓡 D) (Ω → ℝ)} {T : Matrix Ω Ω ℝ} (h : ∀ τ, T *ᵥ b.u τ ∈ N) (hg : g ∈ b.Λ) : T *ᵥ g ∈ N :=
  (span_le (p := N.comap (T.mulVecLin.restrictScalars (𝓡 D)))).2 (Set.range_subset_iff.2 h) hg

/-- The ambiguity of a member of `Λ` is a member of `Λ`. -/
theorem ambiguity_mem (hg : g ∈ b.Λ) : b.ambiguity *ᵥ g ∈ b.Λ := by
  refine b.mulVec_mem (N := span _ _) (fun τ => ?_) hg
  have split : asBit f * b.u τ = (2 : ℝ)⁻¹ • (b.u τ - ϖ D ^ (-b.δ τ) • b.u (b.bar τ)) := by
    rw [← b.sign_mul, asSign_eq, sub_mul, one_mul, smul_mul_assoc]
    module
  rw [ambiguity_u, split]
  obtain h | ⟨h, nonpos⟩ | ⟨-, zero, fixed⟩ := b.orientation_cases τ
  · simp [h]
  · rw [smul_smul, show (1 - b.orientation τ : ℝ) * 2⁻¹ = 1 by norm_num [h], one_smul]
    exact b.Λ.sub_mem (b.u_mem τ) (b.smul_mem (ϖ_zpow_mem (by omega)) (b.u_mem _))
  · simp [zero, fixed]

/-! ## The lattice -/

variable (c : ℝ)

/-- The lattice `M = Λ + f Λ + c⁻² (Λ ∩ 𝓔₁)`, where `𝓔₁` is the space of functions supported on `f = 1`. The ambiguities
generate `Λ ∩ 𝓔₁`. -/
def M : Submodule (𝓡 D) (Ω → ℝ) :=
  span (𝓡 D) (Set.range b.u ∪ Set.range (asBit f * b.u ·) ∪ Set.range fun τ => (c ^ 2)⁻¹ • b.ambiguity *ᵥ b.u τ)

theorem isLattice_M : (b.M c).IsLattice ℝ :=
  isLattice_span (Set.toFinite _) (top_le_iff.1 (b.spans.ge.trans (span_mono fun _ h => .inl (.inl h))))

theorem mem_M (hg : g ∈ b.Λ) : g ∈ b.M c := span_mono (s := Set.range b.u) (fun _ h => .inl (.inl h)) hg

theorem bit_mul_mem_M (hg : g ∈ b.Λ) : asBit f * g ∈ b.M c :=
  diagonal_mulVec _ g ▸ b.mulVec_mem (fun τ => subset_span (.inl (.inr ⟨τ, (diagonal_mulVec ..).symm⟩))) hg

theorem div_mem_M (hg : g ∈ b.Λ) (supported : asBit f * g = g) : (c ^ 2)⁻¹ • g ∈ b.M c := by
  have : ((c ^ 2)⁻¹ • b.ambiguity) *ᵥ g ∈ b.M c :=
    b.mulVec_mem (fun τ => subset_span (.inr ⟨τ, (smul_mulVec ..).symm⟩)) hg
  rwa [smul_mulVec, ambiguity_apply, ← supported, extrapolate_bit_mul, sub_zero, supported, supported] at this

/-- To show that an operator preserves `M`, try it on the three kinds of generators. -/
theorem mem_integralOn {T : Matrix Ω Ω ℝ} (first : ∀ τ, T *ᵥ b.u τ ∈ b.M c)
    (second : ∀ τ, T *ᵥ (asBit f * b.u τ) ∈ b.M c)
    (third : ∀ τ, (c ^ 2)⁻¹ • T *ᵥ (asBit f * b.ambiguity *ᵥ b.u τ) ∈ b.M c) : T ∈ integralOn (b.M c) := by
  refine mem_integralOn_span ?_
  rintro _ ((⟨τ, rfl⟩ | ⟨τ, rfl⟩) | ⟨τ, rfl⟩)
  exacts [first τ, second τ, by simpa only [M, mulVec_smul, bit_mul_ambiguity] using third τ]

theorem extrapolate_mem : b.extrapolate ∈ integralOn (b.M c) := by
  refine b.mem_integralOn c (fun τ => ?_) (by simp [extrapolate_bit_mul]) (by simp [extrapolate_bit_mul])
  rw [extrapolate_u]
  exact smul_mem_of_mem (intCast_mem _ _) (b.bit_mul_mem_M c (b.u_mem τ))

theorem bit_mem : diagonal (asBit f) ∈ integralOn (b.M c) := by
  refine b.mem_integralOn c (fun τ => ?_) (fun τ => ?_) fun τ => ?_ <;>
    simp only [diagonal_mulVec, bit_mul_bit_mul, bit_mul_ambiguity]
  exacts [b.bit_mul_mem_M c (b.u_mem τ), b.bit_mul_mem_M c (b.u_mem τ),
    b.div_mem_M c (b.ambiguity_mem (b.u_mem τ)) (b.bit_mul_ambiguity _)]

theorem diagonal_mem {p : Ω → ℝ} (hp : p ∈ b.Λ) : diagonal p ∈ integralOn (b.M c) := by
  refine b.mem_integralOn c (fun τ => ?_) (fun τ => ?_) fun τ => ?_ <;> rw [diagonal_mulVec]
  · exact b.mem_M c (b.Λ.mul_mem hp (b.u_mem τ))
  · exact mul_left_comm (asBit f) p _ ▸ b.bit_mul_mem_M c (b.Λ.mul_mem hp (b.u_mem τ))
  · rw [bit_mul_ambiguity]
    exact b.div_mem_M c (b.Λ.mul_mem hp (b.ambiguity_mem (b.u_mem τ))) (by rw [mul_left_comm, bit_mul_ambiguity])

/-- **Whether we multiply before extrapolating or after, the results differ only by ambiguities.** -/
theorem commutator_mem {p : Ω → ℝ} (hp : p ∈ b.Λ) :
    (c ^ 2)⁻¹ • (b.extrapolate * diagonal p - diagonal p * b.extrapolate) ∈ integralOn (b.M c) := by
  have apply (g) : (b.extrapolate * diagonal p - diagonal p * b.extrapolate) *ᵥ g =
      p * b.ambiguity *ᵥ g - b.ambiguity *ᵥ (p * g) := by
    simp only [sub_mulVec, ← mulVec_mulVec, diagonal_mulVec, ambiguity_apply]
    ring
  have vanishes (g) : (b.extrapolate * diagonal p - diagonal p * b.extrapolate) *ᵥ (asBit f * g) = 0 := by
    simp only [sub_mulVec, ← mulVec_mulVec, diagonal_mulVec, mul_left_comm p, extrapolate_bit_mul, mul_zero, sub_self]
  refine b.mem_integralOn c (fun τ => ?_) (by simp [smul_mulVec, vanishes]) (by simp [smul_mulVec, vanishes])
  rw [smul_mulVec, apply]
  exact b.div_mem_M c (b.Λ.sub_mem (b.Λ.mul_mem hp (b.ambiguity_mem (b.u_mem τ))) (b.ambiguity_mem (b.Λ.mul_mem hp (b.u_mem τ))))
    (by rw [mul_sub, mul_left_comm, bit_mul_ambiguity, bit_mul_ambiguity])

/-! ## The way back -/

variable (θ : ℕ)

/-- The orientation of the basis vectors that have a partner. -/
def partnered (τ : Ω) : ℤ := if |b.δ τ| ≤ θ then 0 else b.orientation τ

/-- The inverse of the switch on the partners. -/
def back : Matrix Ω Ω ℝ := diagonal (1 - asBit f) * b.scale fun τ => b.partnered θ τ

theorem flips_partnered : Flips f (b.scale fun τ => b.partnered θ τ) := b.flips_scale fun τ => by
  simp only [partnered, b.δ_bar, abs_neg, orientation_bar]
  split_ifs <;> simp

theorem back_u (τ : Ω) : b.back θ *ᵥ b.u τ = (b.partnered θ τ : ℝ) • ((1 - asBit f) * b.u τ) := by
  rw [back, ← mulVec_mulVec, diagonal_mulVec, scale_u, mul_smul_comm]

theorem back_bit_mul (g : Ω → ℝ) : b.back θ *ᵥ (asBit f * g) = b.back θ *ᵥ g := by
  simp only [back, ← mulVec_mulVec, diagonal_mulVec, (b.flips_partnered θ).mulVec_bit_mul, sub_mul, mul_sub, one_mul,
    bit_mul_bit_mul,
    sub_self, sub_zero]

/-- The way back preserves `M` because the walk of a partner ends far enough from zero to cancel `c²`. -/
theorem back_mem [NeZero D] {κ : ℕ} (far : 2 * κ + 1 ≤ θ + D) : b.back θ ∈ integralOn (b.M (ϖ D ^ (κ + 1))) := by
  have side (τ) : (1 - asBit f) * b.u τ ∈ b.M (ϖ D ^ (κ + 1)) := by
    rw [sub_mul, one_mul]
    exact sub_mem (b.mem_M _ (b.u_mem τ)) (b.bit_mul_mem_M _ (b.u_mem τ))
  have first (τ) : b.back θ *ᵥ b.u τ ∈ b.M (ϖ D ^ (κ + 1)) := b.back_u θ τ ▸ smul_mem_of_mem (intCast_mem _ _) (side τ)
  refine b.mem_integralOn _ first (by simpa only [back_bit_mul] using first) fun τ => ?_
  rw [back_bit_mul, ambiguity_u, mulVec_smul, back_bit_mul, back_u, partnered]
  split_ifs with near
  · simp
  obtain h | ⟨h, nonpos⟩ | ⟨h, -⟩ := b.orientation_cases τ
  · simp [h]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -b.δ τ = ((κ + 1) * 2 + n : ℕ) - D :=
      ⟨(D - b.δ τ - (κ + 1) * 2).toNat, by rw [abs_le] at near; omega⟩
    convert neg_mem (smul_mem_of_mem (ϖ_pow_mem n) (side (b.bar τ))) using 1
    conv_lhs => rw [← one_sub_bit_mul_sign, mul_assoc, b.sign_mul, hn, zpow_sub₀ ϖ_ne_zero]
    simp only [h, zpow_natCast, ϖ_pow, mul_smul_comm, smul_smul, ← neg_smul, pow_add _ _ n, pow_mul]
    have := ϖ_ne_zero (D := D)
    congr 1
    field_simp
    norm_num
  · simp [h]

/-- **The switch for one part.** Only the middle of the bell curve is left over. -/
def switch [NeZero D] [Nonempty Ω] {κ : ℕ} (far : 2 * κ + 1 ≤ θ + D) :
    Switch D (ϖ D ^ (κ + 1)) b.Λ f ((unif Ω).pr fun τ => |b.δ τ| ≤ θ) where
  M := b.M _
  isLattice := b.isLattice_M _
  d := b.extrapolate
  σ := b.back θ
  leftover := b.scale fun τ => if |b.δ τ| ≤ θ then 1 else 0
  d_mul_d := b.ext_u fun τ => by rw [← mulVec_mulVec, extrapolate_u, mulVec_smul, extrapolate_bit_mul, smul_zero, zero_mulVec]
  homotopy := b.ext_u fun τ => by
    have arrows : (b.orientation τ * b.partnered θ τ + if |b.δ τ| ≤ θ then 1 else 0 : ℝ) = 1 := by
      by_cases near : |b.δ τ| ≤ θ <;> obtain h | ⟨h, -⟩ | ⟨-, h, -⟩ := b.orientation_cases τ <;> simp [partnered, near, h]
    simp only [add_mulVec, ← mulVec_mulVec, one_mulVec, scale_u, back_u, extrapolate_u, mulVec_smul, back_bit_mul, sub_mul,
      one_mul, mulVec_sub, extrapolate_bit_mul]
    linear_combination (norm := module) arrows • b.u τ
  rank_leftover := by
    classical
    rw [rank_scale, rank_diagonal, Fintype.card_subtype, ← pr_unif]
    exact Law.pr_congr _ fun τ => by simp
  d_flips := b.flips_orientation.diagonal_mul _
  σ_flips := (b.flips_partnered θ).diagonal_mul _
  d_mem := b.extrapolate_mem _
  σ_mem := b.back_mem θ far
  bit_mem := b.bit_mem _
  nearly_commutes _ hp := ⟨b.diagonal_mem _ hp, b.commutator_mem _ hp⟩

end AdaptedBasis

end AC0OfParities
