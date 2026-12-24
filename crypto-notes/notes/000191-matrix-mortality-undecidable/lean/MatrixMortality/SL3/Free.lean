import MatrixMortality.SL3.Group
import Shared.Algebra.Groups.ReducedWords

/-!
# The wrappers and the shears generate a free group (Lemma 7.5)

The paper deduces this from the theorems of Sanov and Stallings. Here it is proved directly, by ping-pong on ℤ². Each
generator is the shear `(x, y) ↦ (x + 2y, y)` in coordinates of its own, and the cones `|y| < |x|` around the axes of
these shears do not meet.
-/

namespace MatrixMortality.SL3

open MatrixGroups

/-- The wrapper `γ_p = X Y^p X Y^{-p} X^{-1}`, where `X = R₁²` and `Y = R₂²`. -/
def γ (p : ℕ) : SL(2, ℤ) := R true 2 * R false 2 ^ p * R true 2 * (R false 2 ^ p)⁻¹ * (R true 2)⁻¹

/-- The matrices `R₁^K`, `R₂^K` and `γ₁, γ₂, …`. -/
def basis : Bool ⊕ ℕ → SL(2, ℤ)
  | .inl i => R i 400
  | .inr p => γ (p + 1)

/-- The coordinates in which a member of the basis is the shear `(x, y) ↦ (x + 2y, y)`. -/
def coords : Bool ⊕ ℕ → (Fin 2 → ℤ) → ℤ × ℤ
  | .inl true, v => (v 0, 200 * v 1)
  | .inl false, v => (v 1, 200 * v 0)
  | .inr p, v => (v 0 - 2 * v 1, v 1 - 2 * ((p + 1) * (v 0 - 2 * v 1)))

variable {i i' : Bool ⊕ ℕ} {v : Fin 2 → ℤ}

theorem coords_smul (i : Bool ⊕ ℕ) (ε : Bool) (v : Fin 2 → ℤ) :
    coords i (cond ε (basis i) (basis i)⁻¹ • v) = ((coords i v).1 + 2 * sign ε * (coords i v).2, (coords i v).2) := by
  rcases i with (_ | _) | p <;> cases ε <;> ext <;>
    simp only [cond, basis, γ, mul_inv_rev, mul_smul, R_pow, R_inv] <;> simp [coords, R_smul] <;> ring

/-- A vector that is near the axis of one shear is far from the axes of the others. -/
theorem far_of_near (ne : i ≠ i') (near : |(coords i v).2| < |(coords i v).1|) :
    |(coords i' v).1| < |(coords i' v).2| := by
  have grows (k : ℤ) (pos : 0 < k) (x : ℤ) : 0 < x ∧ x ≤ k * x ∨ x = 0 ∧ k * x = 0 ∨ x < 0 ∧ k * x ≤ x := by
    rcases lt_trichotomy 0 x with h | h | h
    · exact .inl ⟨h, le_mul_of_one_le_left h.le pos⟩
    · simp [← h]
    · exact .inr (.inr ⟨h, by simpa using le_mul_of_one_le_left (neg_nonneg.2 h.le) pos⟩)
  simp only [abs_eq_max_neg] at near ⊢
  rcases i with i | p <;> rcases i' with i' | p'
  · cases i <;> cases i' <;> simp only [coords] at near ⊢ <;> first | contradiction | omega
  · have := grows (p' + 1) (by omega) (v 0 - 2 * v 1)
    cases i <;> simp only [coords] at near ⊢ <;> omega
  · have := grows (p + 1) (by omega) (v 0 - 2 * v 1)
    cases i' <;> simp only [coords] at near ⊢ <;> omega
  · simp only [coords] at near ⊢
    rcases Nat.lt_or_gt_of_ne (mt (congrArg Sum.inr) ne) with lt | lt
    · have := grows ((p' + 1) - (p + 1)) (by omega) (v 0 - 2 * v 1)
      rw [sub_mul] at this
      omega
    · have := grows ((p + 1) - (p' + 1)) (by omega) (v 0 - 2 * v 1)
      rw [sub_mul] at this
      omega

/-- The region of a letter `(i, ε)`: the vectors with `ε x / y > 1` in the coordinates of `i`. -/
def region (a : (Bool ⊕ ℕ) × Bool) : Set (Fin 2 → ℤ) :=
  coords a.1 ⁻¹' {z | 0 < z.2 ∧ z.2 < sign a.2 * z.1 ∨ z.2 < 0 ∧ sign a.2 * z.1 < z.2}

/-- A letter sends into its region every vector that is there already or is far from its axis. -/
theorem smul_mem_region {ε : Bool} (h : v ∈ region (i, ε) ∨ |(coords i v).1| < |(coords i v).2|) :
    cond ε (basis i) (basis i)⁻¹ • v ∈ region (i, ε) := by
  simp only [region, Set.mem_preimage, Set.mem_ofPred_eq, coords_smul, abs_eq_max_neg] at h ⊢
  cases ε <;> simp only [sign] at h ⊢ <;> omega

theorem near_of_mem_region {ε : Bool} (h : v ∈ region (i, ε)) : |(coords i v).2| < |(coords i v).1| := by
  simp only [region, Set.mem_preimage, Set.mem_ofPred_eq, abs_eq_max_neg] at h ⊢
  cases ε <;> simp only [sign] at h <;> omega

/-- **Lemma 7.5.** The matrices `R₁^K`, `R₂^K` and `γ₁, γ₂, …` form a basis of a free group. -/
theorem basis_free : Function.Injective (FreeGroup.lift basis) := by
  have far (i) : |(coords i ![2, 1]).1| < |(coords i ![2, 1]).2| := by rcases i with (_ | _) | p <;> simp [coords]
  refine FreeGroup.injective_lift_of_pingPong basis region ![2, 1]
    (fun a h => (far a.1).not_gt (near_of_mem_region h)) (fun a => smul_mem_region (.inr (far a.1))) ?_
  rintro ⟨i, ε⟩ ⟨i', ε'⟩ (reduced : i = i' → ε = ε') v h
  by_cases same : i = i'
  · exact smul_mem_region (.inl (same ▸ reduced same ▸ h))
  · exact smul_mem_region (.inr (far_of_near (Ne.symm same) (near_of_mem_region h)))

end MatrixMortality.SL3
