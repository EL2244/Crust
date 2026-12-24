import ThresholdCircuits.Tower.Defs

/-!
# The angle between two actions of a large field

Let the field with 64 elements act on a finite set in two ways. If the actions generate a Heisenberg group, then the two
averaging operators nearly commute: the cosine of the angle between their images is at most `1/8`. The large field saves
us the paper's argument on overlapping intervals.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset
open scoped BigOperators

variable {F Γ : Type} [Field F] {X Y Z : F → Γ → Γ} {f g : Γ → ℝ}

/-- An action of the additive group of `F`. -/
structure IsAction (X : F → Γ → Γ) : Prop where
  zero : ∀ v, X 0 v = v
  add : ∀ a b v, X a (X b v) = X (a + b) v

/-- The two actions commute. -/
def Commutes (X Y : F → Γ → Γ) : Prop := ∀ a b, Function.Commute (X a) (Y b)

/-- The commutator of `X a` and `Y b` is central, and depends only on `a * b`. -/
def Heisenberg (X Y : F → Γ → Γ) : Prop :=
  ∃ Z, IsAction Z ∧ Commutes Z X ∧ Commutes Z Y ∧ ∀ a b v, Y b (X a v) = X a (Z (a * b) (Y b v))

/-- The function is constant on the orbits of `X`. -/
def Invariant (X : F → Γ → Γ) (f : Γ → ℝ) : Prop := ∀ a v, f (X a v) = f v

omit [Field F] in
theorem Commutes.symm (h : Commutes X Y) : Commutes Y X := fun a b => (h b a).symm

omit [Field F] in
theorem Invariant.sub (hf : Invariant X f) (hg : Invariant X g) : Invariant X (f - g) := fun a v => by
  simp only [Pi.sub_apply, hf a v, hg a v]

variable [Fintype F]

/-- The mean over an orbit. -/
def average (X : F → Γ → Γ) : (Γ → ℝ) →ₗ[ℝ] Γ → ℝ where
  toFun f v := 𝔼 a, f (X a v)
  map_add' _ _ := funext fun _ => expect_add_distrib ..
  map_smul' _ _ := funext fun _ => (mul_expect ..).symm

omit [Field F] in
theorem average_apply (X : F → Γ → Γ) (f : Γ → ℝ) (v : Γ) : average X f v = 𝔼 a, f (X a v) := rfl

theorem IsAction.invariant (hX : IsAction X) (f : Γ → ℝ) : Invariant X (average X f) := fun b v =>
  Fintype.expect_equiv (.addRight b) _ _ fun a => congrArg f (hX.add a b v)

omit [Field F] in
theorem Invariant.average (hf : Invariant X f) (h : Commutes Z X) : Invariant X (average Z f) := fun b v => by
  simp only [average_apply, h _ b v, hf b]

theorem Invariant.average_eq (hf : Invariant X f) : Tower.average X f = f := by
  funext v
  simp [average_apply, hf _ v]

variable [Fintype Γ]

theorem dot_self_nonneg (u : Γ → ℝ) : 0 ≤ u ⬝ᵥ u := dotProduct_self_star_nonneg u

/-- Averaging is the orthogonal projection onto the invariant functions. -/
theorem IsAction.average_dot (hX : IsAction X) (f : Γ → ℝ) (hg : Invariant X g) : average X f ⬝ᵥ g = f ⬝ᵥ g := by
  have (a : F) : ∑ v, f (X a v) * g v = ∑ v, f v * g v :=
    Fintype.sum_equiv ⟨X a, X (-a), fun v => by simp [hX.add, hX.zero], fun v => by simp [hX.add, hX.zero]⟩ _ _
      fun v => by simp [hg a v]
  simp only [dotProduct, average_apply, expect_mul, ← expect_sum_comm, this, Fintype.expect_const]

/-- If two actions commute, the deviations from the two averages make an angle of at most 90 degrees. -/
theorem Commutes.dot_nonneg (h : Commutes X Y) (hX : IsAction X) (hY : IsAction Y) (f : Γ → ℝ) :
    0 ≤ (f - average X f) ⬝ᵥ (f - average Y f) := by
  have h₁ := hX.average_dot f ((hX.invariant f).sub ((hX.invariant f).average h.symm))
  have h₂ := hY.average_dot (f - average X f) (hY.invariant (f - average X f))
  have h₃ := dot_self_nonneg (f - average X f - average Y (f - average X f))
  rw [map_sub] at h₂ h₃
  generalize average Y (average X f) = r at *
  generalize average X f = a at *
  generalize average Y f = b at *
  simp only [sub_dotProduct, dotProduct_sub] at *
  linarith [dotProduct_comm f a, dotProduct_comm f b, dotProduct_comm f r, dotProduct_comm a b, dotProduct_comm a r]

variable (hF : Fintype.card F = 64)
include hF

/-- Apart from a function that is invariant under both actions, averaging over `Y` shrinks an `X`-invariant function by
a factor 8. -/
theorem Heisenberg.exists_common (h : Heisenberg X Y) (hX : IsAction X) (hY : IsAction Y) (hf : Invariant X f) :
    ∃ r, Invariant X r ∧ Invariant Y r ∧ 64 * (average Y (f - r) ⬝ᵥ average Y (f - r)) ≤ (f - r) ⬝ᵥ (f - r) := by
  classical
  obtain ⟨Z, hZ, hZX, hZY, relation⟩ := h
  have key {u : Γ → ℝ} (hu : Invariant X u) :
      average X (average Y u) = average Y (average Z u) + (1 / 64 : ℝ) • (u - average Z u) := by
    funext v
    have inner (b : F) : 𝔼 a, u (Y b (X a v)) = average Z u (Y b v) + if b = 0 then u v - average Z u v else 0 := by
      simp only [relation, hu _]
      split_ifs with hb
      · simp [hb, hZ.zero, hY.zero]
      · rw [add_zero]
        exact Fintype.expect_equiv (.mulRight₀ b hb) _ _ fun _ => rfl
    calc average X (average Y u) v = 𝔼 b, 𝔼 a, u (Y b (X a v)) := expect_comm ..
      _ = _ := by simp [inner, expect_add_distrib, average_apply Y, hF, NNRat.smul_def]
  have rX : Invariant X (average Y (average Z f)) := fun a v => by
    have := hX.invariant (average Y f) a v
    simpa [key hf, hf a v, hf.average hZX a v] using this
  have rY := hY.invariant (average Z f)
  refine ⟨_, rX, rY, ?_⟩
  have zero : average Y (average Z (f - average Y (average Z f))) = 0 := by
    rw [map_sub, map_sub, ((hZ.invariant f).average hZY.symm).average_eq, rY.average_eq, sub_self]
  have hu := hf.sub rX
  generalize f - average Y (average Z f) = u at zero hu
  have h₁ := hY.average_dot u (hY.invariant u)
  have h₂ := hX.average_dot (average Y u) hu
  have h₃ := hZ.average_dot u (hZ.invariant u)
  have h₄ := dot_self_nonneg (average Z u)
  rw [key hu, zero, zero_add, smul_dotProduct, sub_dotProduct, smul_eq_mul] at h₂
  linarith [dotProduct_comm u (average Y u), dotProduct_comm u (average Z u)]

/-- If they generate a Heisenberg group, the cosine of the angle between the deviations is at least `-1/7`. -/
theorem Heisenberg.dot_ge (h : Heisenberg X Y) (hX : IsAction X) (hY : IsAction Y) (f : Γ → ℝ) :
    0 ≤ 14 * ((f - average X f) ⬝ᵥ (f - average Y f)) +
      (f - average X f) ⬝ᵥ (f - average X f) + (f - average Y f) ⬝ᵥ (f - average Y f) := by
  obtain ⟨r, rX, rY, small⟩ := h.exists_common hF hX hY (hX.invariant f)
  have h₁ := hX.average_dot f ((hX.invariant f).sub rX)
  have h₂ := hY.average_dot f ((hY.invariant f).sub rY)
  have h₃ := hY.average_dot (average X f - r) ((hY.invariant f).sub rY)
  generalize average Y (average X f - r) = c at *
  generalize average X f = a at *
  generalize average Y f = b at *
  suffices 0 ≤ 14 * ((f - a) ⬝ᵥ (f - b)) + (f - a) ⬝ᵥ (f - a) + (f - b) ⬝ᵥ (f - b) +
      14 * (a ⬝ᵥ (a - r) - f ⬝ᵥ (a - r)) + 14 * (b ⬝ᵥ (b - r) - f ⬝ᵥ (b - r)) +
      14 * ((a - r) ⬝ᵥ (b - r) - c ⬝ᵥ (b - r)) + 7 / 8 * (64 * (c ⬝ᵥ c) - (a - r) ⬝ᵥ (a - r)) by linarith
  simp only [dotProduct, Pi.sub_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_nonneg fun v _ => by
    linarith [sq_nonneg (8 * c v - (b v - r v)), sq_nonneg (8 * (f v - a v) - 7 * (b v - r v)),
      sq_nonneg (8 * (f v - b v) - 7 * (a v - r v))]

end ThresholdCircuits.Tower
