import DualDistance.Interpolation.Curve

/-!
# Steps in a group of matrices

The setting of Section 4.2. A step `x` enters the matrices in two ways, through a linear map `J` and through a map `J'`
that raises scalars to the power `r`. Along a *direction* `d`, the steps form a copy of the Hermitian curve.
-/

namespace DualDistance

/-- The maps `J` and `J'`, from a space `V` of positions to an algebra `𝔸` over `R`. -/
structure Steps (R : Type) (r : ℕ) (V 𝔸 : Type) [CommRing R] [AddCommGroup V] [Module R V] [Ring 𝔸] [Algebra R 𝔸] where
  J : V →+ 𝔸
  J' : V →+ 𝔸
  J_smul : ∀ (c : R) x, J (c • x) = c • J x
  J'_smul : ∀ (c : R) x, J' (c • x) = c ^ r • J' x
  J_mul_J : ∀ x y, J x * J y = 0
  J'_mul_J' : ∀ x y, J' x * J' y = 0

namespace Steps
variable {V 𝔸 : Type} {r : ℕ} [AddCommGroup V] [Ring 𝔸] {d : V}

section
variable {R : Type} [CommRing R] [Module R V] [Algebra R 𝔸] (S : Steps R r V 𝔸)

/-- A *direction* is a nonzero `d` with `J(d) J'(d) = 0`. -/
structure IsDirection (d : V) : Prop where
  ne_zero : d ≠ 0
  J_mul_J' : S.J d * S.J' d = 0

/-- The matrix `σ_d(t, w)`. -/
def σ (d : V) (t w : R) : 𝔸 := 1 + t • S.J d + t ^ r • S.J' d + w • (S.J' d * S.J d)

theorem J'_mul_J'_mul (x y : V) (A : 𝔸) : S.J' x * (S.J' y * A) = 0 := by rw [← mul_assoc, S.J'_mul_J', zero_mul]

/-- The matrices multiply by the group law of the curve. -/
theorem σ_mul_σ (hd : S.J d * S.J' d = 0) {t t' : R} (additive : (t + t') ^ r = t ^ r + t' ^ r) (w w' : R) :
    S.σ d t w * S.σ d t' w' = S.σ d (t + t') (w + w' + t ^ r * t') := by
  have hd' (A : 𝔸) : S.J d * (S.J' d * A) = 0 := by rw [← mul_assoc, hd, zero_mul]
  simp only [σ, additive, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, S.J_mul_J,
    S.J'_mul_J', S.J'_mul_J'_mul, hd, hd', mul_zero, smul_zero]
  module

end

variable {F : Type} [Field F] [Fintype F] [SquareField F r] [Module F V] [Algebra F 𝔸] (S : Steps F r V 𝔸)

/-- For a direction `d`, the map `σ_d` is a homomorphism from the curve to the invertible matrices. -/
def hom (hd : S.IsDirection d) : Curve F r →* 𝔸ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun p => S.σ d p.t p.w
      map_one' := by simp [σ, SquareField.zero_pow F]
      map_mul' := fun _ _ => (S.σ_mul_σ hd.J_mul_J' (SquareField.add_pow F _ _) _ _).symm }

@[simp] theorem val_hom (hd : S.IsDirection d) (p : Curve F r) : (S.hom hd p : 𝔸) = S.σ d p.t p.w := rfl

end Steps
end DualDistance
