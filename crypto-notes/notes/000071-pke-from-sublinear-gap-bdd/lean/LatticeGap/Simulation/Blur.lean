import LatticeGap.Gaussian.Floor
/-!
# Blurring by multiples of `q / 2 ^ h` (equation 11.2)

A blurred Gaussian absorbs any shift by a multiple of `1 / 2 ^ (h + 1)`, up to the residue of that shift modulo `q` and
one bit: an odd multiple leaves behind a shift by half a step. This is how a parity gets into the noise.
-/
noncomputable section
namespace LatticeGap
open Complexity

/-- The law of `⌊c + z + ζ⌋` modulo `q`, where `z` has width `w` and `ζ` is a random multiple of `q / 2 ^ h`. -/
def blur (q h : ℕ) (c w : ℝ) : Law (ZMod q) :=
  (unif (ZMod (2 ^ h))).bind fun i => floorGaussian q (c + q * i.val / 2 ^ h) w

variable {q : ℕ} {w : ℝ}

/-- A random half step makes the blur twice as fine. -/
theorem bind_blur_half (h : ℕ) (σ : F2) :
    ((unif F2).bind fun χ => blur q h (q * (χ * σ).val / 2 ^ (h + 1)) w) = blur q (h + σ.val) 0 w := by
  obtain rfl | rfl : σ = 0 ∨ σ = 1 := by revert σ; decide
  · simp
  let join (x : F2 × ZMod (2 ^ h)) : ZMod (2 ^ (h + 1)) := (x.1.val + 2 * x.2.val : ℕ)
  have val (x) : (join x).val = x.1.val + 2 * x.2.val :=
    ZMod.val_cast_of_lt (by have := x.1.val_lt; have := x.2.val_lt; omega)
  have bijective : Function.Bijective join := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y eq => ?_, by simp [pow_succ']⟩
    have := (val x).symm.trans ((congrArg _ eq).trans (val y))
    have := x.1.val_lt
    have := y.1.val_lt
    exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ (by omega))
  change _ = (unif (ZMod (2 ^ (h + 1)))).bind fun i => floorGaussian q (0 + q * i.val / 2 ^ (h + 1)) w
  rw [← law_bijective bijective, law_bind, ← unif_prod_unif]
  refine Law.ext' fun φ => ?_
  simp only [blur, Law.ex_bind, Law.ex_prod, val, mul_one]
  refine Law.ex_congr _ fun χ => Law.ex_congr _ fun i => congrArg (fun c => (floorGaussian q c w).ex φ) ?_
  push_cast
  ring

variable [Fact q.Prime]

theorem two_ne_zero_of_ne_two (odd : q ≠ 2) : (2 : ZMod q) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])

variable (hw : 0 ≤ w)
include hw

theorem blur_add_int (h : ℕ) (c : ℝ) (b : ℤ) :
    blur q h (c + b) w = (blur q h c w).map fun r : ZMod q => r + (b : ZMod q) := by
  simp only [blur, add_right_comm c b, floorGaussian_add_int _ b hw]
  rfl

theorem blur_add_step (h : ℕ) (c : ℝ) (a : ℤ) : blur q h (c + q * a / 2 ^ h) w = blur q h c w := by
  conv_rhs => rw [blur, ← law_add_left (a : ZMod (2 ^ h)), law_bind]
  refine Law.bind_congr _ fun i => ?_
  obtain ⟨m, hm⟩ : ((2 ^ h : ℕ) : ℤ) ∣ a + i.val - ((a : ZMod (2 ^ h)) + i).val :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
  have carry : (a + i.val - ((a : ZMod (2 ^ h)) + i).val : ℝ) = 2 ^ h * m := by exact_mod_cast hm
  have eq : c + q * a / 2 ^ h + q * i.val / 2 ^ h = c + q * ((a : ZMod (2 ^ h)) + i).val / 2 ^ h + (q * m : ℤ) := by
    push_cast
    field_simp
    linear_combination q * carry
  rw [eq, floorGaussian_add_int _ _ hw]
  simp

theorem blur_add_dyadic (odd : q ≠ 2) (h : ℕ) (c : ℝ) (l : ℤ) : blur q h (c + l / 2 ^ (h + 1)) w =
    (blur q h (c + q * (l : F2).val / 2 ^ (h + 1)) w).map fun r : ZMod q => r + (l : ZMod q) / 2 ^ (h + 1) := by
  obtain ⟨a, b, split⟩ : ∃ a b : ℤ, l = q * ((l : F2).val + 2 * a) + 2 ^ (h + 1) * b := by
    obtain ⟨r, hr⟩ := (Fact.out : q.Prime).odd_of_ne_two odd
    have hq : (q : ℤ) = 2 * r + 1 := by exact_mod_cast hr
    obtain ⟨a, b, bezout⟩ : IsCoprime (q : ℤ) (2 ^ h) := .pow_right ⟨1, -r, by rw [hq]; ring⟩
    obtain ⟨m, hm⟩ : ((2 : ℕ) : ℤ) ∣ l - (l : F2).val := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
    generalize ((l : F2).val : ℤ) = j at hm
    push_cast at hm
    exact ⟨a * (m - r * j), b * (m - r * j), by linear_combination hm - j * hq - 2 * (m - r * j) * bezout⟩
  generalize (l : F2).val = j at split
  have residue : (l : ZMod q) / 2 ^ (h + 1) = b := by simp [split, two_ne_zero_of_ne_two odd]
  rw [residue, ← blur_add_step hw h (c + q * j / 2 ^ (h + 1)) a, ← blur_add_int hw, split]
  congr 1
  push_cast
  field_simp
  ring

end LatticeGap
