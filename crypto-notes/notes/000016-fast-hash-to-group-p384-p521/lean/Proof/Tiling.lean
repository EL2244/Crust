import Proof.Basic

/-! # The map of order three cycles the roots of the cubic -/
namespace HashToGroup.Proof

variable {C : Curve}

namespace Consts
variable (k : Consts C)

variable {K : Type*} [Field K] (φ : C.F →+* K)

/-- The map x ↦ x1 - eta / W with W = (x - x0) / eta, over an extension field. -/
def turn (x : K) : K := φ k.x1 - φ k.eta ^ 2 / (x - φ k.x0)

theorem turn_turn_turn {x : K} (h0 : x ≠ φ k.x0) (h1 : x ≠ φ k.x1) : k.turn φ (k.turn φ (k.turn φ x)) = x := by
  have he : φ k.eta ≠ 0 := (map_ne_zero φ).2 k.eta_ne_zero
  simp only [turn, x1, map_add] at *
  obtain ⟨d, rfl⟩ : ∃ d, x = φ k.x0 + d := ⟨x - φ k.x0, by ring⟩
  have hd : d ≠ 0 := by simpa using h0
  have hd' : d - φ k.eta ≠ 0 := sub_ne_zero.2 (by simpa using h1)
  have e1 : φ k.x0 + φ k.eta - φ k.eta ^ 2 / (φ k.x0 + d - φ k.x0) - φ k.x0 = φ k.eta * (d - φ k.eta) / d := by
    rw [add_sub_cancel_left]; field_simp; ring
  have e2 : φ k.x0 + φ k.eta - φ k.eta ^ 2 / (φ k.eta * (d - φ k.eta) / d) - φ k.x0
      = -φ k.eta ^ 2 / (d - φ k.eta) := by field_simp; ring
  rw [e1, e2]; field_simp; ring

/-- A root of the cubic goes to another root. -/
theorem turn_root {x : K} (h : x ^ 3 - 3 * x + φ C.b = 0) :
    k.turn φ x ^ 3 - 3 * k.turn φ x + φ C.b = 0 ∧ k.turn φ x ≠ x := by
  have he : φ k.eta ≠ 0 := (map_ne_zero φ).2 k.eta_ne_zero
  have c := congrArg φ k.conic
  have hb := congrArg φ k.b_eq
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at c hb
  simp only [turn, x1, map_add]
  rw [hb] at h ⊢
  have h3 : (3 : K) ≠ 0 := map_ofNat φ 3 ▸ (map_ne_zero φ).2 C.three_ne_zero'
  have hb0 : 2 * φ k.x0 + φ k.eta ≠ 0 := hb ▸ (map_ne_zero φ).2 (by simpa [g] using g_ne_zero (C := C) 0)
  generalize φ k.x0 = a at *
  generalize φ k.eta = e at *
  obtain ⟨d, rfl⟩ : ∃ d, x = a + d := ⟨x - a, by ring⟩
  have hd : d ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 he (by linear_combination h - (a - e) * c)
  rw [add_sub_cancel_left]
  refine ⟨?_, fun q => ?_⟩
  · field_simp
    linear_combination -e ^ 3 * h + (d ^ 3 * (a + 2 * e) - 3 * e ^ 2 * d ^ 2 + 3 * e ^ 3 * d + e ^ 3 * (a - e)) * c
  · have q' : d ^ 2 - e * d + e ^ 2 = 0 := by field_simp at q; linear_combination -q
    have : 3 * e ^ 2 * (a + d) = 0 := by
      linear_combination -h + (d + e + 3 * a) * q' + (3 * d + a - e) * c
    have : a + d = 0 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero h3 (pow_ne_zero 2 he))
    rw [this] at h
    exact hb0 (by linear_combination h)

end Consts
end HashToGroup.Proof
