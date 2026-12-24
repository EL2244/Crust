import Proof.Basic
import Proof.Weil.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # The constants exist on every curve, and their rule determines them -/
namespace HashToGroup.Proof
open Polynomial (X)
open scoped Classical

variable (C : Curve)

theorem b_ne_zero : (C.b : C.F) ≠ 0 := by simpa [g] using g_ne_zero (C := C) 0

/-- The cubic as a polynomial. -/
noncomputable def cubic : Polynomial C.F := X ^ 3 - 3 * X + .C (C.b : C.F)

theorem eval_cubic (x : C.F) : (cubic C).eval x = g C x := by
  simp only [cubic, g, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]
  ring

theorem irreducible_cubic : Irreducible (cubic C) :=
  have : (cubic C).natDegree = 3 := by unfold cubic; compute_degree!
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [this])
    fun x h => g_ne_zero x (eval_cubic C x ▸ h)

section Roots
variable {K : Type*} [Field K] {b α β : K}

/-- Two distinct roots give the third. -/
theorem cubic_factor (hα : α ^ 3 - 3 * α + b = 0) (hβ : β ^ 3 - 3 * β + b = 0) (h : α ≠ β) (x : K) :
    x ^ 3 - 3 * x + b = (x - α) * (x - β) * (x - (-α - β)) := by
  have e : α ^ 2 + α * β + β ^ 2 = 3 := mul_left_cancel₀ (sub_ne_zero.2 h) (by linear_combination hα - hβ)
  linear_combination hα + (x - α) * e

theorem cubic_disc (hα : α ^ 3 - 3 * α + b = 0) (hβ : β ^ 3 - 3 * β + b = 0) (h : α ≠ β) :
    ((α - β) * (β - (-α - β)) * (-α - β - α)) ^ 2 = 27 * (4 - b ^ 2) := by
  have e : α ^ 2 + α * β + β ^ 2 = 3 := mul_left_cancel₀ (sub_ne_zero.2 h) (by linear_combination hα - hβ)
  grind

end Roots

/-- Frobenius permutes the three roots cyclically, so it fixes the root of the discriminant. -/
theorem isSquare_disc_div : IsSquare ((4 - (C.b : C.F) ^ 2) / 3) := by
  let K := AlgebraicClosure C.F
  let φ := algebraMap C.F K
  let f := frobenius K C.p
  have fix : ∀ z : K, f z = z → ∃ x, φ x = z := fun z h => Weil.mem_range_of_pow h
  have fb : f (φ C.b) = φ C.b := by simp
  have step : ∀ z : K, z ^ 3 - 3 * z + φ C.b = 0 → f z ^ 3 - 3 * f z + φ C.b = 0 ∧ z ≠ f z := by
    intro z h
    refine ⟨by simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero, fb] using congrArg f h,
      fun e => ?_⟩
    obtain ⟨x, rfl⟩ := fix z e.symm
    refine g_ne_zero x (φ.injective ?_)
    simp only [g, map_add, map_mul, map_pow, map_neg, map_ofNat, map_zero]
    linear_combination h
  obtain ⟨α, hα⟩ : ∃ α : K, α ^ 3 - 3 * α + φ C.b = 0 := by
    obtain ⟨α, h⟩ := IsAlgClosed.exists_aeval_eq_zero K (cubic C) (irreducible_cubic C).degree_pos.ne'
    exact ⟨α, by simpa [cubic, map_ofNat] using h⟩
  obtain ⟨hβ, h1⟩ := step α hα
  obtain ⟨hγ, h2⟩ := step _ hβ
  have e : f (f α) = -α - f α := by
    rw [cubic_factor hα hβ h1, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hγ
    rcases hγ with (e | e) | e
    · refine absurd ?_ (step (-α - f α) (by rw [cubic_factor hα hβ h1, sub_self, mul_zero])).2
      rw [map_sub, map_neg, e]; ring
    · exact absurd e.symm h2
    · exact e
  obtain ⟨d, hd⟩ := fix ((α - f α) * (f α - (-α - f α)) * (-α - f α - α)) (by
    simp only [map_mul, map_sub, map_neg, e]; ring)
  have h3 := C.three_ne_zero'
  have : d ^ 2 = 27 * (4 - (C.b : C.F) ^ 2) := φ.injective (by
    rw [map_pow, hd, cubic_disc hα hβ h1]; simp only [map_mul, map_sub, map_pow, map_ofNat])
  refine ⟨d / (3 * 3), ?_⟩
  field_simp
  linear_combination -this

variable {C}

/-- The principal root of a square is a square. -/
theorem isSquare_root_of_isSquare {a : C.F} (h : IsSquare a) : IsSquare (root a) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨root r, mul_pow ..⟩

namespace Consts

/-- The constants by the rule of the specification. -/
def byRule (C : Curve) : Consts C where
  eta := root ((4 - (C.b : C.F) ^ 2) / 3)
  x0 := ((C.b : C.F) - root ((4 - (C.b : C.F) ^ 2) / 3)) / 2
  eta_sq := by rw [root_sq_of_isSquare (isSquare_disc_div C), mul_div_cancel₀ _ C.three_ne_zero']
  eta_isSquare := isSquare_root_of_isSquare (isSquare_disc_div C)
  x0_eq := by rw [mul_div_cancel₀ _ C.two_ne_zero', sub_add_cancel]

/-- There are no others. -/
theorem eq_byRule (k : Consts C) : k = byRule C := by
  suffices ∀ k k' : Consts C, k = k' from this _ _
  intro k k'
  have e : k.eta = k'.eta := by
    have : k.eta ^ 2 = k'.eta ^ 2 := mul_left_cancel₀ C.three_ne_zero' (k.eta_sq.trans k'.eta_sq.symm)
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 this).resolve_right fun e => ?_
    exact (isSquare_neg_iff k'.eta_ne_zero).1 (e ▸ k.eta_isSquare) k'.eta_isSquare
  have e0 : k.x0 = k'.x0 :=
    mul_left_cancel₀ C.two_ne_zero' (by linear_combination k.x0_eq - k'.x0_eq - e)
  cases k; cases k'; cases e; cases e0; rfl

variable (k : Consts C) {K : Type*} [Field K] [Algebra C.F K]

/-- The Moebius map x ↦ x1 - eta^2 / (x - x0) of the projective line over an extension field; none is the
point at infinity. In the coordinate W = (x - x0) / eta it is W ↦ 1 - 1 / W. -/
noncomputable def mu : Option K → Option K
  | none => some (algebraMap C.F K k.x1)
  | some x => if x = algebraMap C.F K k.x0 then none
      else some (algebraMap C.F K k.x1 - algebraMap C.F K k.eta ^ 2 / (x - algebraMap C.F K k.x0))

/-- The Moebius map has order three. -/
theorem mu_order : (∀ x : Option K, k.mu (k.mu (k.mu x)) = x) ∧ (k.mu : Option K → _) ≠ id := by
  have he : algebraMap C.F K k.eta ≠ 0 := (map_ne_zero _).2 k.eta_ne_zero
  refine ⟨?_, fun e => nomatch congrFun e none⟩
  have h1 : algebraMap C.F K k.x1 = algebraMap C.F K k.x0 + algebraMap C.F K k.eta := map_add ..
  have m1 : k.mu (some (algebraMap C.F K k.x1)) = some (algebraMap C.F K k.x0) := by
    rw [mu, h1, if_neg (by simpa using k.eta_ne_zero), add_sub_cancel_left, sq, mul_div_cancel_right₀ _ he, add_sub_cancel_right]
  have m0 : k.mu (some (algebraMap C.F K k.x0)) = none := if_pos rfl
  rintro (_ | x)
  · rw [mu, m1, m0]
  by_cases h : x = algebraMap C.F K k.x0
  · rw [h, m0, mu, m1]
  by_cases h' : x = algebraMap C.F K k.x1
  · rw [h', m1, m0, mu]
  rw [h1] at h'
  simp only [mu, h1]
  generalize algebraMap C.F K k.x0 = a at *
  generalize algebraMap C.F K k.eta = e at *
  obtain ⟨w, rfl⟩ : ∃ w, x = a + e * w := ⟨(x - a) / e, by field_simp; ring⟩
  have w0 : w ≠ 0 := fun e => h (by simp [e])
  have w1 : w - 1 ≠ 0 := fun e => h' (by rw [sub_eq_zero.1 e, mul_one])
  have e1 : a + e - e ^ 2 / (a + e * w - a) = a + e * ((w - 1) / w) := by
    rw [add_sub_cancel_left]; field_simp; ring
  have e2 : a + e - e ^ 2 / (a + e * ((w - 1) / w) - a) = a + e * (-1 / (w - 1)) := by
    rw [add_sub_cancel_left]; field_simp; ring
  have e3 : a + e - e ^ 2 / (a + e * (-1 / (w - 1)) - a) = a + e * w := by
    rw [add_sub_cancel_left]; field_simp; ring
  rw [if_neg h]; simp only
  rw [e1, if_neg (by simp [he, w0, w1])]; simp only
  rw [e2, if_neg (by simp [he, w1]), e3]

/-- It sends a root of the cubic to another root. -/
theorem mu_root {α : K} (h : α ^ 3 - 3 * α + algebraMap C.F K C.b = 0) :
    ∃ β, k.mu (some α) = some β ∧ β ^ 3 - 3 * β + algebraMap C.F K C.b = 0 ∧ α ≠ β := by
  have he : algebraMap C.F K k.eta ≠ 0 := (map_ne_zero _).2 k.eta_ne_zero
  have h3 : (3 : K) ≠ 0 := map_ofNat (algebraMap C.F K) 3 ▸ (map_ne_zero _).2 C.three_ne_zero'
  have hc := congrArg (algebraMap C.F K) k.conic
  have hb := congrArg (algebraMap C.F K) k.b_eq
  simp only [mu, x1, map_add, map_mul, map_pow, map_one, map_ofNat] at hc hb ⊢
  rw [hb] at h ⊢
  generalize algebraMap C.F K k.x0 = a at *
  generalize algebraMap C.F K k.eta = e at *
  obtain ⟨w, rfl⟩ : ∃ w, α = a + e * w := ⟨(α - a) / e, by field_simp; ring⟩
  have hw : e * (w ^ 3 - 3 * w + 1) + 3 * a * (w ^ 2 - w) = 0 :=
    mul_left_cancel₀ (pow_ne_zero 2 he) (by linear_combination h - (a - e + 3 * e * w) * hc)
  have w0 : w ≠ 0 := by rintro rfl; exact he (by linear_combination hw)
  obtain ⟨v, hv⟩ : ∃ v, v * w = 1 := ⟨w⁻¹, inv_mul_cancel₀ w0⟩
  have e1 : e ^ 2 / (a + e * w - a) = e * v := by
    rw [add_sub_cancel_left, eq_inv_of_mul_eq_one_left hv]; field_simp
  refine ⟨_, if_neg (by simp [he, w0]), ?_, fun q => ?_⟩
  · rw [e1]; grind
  · rw [e1] at q; grind

/-- It permutes the three roots of the cubic cyclically, in every field that holds one of them. -/
theorem mu_cycle {α : K} (h : (cubic C).aeval α = 0) :
    ∃ β γ, k.mu (some α) = some β ∧ k.mu (some β) = some γ ∧ k.mu (some γ) = some α ∧
      α ≠ β ∧ β ≠ γ ∧ γ ≠ α ∧ (cubic C).map (algebraMap C.F K) = (X - .C α) * (X - .C β) * (X - .C γ) := by
  replace h : α ^ 3 - 3 * α + algebraMap C.F K C.b = 0 := by
    simpa only [cubic, map_add, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X, Polynomial.aeval_C] using h
  obtain ⟨β, e1, hβ, n1⟩ := k.mu_root h
  obtain ⟨γ, e2, hγ, n2⟩ := k.mu_root hβ
  have e3 : k.mu (some γ) = some α := by rw [← e2, ← e1, k.mu_order.1]
  obtain ⟨δ, e4, -, n3⟩ := k.mu_root hγ
  cases e3.symm.trans e4
  refine ⟨β, γ, e1, e2, e3, n1, n2, n3, ?_⟩
  rw [cubic_factor h hβ n1, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hγ
  obtain rfl : γ = -α - β := hγ.resolve_left (not_or.2 ⟨n3, n2.symm⟩)
  have e : α ^ 2 + α * β + β ^ 2 = 3 := mul_left_cancel₀ (sub_ne_zero.2 n1) (by linear_combination h - hβ)
  have hC := congrArg (Polynomial.C (R := K)) h
  have eC := congrArg (Polynomial.C (R := K)) e
  simp only [cubic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, map_add, map_sub, map_mul, map_pow, map_neg,
    map_ofNat, map_zero] at hC eC ⊢
  linear_combination hC + (X - Polynomial.C α) * eC

end Consts

namespace ConstsFourth

/-- The constants of the fourth-root map by their rule. -/
def byRule (C : Curve) (hp : C.p % 16 = 15) : ConstsFourth C where
  toConsts := .byRule C
  B := C.b / 12
  Binv := (C.b / 12)⁻¹
  K := -432 / C.b ^ 2
  sqrt2 := root 2
  p_mod := hp
  B_eq := mul_div_cancel₀ _ C.twelve_ne_zero
  Binv_eq := mul_inv_cancel₀ (div_ne_zero (b_ne_zero C) C.twelve_ne_zero)
  K_eq := by rw [inv_div, div_pow]; ring
  sqrt2_sq := root_sq_of_isSquare ((ZMod.exists_sq_eq_two_iff (by omega)).2 (by omega))

/-- Their equations determine them up to the sign of the root of 2, which the rule takes to be a square. -/
theorem eq_byRule (k : ConstsFourth C) (h : IsSquare k.sqrt2) : k = byRule C k.p_mod := by
  have hB : k.B = C.b / 12 := by rw [← k.B_eq, mul_div_cancel_left₀ _ C.twelve_ne_zero]
  have hI : k.Binv = ((C.b : C.F) / 12)⁻¹ := hB ▸ eq_inv_of_mul_eq_one_right k.Binv_eq
  have hK : k.K = (byRule C k.p_mod).K := by rw [k.K_eq, (byRule C k.p_mod).K_eq, hI]; rfl
  have hs : k.sqrt2 = root 2 := by
    have h2 := (byRule C k.p_mod).sqrt2_sq
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (k.sqrt2_sq.trans h2.symm)).resolve_right fun e => ?_
    exact (isSquare_neg_iff (root_ne_zero C.two_ne_zero')).1 (e ▸ h)
      (isSquare_root_of_isSquare ⟨k.sqrt2, by rw [← sq, k.sqrt2_sq]⟩)
  have hc := k.toConsts.eq_byRule
  cases k; cases hB; cases hI; cases hK; cases hs; cases hc; rfl

end ConstsFourth
end HashToGroup.Proof
