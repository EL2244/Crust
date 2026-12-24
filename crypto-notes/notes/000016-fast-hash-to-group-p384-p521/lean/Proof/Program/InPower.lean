import Proof.Program.FourthRootField
import Proof.Program.InPowerField
import Spec.Distance
import Spec.Points
import Spec.InPower
/-! # The affine form of the fourth-root map, branch by branch -/
namespace HashToGroup
open Standards InPower
open HashToGroup.Program (numeral CNEG_sq)
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)}

theorem anisotropic (hp : p % 4 = 3) : Anisotropic (GF p) := fun a b h => by
  have key {a b : GF p} (h : a ^ 2 + b ^ 2 = 0) : b = 0 := by
    by_contra hb
    exact FiniteField.isSquare_neg_one_iff.1 ⟨a / b, by field_simp; linear_combination -h⟩ (by rwa [GF.card])
  exact ⟨key ((add_comm ..).trans h), key h⟩

theorem fermat {d : GF p} (hd : d ≠ 0) : d ^ (p - 1) = 1 := by
  simpa [GF.card] using FiniteField.pow_card_sub_one_eq_one d hd

theorem affine_of_ne {X Y Z : GF p} (hZ : Z ≠ 0) : affine (X, Y, Z) = some (X / Z, Y / Z) := if_neg hZ

/-- The identity for equal points and the sum otherwise: the abscissas decide. -/
theorem add_unless_eq {x₁ y₁ x₂ y₂ : GF p} (h₁ : E.OnCurve (some (x₁, y₁))) (h₂ : E.OnCurve (some (x₂, y₂))) :
    (if some (x₁, y₁) = some (x₂, y₂) then none else E.add (some (x₁, y₁)) (some (x₂, y₂))) =
      if x₁ = x₂ then none else some (chord x₁ y₁ x₂ y₂) := by
  by_cases hx : x₁ = x₂
  · subst hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h₁.trans h₂.symm) with e | e <;> simp [Weierstrass.add, e]
  · simp [Weierstrass.add, hx, chord]

namespace FourthRoot

/-- An eighth power under the root leaves it as it is, and yields the inverse of d. -/
theorem power (hp : p % 8 = 7) {s q d y ρ w : GF p} (hd : d ≠ 0) (hy : y = (d ^ 2) ^ 2 * s * (q * d ^ 2))
    (hρ : ρ = (y * (q * d ^ 2)) ^ ((p - 7) / 8)) (hw : w = ρ * y) :
    w = (s * q ^ 2) ^ ((p - 7) / 8) * s * q ∧ ρ * (q * d ^ 2) ^ 2 * w * d * s * d = w ^ 2 * q := by
  have f := fermat hd
  rw [show p - 1 = 8 * ((p - 7) / 8) + 6 by omega] at f
  refine ⟨?_, by rw [hw, hy]; ring⟩
  rw [hw, hρ, hy, ← mul_one (_ * s * q), ← f]; ring

variable [Admissible E] (hp : p % 16 = 15) {uv : GF p × GF p} {u v s z r κ : GF p} {sq flip : Bool}
  (st : Start E uv u v s)
include hp st

theorem almost_eq (hr : ROOT s (B E * q₀ E s) = (sq, z, r)) :
    (u * (1 - s) * ((s + 1) * n s) = 0 → ALMOST E uv = none) ∧
    ∀ {x₁ y₁ x₂ y₂}, u * (1 - s) * ((s + 1) * n s) ≠ 0 → affine (point₁ E u v z sq) = some (x₁, y₁) →
      affine (point₂ E s z (CNEG r (odd u)) sq) = some (x₂, y₂) →
      y₁ ^ 2 = g E x₁ ∧ ALMOST E uv = if x₁ = x₂ then none else some (chord x₁ y₁ x₂ y₂) := by
  have t := Claim.FourthRoot.total E hp uv
  have e : u * (s ^ 2 - 1) * (s ^ 2 + 14 * s + 1) = -(u * (1 - s) * ((s + 1) * n s)) := by unfold n; ring
  have a : ALMOST E uv = if u * (1 - s) * ((s + 1) * n s) = 0 ∨ affine (points E uv).1 = affine (points E uv).2 then none
      else E.add (affine (points E uv).1) (affine (points E uv).2) := by
    simp only [ALMOST, ← st.v_eq, ← st.u_eq, ← st.s_eq, numeral, e, neg_eq_zero]
    rw [st.u_eq]
  rw [st.points hr] at t a
  refine ⟨fun h => a.trans (if_pos (.inl h)), fun h e₁ e₂ => ?_⟩
  have c₁ := e₁ ▸ t.1.affine_eq ▸ (point E _).2
  have c₂ := e₂ ▸ t.2.1.affine_eq ▸ (point E _).2
  refine ⟨(Claim.onCurve_iff E ..).1 c₁, ?_⟩
  simp only [a, h, false_or, e₁, e₂, add_unless_eq c₁ c₂]

variable (C₁ : Factor E κ flip) {σ cX0 cX1 H W2 W3 MP MM IP IM G x N : GF p} (hσ : σ = CNEG 1 flip)
  (C : Constants E.b (B E) (K E) (ETA E) (X0 E) (X1 E) σ κ SQRT2 cX0 cX1 H W2 W3 MP MM (σ * IP) (-(σ * IM)))
  (hG : s = G * v * ETA E ^ 3) (hx : x = u ^ 2 + cX0) (hN : N = cX1 * u ^ 2 - H)
  (hz : z = CNEG (r ^ 2 * q₀ E s) flip)
include C₁ hσ C hG hz hx hN

theorem branch_p (hr : ROOT s (B E * q₀ E s) = (true, z, r * κ)) :
    (Dp W2 s x * Dm (K E) σ s (u ^ 2) N u = 0 → ALMOST E uv = none) ∧
    ∀ i, i * s * (Dp W2 s x * Dm (K E) σ s (u ^ 2) N u) = σ * z →
      ALMOST E uv = some (finish z (i * Dm (K E) σ s (u ^ 2) N u * IP * ((1 - z) * (hp0 W2 s x - z * hp1 s x)))
        (x * (2 * ((z + s) * (2 * (1 + z))))) (hp0 W2 s x + z * hp1 s x)
        (G * (2 * (1 + z)) * (2 * ((z + s) * (2 * (1 + z)))) * MP) (CNEG r (odd u) * q₀ E s * W3)) := by
  have R : Anisotropic (GF p) := anisotropic (by omega)
  have hs : s = z ^ 2 := (st.root_sq hp C₁ hr).symm
  have z0 : z ≠ 0 := fun e => st.ne.2 (by rw [hs, e]; ring)
  obtain ⟨none₁, sum⟩ := almost_eq hp st hr
  rw [cneg_mul, C₁.point₂_shared (by rw [CNEG_sq, hz])] at sum
  replace hz : z = σ * (CNEG r (odd u) ^ 2 * q (K E) s) := by rw [CNEG_sq, hz, hσ, ← cneg_mul, one_mul]; rfl
  have D : Dp W2 s x = (1 - s) * ((hp0 W2 s x + z * hp1 s x) * (hp0 W2 s x - z * hp1 s x)) := by
    unfold Dp; linear_combination -(1 - s) * hp1 s x ^ 2 * hs
  have main (h : u * (1 - s) * ((s + 1) * n s) ≠ 0) {j} (hj : j * (z * (1 + z)) = σ * IP) := by
    have S := scales_p C (x := x) hs hG hz st.ne.1 hj
    exact And.intro S (sum (x₁ := ETA E * x) (y₁ := z / v) h
      (by simp [point₁, CMOV, affine, st.ne.1, hx, C.hX0]; ring)
      (by simp only [CMOV, reduceCtorEq, if_true, if_false, one_pow, mul_one, add_zero, sub_zero]; exact affine_of_ne S.1))
  refine ⟨fun hd => by_contra fun ne => ?_, fun i hi => ?_⟩
  · have h := mt none₁ ne
    obtain ⟨⟨hu, h1⟩, h2⟩ := (mul_ne_zero_iff.1 h).imp_left mul_ne_zero_iff.1
    have : z * (1 + z) ≠ 0 := mul_ne_zero z0 fun e => h1 (by rw [hs]; linear_combination (1 - z) * e)
    obtain ⟨⟨-, j0, S⟩, hy, a⟩ := main h (div_mul_cancel₀ _ this)
    rw [mul_eq_zero_iff_right (Dm_other C R hs z0 hu h1 h2 (st.q_ne hp)), D, mul_eq_zero_iff_left h1,
      mul_eq_zero_iff_right (conj_p C R hs z0 hz hy)] at hd
    exact ne (a.trans (if_pos ((S.eq_iff j0).2 hd)))
  · obtain ⟨dp, dm⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul (hi ▸ mul_ne_zero C.ne.2.1 z0))
    obtain ⟨hu, h2⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul dm)
    rw [D] at dp
    obtain ⟨⟨-, j0, S⟩, -, a⟩ := main (mul_ne_zero (mul_ne_zero hu (left_ne_zero_of_mul dp)) h2) (inverse_p hs z0 hi)
    have := mt (S.eq_iff j0).1 (left_ne_zero_of_mul (right_ne_zero_of_mul dp))
    exact a.trans ((if_neg this).trans (congrArg some (S.finish this).symm))

theorem branch_m (hr : ROOT s (B E * q₀ E s) = (false, z, r * κ)) :
    (Dp W2 s x * Dm (K E) σ s (u ^ 2) N u = 0 → ALMOST E uv = none) ∧
    ∀ i, i * s * (Dp W2 s x * Dm (K E) σ s (u ^ 2) N u) = σ * z →
      let h0 := hm0 (K E) σ s (u ^ 2) N
      let h1 := (z - s * z) * hm1 σ s (u ^ 2) N
      let zp := 2 * (1 + 3 * s + (3 * z + s * z))
      let Q := 4 * ((z + (3 * (s * z - s) - s ^ 2)) * zp)
      ALMOST E uv = some (finish z (i * Dp W2 s x * IM * ((1 + 3 * s - (3 * z + s * z)) * (h0 - h1))) (N * Q) (h0 + h1)
        (G * zp * Q * MM) (CNEG r (odd u) * q₀ E s *
          ((1 - s) ^ 3 - 48 * s * (1 - s) - K E * s * (1 - s) + 4 * z * (3 * (1 - s) ^ 2 - 16 * s)) * u ^ 3)) := by
  have R : Anisotropic (GF p) := anisotropic (by omega)
  have hs : s = -z ^ 2 := by rw [st.root_sq hp C₁ hr]; simp
  have z0 : z ≠ 0 := fun e => st.ne.2 (by rw [hs, e]; ring)
  have h1 : 1 - s ≠ 0 := fun e => one_ne_zero (R 1 z (by linear_combination e + hs)).1
  obtain ⟨none₁, sum⟩ := almost_eq hp st hr
  rw [cneg_mul, C₁.point₂_shared (by rw [CNEG_sq, hz])] at sum
  replace hz : z = σ * (CNEG r (odd u) ^ 2 * q (K E) s) := by rw [CNEG_sq, hz, hσ, ← cneg_mul, one_mul]; rfl
  have D : Dm (K E) σ s (u ^ 2) N u = u * ((s + 1) * n s) * ((hm0 (K E) σ s (u ^ 2) N + (z - s * z) * hm1 σ s (u ^ 2) N) *
      (hm0 (K E) σ s (u ^ 2) N - (z - s * z) * hm1 σ s (u ^ 2) N)) := by
    unfold Dm; linear_combination u * ((s + 1) * n s) * ((1 - s) * hm1 σ s (u ^ 2) N) ^ 2 * hs
  have main (hu : u ≠ 0) (h2 : (s + 1) * n s ≠ 0) {j} (hj : j * (z * u * ((1 - z) * (1 - s + 4 * z))) = -(σ * IM)) := by
    have S := scales_m C hs hG hz st.ne.1 hj
    exact And.intro S (sum (x₁ := (X1 E * u ^ 2 - ETA E) / u ^ 2) (y₁ := z / (u ^ 3 * v))
      (mul_ne_zero (mul_ne_zero hu h1) h2)
      (by have := st.ne.1; simp [point₁, CMOV, affine, hu, this]; field_simp)
      (by simp only [CMOV, reduceCtorEq, if_true, if_false, one_pow, mul_one, add_zero, sub_zero]; exact affine_of_ne S.1))
  simp only [← hN] at main
  refine ⟨fun hd => by_contra fun ne => ?_, fun i hi => ?_⟩
  · obtain ⟨hu, h2⟩ := (mul_ne_zero_iff.1 (mt none₁ ne)).imp_left left_ne_zero_of_mul
    have : z * u * ((1 - z) * (1 - s + 4 * z)) ≠ 0 := mul_ne_zero (mul_ne_zero z0 hu) fun e =>
      h2 (by rw [hs] at e ⊢; unfold n; linear_combination (1 + z) * (1 + z ^ 2 - 4 * z) * e)
    obtain ⟨⟨-, j0, S⟩, hy, a⟩ := main hu h2 (div_mul_cancel₀ _ this)
    have := st.ne.1
    rw [mul_eq_zero_iff_left (Dp_other C R hs z0 h1 h2), D, mul_eq_zero_iff_left (mul_ne_zero hu h2), mul_eq_zero_iff_right
      (conj_m C R hs z0 hz hu h2 hy (by positivity) (div_mul_cancel₀ _ (pow_ne_zero 2 hu)) hN)] at hd
    exact ne (a.trans (if_pos ((S.eq_iff j0).2 hd)))
  · have dm := right_ne_zero_of_mul (right_ne_zero_of_mul (hi ▸ mul_ne_zero C.ne.2.1 z0))
    rw [D] at dm
    obtain ⟨hu, h2⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul dm)
    obtain ⟨⟨-, j0, S⟩, -, a⟩ := main hu h2 (inverse_m hs z0 hi)
    have := mt (S.eq_iff j0).1 (left_ne_zero_of_mul (right_ne_zero_of_mul dm))
    exact a.trans ((if_neg this).trans (congrArg some (S.finish this).symm))

end HashToGroup.FourthRoot
