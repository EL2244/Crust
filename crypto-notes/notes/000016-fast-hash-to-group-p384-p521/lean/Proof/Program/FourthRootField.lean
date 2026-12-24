import Proof.Program.Stands
/-! # The fourth-root map in the pieces that the programs compute -/
namespace HashToGroup
open Standards HashToGroup.Code
open HashToGroup.Program (numeral cmov_ne CNEG_sq represents_iff)
open Rfc9380 (CMOV)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)}

theorem cneg_mul (a b : GF p) (c : Bool) : CNEG (a * b) c = CNEG a c * b := by cases c <;> simp [CNEG, CMOV]

/-- A multiple of a triple. -/
def times (c : GF p) (T : Triple p) : Triple p := (c * T.1, c * T.2.1, c * T.2.2)

theorem Code.Stands.times {c : GF p} {T P} (h : Stands T P) (hc : c ≠ 0) : Stands (times c T) P := by
  obtain ⟨X, Y, Z⟩ := T
  obtain _ | ⟨x, y⟩ := P
  · exact ⟨mul_eq_zero_of_right _ h.1, mul_ne_zero hc h.2.1, mul_eq_zero_of_right _ h.2.2⟩
  · exact ⟨by rw [h.1, mul_left_comm], by rw [h.2.1, mul_left_comm], mul_ne_zero hc h.2.2⟩

theorem Represents.stands [Admissible E] {T P} (h : Represents E T P) : Stands T (affine T) :=
  h.affine_eq ▸ represents_iff.1 h

namespace FourthRoot

theorem ADD_times (c d : GF p) (P Q : Triple p) : ADD E (times c P) (times d Q) = times (c ^ 2 * d ^ 2) (ADD E P Q) := by
  simp only [ADD, times, Prod.mk.injEq, numeral]
  refine ⟨?_, ?_, ?_⟩ <;> ring

section
variable (E)

/-- The q of line 3 without its factor B. -/
def q₀ (s : GF p) : GF p := ((1 - s) ^ 2 + 16 * s) ^ 3 + K E * s * (1 - s) * (1 - s) ^ 3

/-- Line 5. -/
def point₁ (u v z : GF p) (sq : Bool) : Triple p :=
  (CMOV (X1 E * u ^ 2 - ETA E) (X0 E + ETA E * u ^ 2) sq * CMOV u 1 sq * v, z, CMOV u 1 sq ^ 3 * v)

/-- Lines 6 and 7. -/
def point₂ (s z r : GF p) (sq : Bool) : Triple p :=
  let m := CMOV (1 - s + 4 * z) 1 sq
  let k := CMOV (K E * s * (1 - s)) 0 sq
  let e := CMOV (SQRT2 * (1 - z)) (1 + z) sq * m
  ((((1 - s) ^ 2 + 16 * s) * m ^ 2 + k * (1 - s)) * (r * e), m ^ 3 - k, BINV E * z * e ^ 2 * (r * e))

/-- Lines 1 and 2. -/
structure Start (uv : GF p × GF p) (u v s : GF p) : Prop where
  u_eq : u = uv.1
  v_eq : v = CMOV uv.2 1 (uv.2 = 0)
  s_eq : s = g E (X0 E + ETA E * u ^ 2) * v ^ 2

/-- Leaving the factor B out of q divides r by κ and changes the sign of z if flip is set. -/
structure Factor (κ : GF p) (flip : Bool) : Prop where
  pow : κ = B E ^ (2 * ((p - 7) / 8) + 1)
  sign : κ ^ 2 * B E = CNEG 1 flip

end

variable {uv : GF p × GF p} {u v s q z r κ : GF p} {sq flip : Bool}

theorem Start.points (h : Start E uv u v s) (hr : ROOT s (B E * q₀ E s) = (sq, z, r)) :
    points E uv = (point₁ E u v z sq, point₂ E s z (CNEG r (odd u)) sq) := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [FourthRoot.points, second, q₀] at hr ⊢
  rw [hr]; rfl

theorem Start.map (h : Start E uv u v s) (hr : ROOT s (B E * q₀ E s) = (sq, z, r)) :
    MAP E uv = ADD E (point₁ E u v z sq) (point₂ E s z (CNEG r (odd u)) sq) := by
  rw [MAP, h.points hr]

theorem Factor.ne (C : Factor E κ flip) : B E ≠ 0 := fun e => by
  have := CNEG_sq (1 : GF p) flip
  simp [← C.sign, e] at this

theorem Factor.binv (C : Factor E κ flip) : BINV E * B E = 1 := by rw [BINV, one_div, inv_mul_cancel₀ C.ne]

theorem Factor.cneg (C : Factor E κ flip) (a : GF p) : CNEG a flip = κ ^ 2 * B E * a := by rw [C.sign, ← cneg_mul, one_mul]

theorem Factor.root (C : Factor E κ flip) (hr : r = (s * q ^ 2) ^ ((p - 7) / 8) * s * q) :
    ROOT s (B E * q) = (decide ((r ^ 2 * q) ^ 2 = s), CNEG (r ^ 2 * q) flip, r * κ) := by
  have e : (s * (B E * q) ^ 2) ^ ((p - 7) / 8) * s * (B E * q) = r * κ := by rw [hr, C.pow]; ring
  have f : (r * κ) ^ 2 * (B E * q) = CNEG (r ^ 2 * q) flip := by rw [C.cneg]; ring
  simp only [ROOT, e, f, CNEG_sq]

/-- The second point of the form with shared products. -/
theorem Factor.point₂_shared (C : Factor E κ flip) (hz : z = CNEG (r ^ 2 * q₀ E s) flip) :
    point₂ E s z (r * κ) sq =
      let m := CMOV (1 - s + 4 * z) 1 sq
      let f := r * (CMOV (1 - z) (1 + z) sq * m) * CMOV (SQRT2 * κ) κ sq
      ((((1 - s) ^ 2 + 16 * s) * m ^ 2 + CMOV (K E * s * (1 - s) * (1 - s)) 0 sq) * f,
        m ^ 2 * m - CMOV (K E * s * (1 - s)) 0 sq, f ^ 2 * f * q₀ E s) := by
  have i : BINV E * z = (r * κ) ^ 2 * q₀ E s := by rw [hz, C.cneg]; linear_combination (r * κ) ^ 2 * q₀ E s * C.binv
  cases sq <;> simp only [point₂, i, CMOV, if_true, reduceCtorEq, if_false, Prod.mk.injEq] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The second point of the form with the forward exponent, in which r and z carry the factor q. -/
theorem Factor.point₂_forward (C : Factor E κ flip) (hq : q = q₀ E s) (hz : z = CNEG (r ^ 2 * q) flip)
    (hs : z ^ 2 = if sq then s else -s) :
    times (q ^ 5) (point₂ E s z (r * κ) sq) =
      let m := CMOV (q - s * q + 4 * (z * q)) q sq
      let k := CMOV (K E * s * (1 - s)) 0 sq * q ^ 2
      let f := r * q * (q + CMOV (3 * (s * q + z * q) + s * (z * q)) (z * q) sq) * CMOV (SQRT2 * κ) κ sq
      ((((1 - s) ^ 2 + 16 * s) * m ^ 2 + k * (1 - s)) * q * f, (m ^ 2 * m - k * q) * q ^ 2, f ^ 2 * f) := by
  rw [C.point₂_shared (hq ▸ hz), ← hq]
  cases sq <;> simp only [times, CMOV, if_true, reduceCtorEq, if_false, Prod.mk.injEq, numeral] at hs ⊢
  · obtain rfl : s = -z ^ 2 := by rw [hs, neg_neg]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · refine ⟨?_, ?_, ?_⟩ <;> ring

theorem point₁_times (c : GF p) : point₁ E u (v * c) (z * c) sq = times c (point₁ E u v z sq) := by
  simp only [point₁, times, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

variable [Admissible E]

theorem Start.ne (h : Start E uv u v s) : v ≠ 0 ∧ s ≠ 0 := by
  have : v ≠ 0 := h.v_eq ▸ cmov_ne uv.2
  exact ⟨this, h.s_eq ▸ mul_ne_zero (Claim.no_root E _) (pow_ne_zero 2 this)⟩

variable (hp : p % 16 = 15)
include hp

theorem stands_MAP (uv) : Stands (MAP E uv) (affine (MAP E uv)) := (Claim.FourthRoot.total E hp uv).2.2.1.stands

/-- If q were zero, so would be the ordinate of the first point. -/
theorem Start.q_ne (h : Start E uv u v s) : q₀ E s ≠ 0 := fun e => by
  have t := Claim.FourthRoot.total E hp uv
  rw [h.points (sq := decide (0 ^ 2 = s)) (z := 0) (r := 0) (by simp [ROOT, e])] at t
  replace t := t.1
  generalize point E _ = P at t
  obtain ⟨_ | ⟨x, y⟩, hP⟩ := P
  · exact t.2.1 rfl
  · have := (mul_eq_zero.1 t.2.1.symm).resolve_right t.2.2
    exact Claim.no_root E x (by rw [← (Claim.onCurve_iff E x y).1 hP, this]; simp)

theorem Start.root_sq (h : Start E uv u v s) (C : Factor E κ flip) (hr : ROOT s (B E * q₀ E s) = (sq, z, r)) :
    z ^ 2 = if sq then s else -s := by
  have := Claim.FourthRoot.root hp s _ h.ne.2 (mul_ne_zero C.ne (h.q_ne hp))
  rw [hr] at this
  exact this.2.1

end HashToGroup.FourthRoot
