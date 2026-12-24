import Theorems.Curve.Weierstrass

/-!
Checks of multiples of points that the kernel evaluates quickly. They use Jacobian coordinates on numbers modulo
`m`, which need not be prime, and what they accept holds in every field in which `m` is zero.
-/
namespace Standards
open WeierstrassCurve

/-- The points of `y² = x³ + a x + b` in Mathlib, which asks for no condition on `a` and `b`. -/
abbrev Pt {F : Type} [Field F] (a b : F) := (Weierstrass.toAffine ⟨a, b⟩).Point

abbrev short {F : Type} [Field F] (a b : F) : Affine F := Weierstrass.toAffine ⟨a, b⟩

/-- `P` is the finite point `(x, y)`. -/
def IsAff {F : Type} [Field F] {a b : F} (P : Pt a b) (x y : F) : Prop :=
  ∃ h : (short a b).Nonsingular x y, P = .some x y h

section
variable {F : Type} [Field F] {a b : F}

theorem short_equation_iff (x y : F) :
    (short a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]; simp [Weierstrass.toAffine]

theorem IsAff.eqn {P : Pt a b} {x y : F} (h : IsAff P x y) : y ^ 2 = x ^ 3 + a * x + b := by
  obtain ⟨h, -⟩ := h
  exact (short_equation_iff x y).1 h.1

theorem IsAff.ne_zero {P : Pt a b} {x y : F} (h : IsAff P x y) : P ≠ 0 := by
  obtain ⟨h, rfl⟩ := h
  exact Affine.Point.some_ne_zero h

theorem IsAff.point_eq {P Q : Pt a b} {x y : F} (h : IsAff P x y) (h' : IsAff Q x y) : P = Q := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  rfl

theorem IsAff.neg {P : Pt a b} {x y : F} (h : IsAff P x y) : IsAff (-P) x (-y) := by
  obtain ⟨h, rfl⟩ := h
  have e : (short a b).negY x y = -y := by simp [Weierstrass.toAffine, Affine.negY]
  refine ⟨e ▸ (Affine.nonsingular_neg x y).mpr h, ?_⟩
  rw [Affine.Point.neg_some]; congr 1

variable [DecidableEq F]

/-- The chord rule: `l` is any slope with `l (x₁ - x₂) = y₁ - y₂`. -/
theorem IsAff.add {P Q : Pt a b} {x₁ y₁ x₂ y₂ l : F} (h₁ : IsAff P x₁ y₁) (h₂ : IsAff Q x₂ y₂)
    (hx : x₁ ≠ x₂) (hl : l * (x₁ - x₂) = y₁ - y₂) :
    IsAff (P + Q) (l ^ 2 - x₁ - x₂) (l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁) := by
  obtain ⟨h₁, rfl⟩ := h₁
  obtain ⟨h₂, rfl⟩ := h₂
  have hs : (short a b).slope x₁ x₂ y₁ y₂ = l := by
    rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx), hl]
  have hX : (short a b).addX x₁ x₂ ((short a b).slope x₁ x₂ y₁ y₂) = l ^ 2 - x₁ - x₂ := by
    rw [hs]; simp [Weierstrass.toAffine, Affine.addX]
  have hY : (short a b).addY x₁ x₂ y₁ ((short a b).slope x₁ x₂ y₁ y₂)
      = l * (x₁ - (l ^ 2 - x₁ - x₂)) - y₁ := by
    rw [hs]; simp [Weierstrass.toAffine, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]; ring
  rw [Affine.Point.add_of_X_ne hx]
  rw [← hY, ← hX]
  exact ⟨_, rfl⟩

/-- The tangent rule: `l` is any slope with `2 y l = 3 x^2 + a`, and `2 y ≠ 0`. -/
theorem IsAff.double {P : Pt a b} {x y l : F} (h : IsAff P x y) (hy : 2 * y ≠ 0)
    (hl : l * (2 * y) = 3 * x ^ 2 + a) :
    IsAff (P + P) (l ^ 2 - 2 * x) (l * (x - (l ^ 2 - 2 * x)) - y) := by
  obtain ⟨h, rfl⟩ := h
  have e : (short a b).negY x y = -y := by simp [Weierstrass.toAffine, Affine.negY]
  have hy' : y ≠ (short a b).negY x y := by
    rw [e]; intro h; apply hy; linear_combination h
  have hs : (short a b).slope x x y y = l := by
    rw [Affine.slope_of_Y_ne rfl hy', e, div_eq_iff (by simpa [two_mul] using hy)]
    simp [Weierstrass.toAffine]; linear_combination -hl
  have hX : (short a b).addX x x ((short a b).slope x x y y) = l ^ 2 - 2 * x := by
    rw [hs]; simp [Weierstrass.toAffine, Affine.addX]; ring
  have hY : (short a b).addY x x y ((short a b).slope x x y y)
      = l * (x - (l ^ 2 - 2 * x)) - y := by
    rw [hs]; simp [Weierstrass.toAffine, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]; ring
  rw [Affine.Point.add_self_of_Y_ne hy']
  rw [← hY, ← hX]
  exact ⟨_, rfl⟩

end

/-- Evaluates `x` before `k` is entered. It is the identity (`seq_eq`); it keeps the kernel, which
evaluates lazily, from building long chains of suspended computations. -/
@[inline] def seq {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem seq_eq {α : Type} (x : Nat) (k : Nat → α) : seq x k = k x := by
  cases x <;> rfl

/-- Jacobian coordinates: `(X, Y, Z)` stands for `(X / Z^2, Y / Z^3)`. The formulas below are the
incomplete ones. An exceptional case makes `Z` zero, and `Z` then stays zero, so one test at the
end covers every step. -/
structure Jac where
  X : Nat
  Y : Nat
  Z : Nat

namespace Jac

/-- Doubling, passed on to `k`. -/
@[inline] def dbl {α : Type} (m c a X Y Z : Nat) (k : Nat → Nat → Nat → α) : α :=
  seq (Y * Y % m) fun YY =>
  seq (4 * X * YY % m) fun S =>
  seq ((3 * X * X + a * (Z * Z % m * Z * Z)) % m) fun M =>
  seq ((M * M + 2 * c * S) % m) fun X₃ =>
  seq ((M * (S + c * X₃) + 8 * c * YY * YY) % m) fun Y₃ =>
  seq (2 * Y * Z % m) fun Z₃ => k X₃ Y₃ Z₃

/-- Addition of the affine point `(x, y)`, passed on to `k`. -/
@[inline] def addAff {α : Type} (m c x y X Y Z : Nat) (k : Nat → Nat → Nat → α) : α :=
  seq (Z * Z % m) fun ZZ =>
  seq ((x * ZZ + c * X) % m) fun H =>
  seq ((y * ZZ * Z + c * Y) % m) fun R =>
  seq (H * H % m) fun HH =>
  seq ((R * R + c * (HH * (H + 2 * X))) % m) fun X₃ =>
  seq ((R * (X * HH + c * X₃) + c * (Y * HH * H)) % m) fun Y₃ =>
  seq (Z * H % m) fun Z₃ => k X₃ Y₃ Z₃

/-- Left-to-right double and add over the bits of `k` below position `i`. -/
def mulAux (m c a x y k : Nat) : Nat → Nat → Nat → Nat → Jac
  | 0, X, Y, Z => ⟨X, Y, Z⟩
  | i + 1, X, Y, Z =>
    dbl m c a X Y Z fun X Y Z =>
      cond (Nat.beq (k >>> i % 2) 1)
        (addAff m c x y X Y Z fun X Y Z => mulAux m c a x y k i X Y Z)
        (mulAux m c a x y k i X Y Z)

/-- `k (x, y)` for `k ≥ 1`. -/
def mul (m a k x y : Nat) : Jac := seq (m - 1) fun c => mulAux m c a x y k k.log2 x y 1

end Jac

/-- Accepts only if `(x', y') = k (x, y)` modulo every prime factor of `m`. -/
def isMul (m a k x y x' y' : Nat) : Bool :=
  match Jac.mul m a k x y with
  | ⟨X, Y, Z⟩ =>
    Nat.blt 0 k && Nat.blt 0 m && Nat.beq (Nat.gcd Z m) 1 &&
      Nat.beq (x' * Z * Z % m) (X % m) && Nat.beq (y' * Z * Z * Z % m) (Y % m)

/-- Accepts only if `k (x, y)` is a finite point modulo every prime factor of `m`. -/
def isMulFinite (m a k x y : Nat) : Bool :=
  Nat.blt 0 k && Nat.blt 0 m && Nat.beq (Nat.gcd (Jac.mul m a k x y).Z m) 1

private theorem shiftRight_step (k i : ℕ) : k >>> i = 2 * (k >>> (i + 1)) + k >>> i % 2 := by
  rw [Nat.shiftRight_succ]; omega

private theorem shiftRight_log2 {k : ℕ} (h : k ≠ 0) : k >>> k.log2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := Nat.log2_self_le h
  have h2 := Nat.lt_log2_self (n := k)
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.pow_succ] at h2; omega)

private theorem beq_mod_two (x : ℕ) :
    (Nat.beq (x % 2) 1 = true ∧ x % 2 = 1) ∨ (Nat.beq (x % 2) 1 = false ∧ x % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

variable {F : Type} [Field F] {a b : F} {m : ℕ}

theorem cast_mod_of_zero (hm : (m : F) = 0) (x : ℕ) : ((x % m : ℕ) : F) = x := by
  conv_rhs => rw [← Nat.mod_add_div x m]
  push_cast; rw [hm]; ring

theorem cast_pred_of_zero (hm : (m : F) = 0) (h0 : 0 < m) : ((m - 1 : ℕ) : F) = -1 := by
  rw [Nat.cast_sub h0, hm]; simp

theorem cast_ne_zero_of_gcd (hm : (m : F) = 0) {z : ℕ} (h : Nat.gcd z m = 1) : (z : F) ≠ 0 := by
  intro hz
  have := congrArg (Int.cast : ℤ → F) (Nat.gcd_eq_gcd_ab z m)
  push_cast at this
  rw [h, hz, hm] at this
  simp at this

/-- If `Z` is not zero then `(X, Y, Z)` are Jacobian coordinates of `P`. -/
def JacRep (P : Pt a b) (X Y Z : ℕ) : Prop :=
  (Z : F) ≠ 0 → IsAff P ((X : F) / (Z : F) ^ 2) ((Y : F) / (Z : F) ^ 3)

variable [DecidableEq F]

theorem Jac.dbl_sound (hm : (m : F) = 0) {c a' X Y Z : ℕ} (hc : (c : F) = -1) (ha : (a' : F) = a)
    {P : Pt a b} (h : JacRep P X Y Z) :
    ∃ X' Y' Z', JacRep (P + P) X' Y' Z' ∧
      ∀ k : ℕ → ℕ → ℕ → Jac, Jac.dbl m c a' X Y Z k = k X' Y' Z' := by
  refine ⟨_, _, _, ?_, fun k => by simp only [Jac.dbl, seq_eq]; rfl⟩
  intro hZ
  simp only [cast_mod_of_zero hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hc, ha] at hZ ⊢
  have hZ0 : (Z : F) ≠ 0 := fun e => hZ (by rw [e, mul_zero])
  have hY0 : (Y : F) ≠ 0 := fun e => hZ (by rw [e, mul_zero, zero_mul])
  have h2 : (2 : F) ≠ 0 := fun e => hZ (by rw [e, zero_mul, zero_mul])
  have := (h hZ0).double (l := (3 * (X : F) * X + a * (Z : F) ^ 4) / (2 * Y * Z))
    (by positivity) (by field_simp)
  convert this using 1 <;> field_simp <;> ring

theorem Jac.addAff_sound (hm : (m : F) = 0) {c x y X Y Z : ℕ} (hc : (c : F) = -1)
    {P Q : Pt a b} (h : JacRep P X Y Z) (hQ : IsAff Q (x : F) (y : F)) :
    ∃ X' Y' Z', JacRep (P + Q) X' Y' Z' ∧
      ∀ k : ℕ → ℕ → ℕ → Jac, Jac.addAff m c x y X Y Z k = k X' Y' Z' := by
  refine ⟨_, _, _, ?_, fun k => by simp only [Jac.addAff, seq_eq]; rfl⟩
  intro hZ
  simp only [cast_mod_of_zero hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hc] at hZ ⊢
  have hZ0 : (Z : F) ≠ 0 := left_ne_zero_of_mul hZ
  have hH := right_ne_zero_of_mul hZ
  generalize hHd : (x : F) * (Z * Z) + -1 * X = H at hH hZ ⊢
  have hX : (X : F) = x * Z ^ 2 - H := by rw [← hHd]; ring
  have := (h hZ0).add hQ (l := ((y : F) * (Z * Z) * Z + -1 * Y) / (Z * H))
    (fun e => hH (by rw [← hHd, ← e]; field_simp; ring)) (by rw [hX]; field_simp; ring)
  convert this using 1 <;> rw [hX] <;> field_simp <;> ring

theorem Jac.mulAux_sound (hm : (m : F) = 0) {c a' x y k : ℕ} (hc : (c : F) = -1)
    (ha : (a' : F) = a) {P : Pt a b} (hP : IsAff P (x : F) (y : F)) :
    ∀ (i X Y Z : ℕ), JacRep ((k >>> i) • P) X Y Z →
      JacRep (k • P) (Jac.mulAux m c a' x y k i X Y Z).X (Jac.mulAux m c a' x y k i X Y Z).Y
        (Jac.mulAux m c a' x y k i X Y Z).Z
  | 0, _, _, _, h => h
  | i + 1, X, Y, Z, h => by
    obtain ⟨X', Y', Z', h', e⟩ := Jac.dbl_sound hm hc ha h
    rw [Jac.mulAux, e]
    rcases beq_mod_two (k >>> i) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · obtain ⟨X'', Y'', Z'', h'', e'⟩ := Jac.addAff_sound hm hc h' hP
      rw [hb, Bool.cond_true, e']
      refine Jac.mulAux_sound hm hc ha hP i _ _ _ ?_
      rwa [shiftRight_step k i, hb', two_mul, add_nsmul, add_nsmul, one_nsmul]
    · rw [hb, Bool.cond_false]
      refine Jac.mulAux_sound hm hc ha hP i _ _ _ ?_
      rwa [shiftRight_step k i, hb', two_mul, add_zero, add_nsmul]

theorem Jac.mul_sound (hm : (m : F) = 0) (h0 : 0 < m) {a' x y k : ℕ} (hk : 0 < k)
    (ha : (a' : F) = a) {P : Pt a b} (hP : IsAff P (x : F) (y : F)) :
    JacRep (k • P) (Jac.mul m a' k x y).X (Jac.mul m a' k x y).Y (Jac.mul m a' k x y).Z := by
  rw [Jac.mul, seq_eq]
  refine Jac.mulAux_sound hm (cast_pred_of_zero hm h0) ha hP _ _ _ _ fun _ => ?_
  simpa [shiftRight_log2 hk.ne'] using hP

/-- If `isMul m a k x y x' y'` accepts, then `k (x, y) = (x', y')` on the curve with
coefficient `a` through `(x, y)`, over any field in which `m` is zero. -/
theorem isMul_sound (hm : (m : F) = 0) {a' k x y x' y' : ℕ} (ha : (a' : F) = a) {P : Pt a b}
    (hP : IsAff P (x : F) (y : F)) (h : isMul m a' k x y x' y' = true) :
    IsAff (k • P) (x' : F) (y' : F) := by
  simp only [isMul, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hk, h0⟩, hg⟩, hx⟩, hy⟩ := h
  have hZ := cast_ne_zero_of_gcd hm hg
  have := Jac.mul_sound hm h0 hk ha hP hZ
  have hx := congrArg (Nat.cast : ℕ → F) hx
  have hy := congrArg (Nat.cast : ℕ → F) hy
  simp only [cast_mod_of_zero hm, Nat.cast_mul] at hx hy
  rw [← hx, ← hy] at this
  convert this using 1 <;> field_simp

theorem isMulFinite_sound (hm : (m : F) = 0) {a' k x y : ℕ} (ha : (a' : F) = a) {P : Pt a b}
    (hP : IsAff P (x : F) (y : F)) (h : isMulFinite m a' k x y = true) : k • P ≠ 0 := by
  simp only [isMulFinite, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨hk, h0⟩, hg⟩ := h
  exact (Jac.mul_sound hm h0 hk ha hP (cast_ne_zero_of_gcd hm hg)).ne_zero

end Standards
