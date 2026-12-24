import Proof.Instances

/-! # An executable form on numbers -/
namespace HashToGroup.Proof
open NistP Finset
open Standards (powMod powMod_eq)
open scoped Classical

/-- Evaluates x before k is entered, which keeps the kernel from building chains of suspended computations. -/
@[inline] def seq {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem seq_eq {α : Type} (x : ℕ) (k : ℕ → α) : seq x k = k x := by cases x <;> rfl

/-- Reduced coordinates; none is the point at infinity. -/
abbrev EPoint := Option (ℕ × ℕ)

/-- The reduced coordinates of a point. -/
def Curve.toExec (C : Curve) : C.Point → EPoint
  | .zero => none
  | .some x y _ => some (x.val, y.val)

namespace Exec
variable (p b : ℕ) [NeZero p]

def neg (a : ℕ) : ℕ := (p - 1) * a % p
def cubic (x : ℕ) : ℕ := (x ^ 3 + (p - 3) * x + b) % p
def root (a : ℕ) : ℕ := powMod a ((p + 1) / 4) p

/-- The reduced affine coordinates of a homogeneous triple. -/
def affine (X Y Z : ℕ) : EPoint :=
  if Z % p = 0 then none else seq (powMod Z (p - 2) p) fun i => some (X * i % p, Y * i % p)

/-- Lines 1 to 5 of DERIVE on reduced numbers. -/
def codeCore (eta x0 s t : ℕ) : EPoint :=
  seq (cubic p b (x0 + neg p (eta * s ^ 2))) fun A0 =>
  seq (root p A0) fun y0 =>
  let gd : Prop := y0 ^ 2 % p = A0 % p
  seq (if gd then s else t) fun r =>
  seq (if gd then neg p (s ^ 2) else t ^ 2 % p) fun W =>
  seq ((x0 + eta * W) % p) fun x =>
  seq (cubic p b x) fun A =>
  seq (root p A) fun y =>
  let sq : Prop := y ^ 2 % p = A % p
  seq (if t % 2 = 1 ∧ sq then neg p y else y) fun y =>
  if ¬sq ∨ (gd ∧ s % 2 = 1) then affine p (((x0 + eta) * W + neg p eta) * r) y (W * r)
  else affine p x y 1

/-- DERIVE on the numbers of the two halves. -/
def bytesMixed (bits eta x0 m n : ℕ) : EPoint :=
  seq (m % 2 ^ bits) fun m => seq (n % 2 ^ bits) fun n =>
  seq ((m + n) % p) fun s => seq ((m + n + n) % p) fun t => codeCore p b eta x0 s t

/-- Complete addition, then affine coordinates. -/
def addAffine (X1 Y1 Z1 X2 Y2 Z2 : ℕ) : EPoint :=
  seq (X1 * X2 % p) fun xx => seq (Y1 * Y2 % p) fun yy => seq (Z1 * Z2 % p) fun zz =>
  seq ((X1 + Y1) * (X2 + Y2) + neg p xx + neg p yy) fun xy =>
  seq ((Y1 + Z1) * (Y2 + Z2) + neg p yy + neg p zz) fun yz =>
  seq ((X1 + Z1) * (X2 + Z2) + neg p xx + neg p zz) fun xz =>
  seq (3 * (xz + neg p (b * zz))) fun u =>
  seq (yy + neg p u) fun m => seq (yy + u) fun n =>
  seq (3 * (b * xz + neg p (3 * zz) + neg p xx)) fun v =>
  seq (3 * xx + neg p (3 * zz)) fun w =>
  affine p (xy * n + neg p (yz * v)) (n * m + w * v) (yz * m + xy * w)

/-- The fourth-root map on reduced numbers, after the replacement of v = 0. -/
def codeFourth (N : Nums) (u v : ℕ) : EPoint :=
  seq (cubic p b (N.x0 + N.eta * u ^ 2) * v ^ 2 % p) fun s =>
  seq (1 + neg p s) fun l =>
  seq (N.B * ((l ^ 2 + 16 * s) ^ 3 + N.K * s * l * l ^ 3) % p) fun q =>
  seq (powMod (s * q ^ 2) ((p - 7) / 8) p * s * q % p) fun r =>
  seq (r ^ 2 * q % p) fun z =>
  let sq : Prop := z ^ 2 % p = s % p
  seq (if u % 2 = 1 then neg p r else r) fun r =>
  seq (if sq then N.x0 + N.eta * u ^ 2 else (N.x0 + N.eta) * u ^ 2 + neg p N.eta) fun x =>
  seq (if sq then 1 else u) fun j =>
  seq (if sq then 1 else l + 4 * z) fun m =>
  seq (if sq then 0 else N.K * s * l) fun c =>
  seq ((if sq then 1 + z else N.sqrt2 * (1 + neg p z)) * m % p) fun e =>
  seq (r * e % p) fun f =>
  seq (x * j * v % p) fun X1 => seq (j ^ 3 * v % p) fun Z1 =>
  seq ((((l ^ 2 + 16 * s) * m ^ 2 + c * l) * f) % p) fun X2 =>
  seq ((m ^ 3 + neg p c) % p) fun Y2 => seq (N.Binv * z * e ^ 2 * f % p) fun Z2 =>
  addAffine p b X1 z Z1 X2 Y2 Z2

/-- The fourth-root map on the two halves. -/
def bytesFourth (bits : ℕ) (N : Nums) (m n : ℕ) : EPoint :=
  seq (m % 2 ^ bits % p) fun u => seq (n % 2 ^ bits % p) fun v => codeFourth p b N u (if v = 0 then 1 else v)

end Exec

variable {C : Curve}

theorem cast_neg (a : ℕ) : ((Exec.neg C.p a : ℕ) : C.F) = -(a : C.F) := by
  rw [Exec.neg, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub C.p_prime.one_le, ZMod.natCast_self]; simp

theorem cast_cubic (x : ℕ) : ((Exec.cubic C.p C.b x : ℕ) : C.F) = g C x := by
  rw [Exec.cubic, ZMod.natCast_mod]; push_cast [Nat.cast_sub C.three_lt_p.le, ZMod.natCast_self]; rw [zero_sub]; rfl

theorem cast_root (a : ℕ) : ((Exec.root C.p a : ℕ) : C.F) = root (a : C.F) := by
  rw [Exec.root, powMod_eq, ZMod.natCast_mod, Nat.cast_pow]; rfl

theorem mod_eq_iff (a b : ℕ) : a % C.p = b % C.p ↔ (a : C.F) = b :=
  (ZMod.natCast_eq_natCast_iff' a b C.p).symm

theorem odd_iff {a : ℕ} (h : a < C.p) : a % 2 = 1 ↔ odd (a : C.F) := by
  rw [odd, ZMod.val_cast_of_lt h]

theorem affine_eq {P : C.Point} {X Y Z : ℕ} (h : Reps P ((X : C.F), (Y : C.F), (Z : C.F))) :
    Exec.affine C.p X Y Z = C.toExec P := by
  have hz : Z % C.p = 0 ↔ (Z : C.F) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rw [Exec.affine, seq_eq]
  rcases h with ⟨rfl, -, -, h⟩ | ⟨x, y, h, hZ, hX, hY⟩
  · rw [if_pos (hz.2 h)]; rfl
  · simp only at hZ hX hY
    have hi : ((powMod Z (C.p - 2) C.p : ℕ) : C.F) = (Z : C.F)⁻¹ := by
      rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, show C.p - 2 + 1 = C.p - 1 by have := C.three_lt_p; omega, ZMod.pow_card_sub_one_eq_one hZ]
    obtain ⟨h, rfl⟩ := h
    rw [if_neg (fun e => hZ (hz.1 e))]
    simp only [← ZMod.val_natCast, Nat.cast_mul, hi, hX, hY,
      mul_inv_cancel_right₀ hZ, Curve.toExec]

theorem exec_codeCore (k : Consts C) {eta x0 s t : ℕ} (he : (eta : C.F) = k.eta) (hx : (x0 : C.F) = k.x0)
    (hs : s < C.p) (ht : t < C.p) :
    Exec.codeCore C.p C.b eta x0 s t = C.toExec (k.mapCore (s, t)) := by
  have R := k.codeCore_reps (s : C.F) (t : C.F)
  have hg : (Exec.root C.p (Exec.cubic C.p C.b (x0 + Exec.neg C.p (eta * s ^ 2)))) ^ 2 % C.p
      = Exec.cubic C.p C.b (x0 + Exec.neg C.p (eta * s ^ 2)) % C.p ↔ k.good s := by
    rw [mod_eq_iff]
    push_cast [cast_root, cast_cubic, cast_neg, he, hx]
    rw [root_sq_iff, Consts.good, sub_eq_add_neg]
  simp only [Exec.codeCore, seq_eq, hg]
  simp only [odd_iff hs, odd_iff ht, mod_eq_iff]
  simp only [Consts.codeCore, Consts.x1, sub_eq_add_neg] at R
  by_cases c : k.good s
  · simp only [eq_true c, if_true, true_and] at R ⊢
    push_cast [cast_root, cast_cubic, cast_neg, he, hx, ZMod.natCast_mod]
    by_cases c1 : root (g C (k.x0 + k.eta * -(s : C.F) ^ 2)) ^ 2 = g C (k.x0 + k.eta * -(s : C.F) ^ 2) <;>
      by_cases c2 : odd (s : C.F) <;> by_cases c3 : odd (t : C.F) <;>
      simp only [c1, c2, c3, not_true, not_false_iff, true_and, and_true, false_and, and_false, or_true,
        true_or, or_false, false_or, if_true, if_false] at R ⊢ <;> apply affine_eq <;>
      push_cast [cast_root, cast_cubic, cast_neg, he, hx, ZMod.natCast_mod] <;> exact R
  · simp only [eq_false c, if_false, false_and, or_false] at R ⊢
    push_cast [cast_root, cast_cubic, cast_neg, he, hx, ZMod.natCast_mod]
    by_cases c1 : root (g C (k.x0 + k.eta * (t : C.F) ^ 2)) ^ 2 = g C (k.x0 + k.eta * (t : C.F) ^ 2) <;>
      by_cases c3 : odd (t : C.F) <;>
      simp only [c1, c3, not_true, not_false_iff, true_and, and_true, false_and, and_false, or_true,
        true_or, or_false, false_or, if_true, if_false] at R ⊢ <;> apply affine_eq <;>
      push_cast [cast_root, cast_cubic, cast_neg, he, hx, ZMod.natCast_mod] <;> exact R

/-- The executable computes DERIVE on all byte strings. -/
theorem exec_bytesMixed [C.Layout] (k : Consts C) {eta x0 : ℕ} (he : (eta : C.F) = k.eta) (hx : (x0 : C.F) = k.x0)
    (b : Bytes C × Bytes C) :
    C.toExec (fromBytes k.mapMixed b) = Exec.bytesMixed C.p C.b C.bits eta x0 (beNat b.1) (beNat b.2) := by
  simp only [Exec.bytesMixed, seq_eq]
  rw [exec_codeCore k he hx (Nat.mod_lt _ C.p_prime.pos) (Nat.mod_lt _ C.p_prime.pos)]
  simp only [ZMod.natCast_mod, Nat.cast_add]
  rfl

theorem addAffine_eq {P : C.Point} {X1 Y1 Z1 X2 Y2 Z2 : ℕ}
    (h : Reps P (addProj ((X1 : C.F), (Y1 : C.F), (Z1 : C.F)) ((X2 : C.F), (Y2 : C.F), (Z2 : C.F)))) :
    Exec.addAffine C.p C.b X1 Y1 Z1 X2 Y2 Z2 = C.toExec P := by
  simp only [Exec.addAffine, seq_eq]
  apply affine_eq
  push_cast [cast_neg, ZMod.natCast_mod]
  simpa only [addProj, sub_eq_add_neg] using h

theorem cast_powMod (a e : ℕ) : ((powMod a e C.p : ℕ) : C.F) = (a : C.F) ^ e := by
  rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow]

/-- The executable computes the fourth-root map on all byte strings. -/
theorem exec_bytesFourth [C.Layout] (k : ConstsFourth C) {N : Nums}
    (h : (N.eta : C.F) = k.eta ∧ (N.x0 : C.F) = k.x0 ∧ (N.B : C.F) = k.B ∧ (N.Binv : C.F) = k.Binv ∧
      (N.K : C.F) = k.K ∧ (N.sqrt2 : C.F) = k.sqrt2) (b : Bytes C × Bytes C) :
    C.toExec (fromBytes k.mapFourth b) = Exec.bytesFourth C.p C.b C.bits N (beNat b.1) (beNat b.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have R := k.codeFourth_reps (toField b.1) (toField b.2)
  have hu : ((beNat b.1 % 2 ^ C.bits % C.p : ℕ) : C.F) = toField b.1 := ZMod.natCast_mod _ _
  have hv : ((beNat b.2 % 2 ^ C.bits % C.p : ℕ) : C.F) = toField b.2 := ZMod.natCast_mod _ _
  have hu' := Nat.mod_lt (beNat b.1 % 2 ^ C.bits) C.p_prime.pos
  have hv' := Nat.mod_lt (beNat b.2 % 2 ^ C.bits) C.p_prime.pos
  simp only [Exec.bytesFourth, seq_eq, fromBytes]
  rw [← hu, ← hv] at R ⊢
  generalize beNat b.1 % 2 ^ C.bits % C.p = u at *
  generalize beNat b.2 % 2 ^ C.bits % C.p = v at *
  have hw : (((if v = 0 then 1 else v : ℕ)) : C.F) = if (v : C.F) = 0 then 1 else (v : C.F) := by
    have : (v : C.F) = 0 ↔ v = 0 := by
      rw [ZMod.natCast_eq_zero_iff]; exact ⟨fun d => Nat.eq_zero_of_dvd_of_lt d hv', fun e => e ▸ dvd_zero _⟩
    simp only [this]; split_ifs <;> simp
  simp only [ConstsFourth.codeFourth, ConstsFourth.parts] at R
  rw [← hw] at R
  generalize (if v = 0 then 1 else v) = w at *
  simp only [Exec.codeFourth, seq_eq]
  rw [addAffine_eq]
  simp only [odd_iff hu', mod_eq_iff]
  push_cast [cast_neg, cast_cubic, cast_powMod, ZMod.natCast_mod, h1, h2, h3, h4, h5, h6]
  simp only [ConstsFourth.first, ConstsFourth.second, nested, ConstsFourth.q, Consts.x1, sub_eq_add_neg] at R
  convert R

end HashToGroup.Proof
