import Agree.Rfc7748
import Standards.Basic.Lemmas
import VerifiedGarbage.Spec.Weierstrass

/-! Weierstrass curves over prime fields. Nothing here assumes that `p` is prime or that a point is on the curve. -/
namespace Agree.Curve
open Standards VG
variable {C : Spec.Weierstrass.Curve}

def curve (C : Spec.Weierstrass.Curve) : Weierstrass (GF C.p) := ⟨.ofNat _ C.a, .ofNat _ C.b⟩

def point : Spec.Weierstrass.Point C → Option (GF C.p × GF C.p)
  | .infinity => none
  | .affine x y => some (x, y)

/-- All moduli, bases and exponents. -/
theorem pow {m : Nat} [NeZero m] (a : GF m) (e : Nat) : Spec.Weierstrass.pow (m := m) a e = a ^ e :=
  Rfc7748.pow_eq (Spec.Weierstrass.pow (m := m)) (fun _ _ => Spec.Weierstrass.pow.eq_def ..) a e

theorem inv (x : GF C.p) : Spec.Weierstrass.inv x = x⁻¹ := by
  have (k : Nat) : Fin.val (Lean.Grind.Fin.npow (n := C.p) x k) = x.val ^ k % C.p := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (Fin.val_mul ..).trans (by rw [Nat.pow_succ, Nat.mul_mod (_ ^ _), ← ih, Nat.mod_eq_of_lt x.val_lt]; rfl)
  exact GF.ext ((this _).trans (GF.val_pow ..).symm)

/-- All curves and all pairs of coordinates, here and in the next two. -/
theorem onCurve (P : Spec.Weierstrass.Point C) : Spec.Weierstrass.onCurve C P ↔ (curve C).OnCurve (point P) := by
  cases P with
  | infinity => exact iff_of_true rfl trivial
  | affine x y =>
    have cube (x : GF C.p) : x ^ 3 = x * x * x :=
      GF.ext (by rw [GF.val_pow, GF.val_mul, GF.val_mul, Nat.mod_mul_mod, Nat.pow_succ, Nat.pow_two])
    simp only [point, Weierstrass.OnCurve, Rfc7748.sq (p := C.p) y, cube x]
    exact decide_eq_true_iff (p := @Eq (Fin C.p) _ _)

theorem add (P Q : Spec.Weierstrass.Point C) :
    point (Spec.Weierstrass.add P Q) = (curve C).add (point P) (point Q) := by
  rcases P with _ | ⟨x, y⟩ <;> rcases Q with _ | ⟨x', y'⟩ <;> try rfl
  have neg : y' = -y ↔ y = 0 - y' := by grind
  have three : 3 * x * x = 3 * (x * x) := by grind
  have two (l : Fin C.p) : l - 2 * x = l - x - x := by grind
  simp only [Spec.Weierstrass.add, neg, three, two, show Spec.Weierstrass.inv = fun x : GF C.p => x⁻¹ from funext inv]
  simp only [point, Weierstrass.add, Rfc7748.sq (p := C.p) x, Rfc7748.sq]
  by_cases h : x = x' ∧ y = 0 - y'
  · rw [if_yes h]; exact (if_yes h ..).symm
  · rw [if_no h]; refine .trans ?_ (if_no h ..).symm
    by_cases e : x = x'
    · erw [if_no (not_not_intro e), if_yes e, e]; rfl
    · erw [if_yes e, if_no e]; rfl

theorem mul (k : Nat) (P : Spec.Weierstrass.Point C) :
    point (Spec.Weierstrass.mul k P) = (curve C).mul k (point P) := by
  fun_induction Spec.Weierstrass.mul k P <;> rw [Weierstrass.mul, iterate] <;>
    simp +zetaDelta only [*, add, ↓reduceIte] <;> rfl

/-- The low `n` bytes of `x`, as the outside files write them. -/
theorem low_bytes (n x : Nat) :
    ((List.range n).map fun i => BitVec.ofNat 8 (x >>> (8 * i))) = (bytesLE (.ofNat (8 * n) x)).toList := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have : i < n := by simpa using h
  ext j hj
  simp [bytesLE, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, hj, show 8 * i + j < 8 * n by omega]

/-- All numbers, reduced modulo `256 ^ n`. -/
theorem toBytes (n x : Nat) : Spec.Weierstrass.toBytes n x = (bytesBE (.ofNat (8 * n) x)).toList := by
  rw [Spec.Weierstrass.toBytes, List.map_reverse, bytesBE, Vector.toList_reverse]
  exact congrArg _ (low_bytes n x)

theorem ofBytes (b : Bytes) : Spec.Weierstrass.ofBytes b = natOfBytesBE b := by
  simp only [Spec.Weierstrass.ofBytes, natOfBytesBE, natOfBytesLE, List.foldr_reverse, Nat.add_comm]

end Agree.Curve
