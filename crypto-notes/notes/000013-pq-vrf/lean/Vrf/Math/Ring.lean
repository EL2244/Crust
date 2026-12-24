import Digest.Ring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # The negacyclic ring S[X]/(X^d + 1)

The ring is note 000001's `Digest.Poly d S`, an element being its `d` coefficients. This file adds constants, X, evaluation at a
root of X^d + 1, automorphisms, the matrix of a multiplication, and the fact that Z[X]/(X^d + 1) is a domain when `d` is a
power of two. -/
namespace Vrf.Math
open Finset Polynomial Digest Digest.Poly
open scoped Matrix

/-- The degree is a power of two. -/
class Pow2 (d : ℕ) : Prop where
  out : ∃ k, d = 2 ^ k
instance (priority := low) Pow2.neZero (d : ℕ) [h : Pow2 d] : NeZero d := ⟨by obtain ⟨k, rfl⟩ := h.out; positivity⟩
instance (k : ℕ) : Pow2 (2 ^ k) := ⟨k, rfl⟩
instance : Pow2 1 := ⟨0, rfl⟩
instance : Pow2 2 := ⟨1, rfl⟩
instance : Pow2 4 := ⟨2, rfl⟩
instance : Pow2 8 := ⟨3, rfl⟩
instance : Pow2 16 := ⟨4, rfl⟩
instance : Pow2 32 := ⟨5, rfl⟩
instance : Pow2 64 := ⟨6, rfl⟩
instance : Pow2 128 := ⟨7, rfl⟩
instance : Pow2 256 := ⟨8, rfl⟩
instance : Pow2 512 := ⟨9, rfl⟩
instance : Pow2 1024 := ⟨10, rfl⟩
instance : Pow2 2048 := ⟨11, rfl⟩
instance : Pow2 4096 := ⟨12, rfl⟩
instance : Pow2 8192 := ⟨13, rfl⟩

namespace Ring
variable {d : ℕ} {S T U : Type}

instance [Finite S] : Finite (Poly d S) := inferInstanceAs (Finite (Fin d → S))
instance [Countable S] : Countable (Poly d S) := inferInstanceAs (Countable (Fin d → S))
instance [Inhabited S] : Inhabited (Poly d S) := inferInstanceAs (Inhabited (Fin d → S))
theorem card [Fintype S] : Fintype.card (Poly d S) = Fintype.card S ^ d := by
  rw [show Fintype.card (Poly d S) = Fintype.card (Fin d → S) from rfl]; simp

variable [CommRing S] [CommRing T] [CommRing U]
instance module : Module S (Poly d S) := inferInstanceAs (Module S (Fin d → S))
@[simp] theorem smul_apply (s : S) (a : Poly d S) (k : Fin d) : (s • a) k = s * a k := rfl
instance : Module.Free S (Poly d S) := inferInstanceAs (Module.Free S (Fin d → S))
instance : Module.Finite S (Poly d S) := inferInstanceAs (Module.Finite S (Fin d → S))

/-- The value at `ζ`. -/
def val (φ : S →+* T) (ζ : T) (a : Poly d S) : T := ∑ k, φ (a k) * ζ ^ (k : ℕ)
/-- The monomial X^k, for k below d. -/
def mono (k : Fin d) : Poly d S := of fun j => if j = k then 1 else 0
theorem mono_apply (k j : Fin d) : (mono k : Poly d S) j = if j = k then 1 else 0 := rfl
theorem val_mono (φ : S →+* T) (ζ : T) (k : Fin d) : val φ ζ (mono k : Poly d S) = ζ ^ (k : ℕ) := by
  rw [val, Fintype.sum_eq_single k] <;> simp +contextual [mono]
/-- The polynomial of degree below `d` with these coefficients. -/
noncomputable def poly (a : Poly d S) : S[X] := val C X a
theorem coeff_poly (a : Poly d S) (n : ℕ) : (poly a).coeff n = if h : n < d then a ⟨n, h⟩ else 0 := by
  simp only [poly, val, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨n, h⟩ : Fin d)]
    · simp
    · intro k hk; exact if_neg fun e => hk (Fin.ext e.symm)
  · exact sum_eq_zero fun k _ => if_neg fun e : n = k => h (e ▸ k.2)
theorem degree_poly (a : Poly d S) : (poly a).degree < d :=
  (degree_lt_iff_coeff_zero _ _).2 fun n hn => by rw [coeff_poly, dif_neg (by omega)]
theorem poly_injective : Function.Injective (poly : Poly d S → S[X]) := fun a b h => ext fun k => by
  have := congrArg (·.coeff k) h; simpa [coeff_poly] using this
theorem pow_wrap {ζ : T} (h : ζ ^ d = -1) (m e : Fin d) :
    (if e ≤ m + e then 1 else -1) * ζ ^ ((m + e : Fin d) : ℕ) = ζ ^ (m : ℕ) * ζ ^ (e : ℕ) := by
  have hm := m.2; have he := e.2
  rw [← pow_add]
  by_cases hl : (m : ℕ) + e < d
  · have : ((m + e : Fin d) : ℕ) = m + e := by rw [Fin.val_add, Nat.mod_eq_of_lt hl]
    rw [if_pos (by rw [Fin.le_def, this]; omega), one_mul, this]
  · have : ((m + e : Fin d) : ℕ) = m + e - d := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [if_neg (by rw [Fin.le_def, this]; omega), this, ← h, ← pow_add]; congr 1; omega

variable [NeZero d]
instance [Nontrivial S] : Nontrivial (Poly d S) := inferInstanceAs (Nontrivial (Fin d → S))
/-- A constant. -/
def const : S →+* Poly d S where
  toFun s := of fun k => if k = 0 then s else 0
  map_one' := rfl
  map_mul' s t := ext fun k => by
    rw [mul_apply, Fintype.sum_eq_single 0] <;> simp +contextual [sign]
  map_zero' := ext fun k => by simp
  map_add' s t := ext fun k => by simp only [of_apply, Poly.add_apply]; split_ifs <;> simp
theorem const_apply (s : S) (k : Fin d) : (const s : Poly d S) k = if k = 0 then s else 0 := rfl
@[simp] theorem const_mul_apply (s : S) (a : Poly d S) (k : Fin d) : (const s * a : Poly d S) k = s * a k := by
  rw [mul_comm, mul_apply, Fintype.sum_eq_single 0] <;> simp +contextual [sign, const_apply, mul_comm]
instance algebra : Algebra S (Poly d S) where
  algebraMap := const
  commutes' _ _ := mul_comm _ _
  smul_def' s a := ext fun k => (const_mul_apply s a k).symm
theorem algebraMap_eq (s : S) : algebraMap S (Poly d S) s = const s := rfl
theorem smul_eq (s : S) (a : Poly d S) : s • a = const s * a := Algebra.smul_def s a
theorem intCast_apply (n : ℤ) (k : Fin d) : (n : Poly d S) k = if k = 0 then (n : S) else 0 := by
  rw [← map_intCast (const : S →+* Poly d S), const_apply]
theorem natCast_apply (n : ℕ) (k : Fin d) : (n : Poly d S) k = if k = 0 then (n : S) else 0 := by
  rw [← map_natCast (const : S →+* Poly d S), const_apply]
theorem intCast_mul_apply (n : ℤ) (a : Poly d S) (k : Fin d) : ((n : Poly d S) * a) k = n * a k := by
  rw [← map_intCast (const : S →+* Poly d S), const_mul_apply]
theorem map_const (φ : S →+* T) (s : S) : Poly.map φ (const s : Poly d S) = const (φ s) := ext fun k => by
  simp only [Poly.map_apply, const_apply]; split_ifs <;> simp

theorem val_const (φ : S →+* T) (ζ : T) (s : S) : val φ ζ (const s : Poly d S) = φ s := by
  rw [val, Fintype.sum_eq_single (0 : Fin d)] <;> simp +contextual [const_apply]
theorem val_mul (φ : S →+* T) {ζ : T} (h : ζ ^ d = -1) (a b : Poly d S) :
    val φ ζ (a * b) = val φ ζ a * val φ ζ b := by
  simp only [val, mul_apply, map_sum, sum_mul]
  rw [sum_comm]; simp only [mul_sum]; rw [sum_comm (s := univ) (t := univ) (f := fun m e : Fin d =>
    φ (a m) * ζ ^ (m : ℕ) * (φ (b e) * ζ ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  have := pow_wrap h m e
  rw [← show φ (sign (m + e) e) = if e ≤ m + e then 1 else -1 by unfold sign; split_ifs <;> simp] at this
  simp only [Equiv.coe_addRight, add_sub_cancel_right, map_mul]
  linear_combination (φ (a m) * φ (b e)) * this
/-- Evaluation at a root of X^d + 1. -/
def ev (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) : Poly d S →+* T where
  toFun := val φ ζ
  map_one' := by rw [← map_one (const : S →+* Poly d S), val_const, map_one]
  map_mul' := val_mul φ h
  map_zero' := by simp [val]
  map_add' a b := by simp [val, add_mul, sum_add_distrib]
theorem ev_apply (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) (a : Poly d S) :
    ev φ ζ h a = ∑ k, φ (a k) * ζ ^ (k : ℕ) := rfl
@[simp] theorem ev_const (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) (s : S) : ev φ ζ h (const s) = φ s := val_const ..
@[simp] theorem ev_mono (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) (k : Fin d) : ev φ ζ h (mono k) = ζ ^ (k : ℕ) :=
  val_mono ..
theorem ev_map (ψ : S →+* T) (φ : T →+* U) (ζ : U) (h : ζ ^ d = -1) (a : Poly d S) :
    ev φ ζ h (Poly.map ψ a) = ev (φ.comp ψ) ζ h a := rfl

theorem map_injective {φ : S →+* T} (h : Function.Injective φ) : Function.Injective (Poly.map φ : Poly d S → _) :=
  fun _ _ e => ext fun k => h (congrFun e k)
theorem map_surjective {φ : S →+* T} (h : Function.Surjective φ) : Function.Surjective (Poly.map φ : Poly d S → _) :=
  fun b => ⟨of fun k => (h (b k)).choose, ext fun k => (h (b k)).choose_spec⟩
/-- An element with integer coefficients, read in another ring: `cast ℝ a`, or `cast (ZMod q) a` for `a` modulo `q`. -/
abbrev cast (T : Type) [CommRing T] : Poly d ℤ →+* Poly d T := Poly.map (Int.castRingHom T)
theorem cast_apply (a : Poly d ℤ) (k : Fin d) : cast T a k = (a k : T) := rfl
theorem cast_injective [CharZero T] : Function.Injective (cast T : Poly d ℤ → _) := map_injective Int.cast_injective
theorem cast_zmod_surjective (q : ℕ) : Function.Surjective (cast (ZMod q) : Poly d ℤ → _) :=
  map_surjective ZMod.intCast_surjective
theorem cast_zmod_eq_zero {q : ℕ} {a : Poly d ℤ} : cast (ZMod q) a = 0 ↔ ∀ k, (q : ℤ) ∣ a k :=
  ⟨fun h k => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h k),
    fun h => ext fun k => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h k)⟩
theorem intCast_dvd {q : ℤ} {a : Poly d ℤ} : (q : Poly d ℤ) ∣ a ↔ ∀ k, q ∣ a k :=
  ⟨fun ⟨b, h⟩ k => ⟨b k, by rw [h, intCast_mul_apply]; rfl⟩, fun h => ⟨of fun k => (h k).choose, ext fun k => by
    rw [intCast_mul_apply]; exact (h k).choose_spec⟩⟩
theorem natCast_dvd {q : ℕ} {a : Poly d ℤ} : (q : Poly d ℤ) ∣ a ↔ ∀ k, (q : ℤ) ∣ a k := by
  rw [← intCast_dvd, Int.cast_natCast]

/-- The element X. -/
def X : Poly d S := of fun k => if d = 1 then -1 else if k.val = 1 then 1 else 0
@[simp] theorem ev_X (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) : ev φ ζ h X = ζ := by
  by_cases h1 : d = 1
  · subst h1; simpa [ev_apply, X] using h.symm
  · have hd : 1 < d := by have := NeZero.ne d; omega
    have : (X : Poly d S) = mono ⟨1, hd⟩ := ext fun k => by simp [X, mono, h1, Fin.ext_iff]
    rw [this, ev_mono, pow_one]
@[simp] theorem map_X (φ : S →+* T) : Poly.map φ (X : Poly d S) = X := ext fun k => by
  simp only [Poly.map_apply, X, of_apply]; split_ifs <;> simp

/-- The modulus X^d + 1. -/
noncomputable abbrev modulus (d : ℕ) (S : Type) [CommRing S] : S[X] := Polynomial.X ^ d + C 1
theorem monic_modulus : (modulus d S).Monic := monic_X_pow_add_C _ (NeZero.ne d)
omit [NeZero d] in
theorem root_pow : AdjoinRoot.root (modulus d S) ^ d = -1 := by
  have := AdjoinRoot.eval₂_root (modulus d S)
  rw [modulus, eval₂_add, eval₂_X_pow, eval₂_C, map_one] at this
  exact eq_neg_of_add_eq_zero_left this
/-- The map to the quotient of the polynomial ring. -/
noncomputable def toRoot : Poly d S →+* AdjoinRoot (modulus d S) := ev (AdjoinRoot.of _) _ root_pow
theorem toRoot_eq (a : Poly d S) : toRoot a = AdjoinRoot.mk _ (poly a) := by
  simp [poly, val, toRoot, ev_apply]
theorem toRoot_injective : Function.Injective (toRoot : Poly d S → _) := fun a b h => by
  nontriviality S using Subsingleton.elim (α := Fin d → S) a b
  rw [toRoot_eq, toRoot_eq, AdjoinRoot.mk_eq_mk] at h
  refine poly_injective (sub_eq_zero.1 (by_contra fun hne => ?_))
  refine (monic_modulus.not_dvd_of_degree_lt hne ?_) h
  rw [degree_X_pow_add_C (Nat.pos_of_neZero d)]
  exact (degree_sub_le _ _).trans_lt (max_lt (degree_poly a) (degree_poly b))
theorem X_pow_eq_mono (k : Fin d) : (X : Poly d S) ^ (k : ℕ) = mono k := toRoot_injective (by simp [toRoot])
theorem X_pow_d : (X : Poly d S) ^ d = -1 := toRoot_injective (by simp [toRoot, root_pow])
theorem X_pow_two_d : (X : Poly d S) ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, X_pow_d, neg_one_sq]
theorem isUnit_X : IsUnit (X : Poly d S) := IsUnit.of_pow_eq_one X_pow_two_d (by have := NeZero.ne d; omega)
theorem eq_sum (a : Poly d S) : a = ∑ k, const (a k) * X ^ (k : ℕ) := ext fun j => by
  rw [Poly.sum_apply, Fintype.sum_eq_single j] <;> simp +contextual [X_pow_eq_mono, mono, eq_comm]
/-- Multiplying by X^i shifts the coefficients, with a sign on those that come round. -/
theorem mul_X_pow_apply (a : Poly d S) (i k : Fin d) : (a * X ^ (i : ℕ) : Poly d S) k = sign k i * a (k - i) := by
  rw [X_pow_eq_mono, mul_apply, Fintype.sum_eq_single i] <;> simp +contextual [mono]
/-- Two ring maps that agree on the constants and on X agree. -/
theorem hom_ext {f g : Poly d S →+* T} (hc : ∀ s, f (const s) = g (const s)) (hX : f X = g X) : f = g :=
  RingHom.ext fun a => by rw [eq_sum a]; simp [hc, hX]
/-- A polynomial read in the ring. -/
noncomputable def ofPoly : S[X] →+* Poly d S := eval₂RingHom const X
@[simp] theorem ofPoly_X : ofPoly (Polynomial.X : S[X]) = (X : Poly d S) := by simp [ofPoly]
@[simp] theorem ofPoly_C (s : S) : ofPoly (C s) = (const s : Poly d S) := by simp [ofPoly]
theorem ofPoly_poly (a : Poly d S) : ofPoly (poly a) = a := by
  conv_rhs => rw [eq_sum a]
  simp [poly, val]
theorem toRoot_ofPoly (p : S[X]) : toRoot (ofPoly p : Poly d S) = AdjoinRoot.mk _ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n s => simp [← C_mul_X_pow_eq_monomial, toRoot]
theorem ofPoly_eq_zero {p : S[X]} : (ofPoly p : Poly d S) = 0 ↔ modulus d S ∣ p := by
  rw [← AdjoinRoot.mk_eq_zero, ← toRoot_ofPoly, map_eq_zero_iff _ toRoot_injective]
theorem poly_ofPoly {p : S[X]} (h : p.degree < d) : poly (ofPoly p : Poly d S) = p := by
  have e : poly (of fun k : Fin d => p.coeff k) = p := Polynomial.ext fun n => by
    rw [coeff_poly]; split_ifs with hn
    · rfl
    · exact ((degree_lt_iff_coeff_zero _ _).1 h n (by omega)).symm
  rw [← e, ofPoly_poly]
theorem ofPoly_apply {p : S[X]} (h : p.degree < d) (k : Fin d) : (ofPoly p : Poly d S) k = p.coeff k := by
  conv_rhs => rw [← poly_ofPoly h, coeff_poly, dif_pos k.2]
theorem ev_ofPoly (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) (p : S[X]) : ev φ ζ h (ofPoly p) = p.eval₂ φ ζ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, eval₂_add]
  | monomial n s => simp [← C_mul_X_pow_eq_monomial, eval₂_mul]
/-- The ring is S[X]/(X^d + 1). -/
noncomputable def equivRoot : Poly d S ≃+* AdjoinRoot (modulus d S) :=
  RingEquiv.ofBijective toRoot ⟨toRoot_injective, fun y => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y; exact ⟨_, toRoot_ofPoly p⟩⟩

/-! ## Automorphisms -/
theorem X_pow_pow {g : ℕ} (hg : Odd g) : ((X : Poly d S) ^ g) ^ d = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, X_pow_d, hg.neg_one_pow]
/-- The map X ↦ X^g, for odd g. -/
def aut (g : ℕ) (hg : Odd g) : Poly d S →+* Poly d S := ev const (X ^ g) (X_pow_pow hg)
@[simp] theorem aut_X {g : ℕ} (hg : Odd g) : aut g hg (X : Poly d S) = X ^ g := ev_X ..
@[simp] theorem aut_const {g : ℕ} (hg : Odd g) (s : S) : aut g hg (const s : Poly d S) = const s := ev_const ..
theorem aut_aut {g h : ℕ} (hg : Odd g) (hh : Odd h) (a : Poly d S) : aut g hg (aut h hh a) = aut (g * h) (hg.mul hh) a :=
  RingHom.congr_fun (hom_ext (f := (aut g hg).comp (aut h hh)) (by simp) (by simp [pow_mul])) a
theorem aut_congr {g h : ℕ} (hg : Odd g) (hh : Odd h) (e : g ≡ h [MOD 2 * d]) : (aut g hg : Poly d S →+* _) = aut h hh :=
  hom_ext (by simp) (by
    rw [aut_X, aut_X, ← Nat.mod_add_div g (2 * d), ← Nat.mod_add_div h (2 * d), pow_add, pow_add, pow_mul _ (2 * d),
      pow_mul _ (2 * d), X_pow_two_d, one_pow, one_pow, e])
theorem aut_one (a : Poly d S) : aut 1 odd_one a = a :=
  RingHom.congr_fun (hom_ext (f := aut 1 odd_one) (g := RingHom.id _) (by simp) (by simp)) a
theorem map_aut (φ : S →+* T) {g : ℕ} (hg : Odd g) (a : Poly d S) : Poly.map φ (aut g hg a) = aut g hg (Poly.map φ a) :=
  RingHom.congr_fun (hom_ext (f := (Poly.map φ).comp (aut g hg)) (g := (aut g hg).comp (Poly.map φ))
    (by simp [map_const]) (by simp)) a
theorem ev_aut (φ : S →+* T) (ζ : T) (h : ζ ^ d = -1) {g : ℕ} (hg : Odd g) (h' : (ζ ^ g) ^ d = -1) (a : Poly d S) :
    ev φ ζ h (aut g hg a) = ev φ (ζ ^ g) h' a :=
  RingHom.congr_fun (hom_ext (f := (ev φ ζ h).comp (aut g hg)) (by simp) (by simp)) a
theorem odd_conj : Odd (2 * d - 1) := ⟨d - 1, by have := NeZero.ne d; omega⟩
/-- Conjugation, X ↦ X⁻¹. -/
def conj : Poly d S →+* Poly d S := aut (2 * d - 1) odd_conj
theorem conj_X_mul : conj (X : Poly d S) * X = 1 := by
  rw [conj, aut_X, ← pow_succ, Nat.sub_add_cancel (by have := NeZero.ne d; omega), X_pow_two_d]

/-! ## The matrix of a multiplication -/
/-- The matrix of multiplication by `x` on coefficients. -/
def mulMat (x : Poly d S) : Matrix (Fin d) (Fin d) S := Matrix.of fun u v => sign u v * x (u - v)
omit [NeZero d] in
theorem mulMat_mulVec (x y : Poly d S) : mulMat x *ᵥ (fun k => y k) = fun k => (x * y) k := funext fun u => by
  simp [mulMat, Matrix.mulVec, dotProduct, mul_apply, mul_assoc]
theorem mulMat_apply (x : Poly d S) (u v : Fin d) : mulMat x u v = (x * X ^ (v : ℕ) : Poly d S) u :=
  (mul_X_pow_apply ..).symm
theorem mulMat_mul (x y : Poly d S) : mulMat (x * y) = mulMat x * mulMat y := by
  ext u v
  rw [mulMat_apply, mul_assoc, ← congrFun (mulMat_mulVec x (y * X ^ (v : ℕ))) u]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, mulMat_apply y]
theorem mulMat_const (s : S) : mulMat (const s : Poly d S) = Matrix.diagonal fun _ => s := by
  ext u v
  rw [mulMat_apply, const_mul_apply, X_pow_eq_mono, mono_apply, Matrix.diagonal_apply]; split_ifs <;> simp
theorem mulMat_map (φ : S →+* T) (x : Poly d S) : mulMat (Poly.map φ x) = (mulMat x).map φ := by
  ext u v; simp only [mulMat, Matrix.of_apply, Matrix.map_apply, Poly.map_apply, map_mul, sign]; split_ifs <;> simp
/-- The algebraic norm: the determinant of multiplication by `x`. -/
def nm (x : Poly d S) : S := (mulMat x).det
theorem nm_mul (x y : Poly d S) : nm (x * y) = nm x * nm y := by simp [nm, mulMat_mul]
theorem nm_const (s : S) : nm (const s : Poly d S) = s ^ d := by simp [nm, mulMat_const]
theorem nm_one : nm (1 : Poly d S) = 1 := by rw [← map_one const, nm_const, one_pow]
theorem nm_intCast (n : ℤ) : nm (n : Poly d S) = (n : S) ^ d := by rw [← map_intCast (const : S →+* Poly d S), nm_const]
theorem nm_natCast (n : ℕ) : nm (n : Poly d S) = (n : S) ^ d := by rw [← map_natCast (const : S →+* Poly d S), nm_const]
theorem nm_map (φ : S →+* T) (x : Poly d S) : nm (Poly.map φ x) = φ (nm x) := by
  rw [nm, nm, mulMat_map, RingHom.map_det]; rfl
theorem nm_pow (x : Poly d S) (n : ℕ) : nm (x ^ n) = nm x ^ n := by
  induction n with
  | zero => simp [nm_one]
  | succ n ih => rw [pow_succ, nm_mul, ih, pow_succ]

/-! ## Degree a power of two -/
omit [NeZero d] in
theorem modulus_eq_cyclotomic [h : Pow2 d] : modulus d S = cyclotomic (2 * d) S := by
  obtain ⟨k, rfl⟩ := h.out
  rw [← pow_succ', cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]; simp [sum_range_succ, modulus, add_comm]
/-- Z[X]/(X^d + 1) is a domain when d is a power of two. -/
instance isDomain [Pow2 d] : IsDomain (Poly d ℤ) :=
  have : IsDomain (AdjoinRoot (modulus d ℤ)) := AdjoinRoot.isDomain_of_prime (by
    rw [modulus_eq_cyclotomic]; exact (cyclotomic.irreducible (by have := NeZero.ne d; omega)).prime)
  toRoot_injective.isDomain _
/-- Multiplication by a nonzero element is nonsingular. -/
theorem nm_ne_zero [Pow2 d] {x : Poly d ℤ} (hx : x ≠ 0) : nm x ≠ 0 := fun h => by
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have : x * of v = 0 := ext fun k => by rw [← congrFun (mulMat_mulVec x (of v)) k]; exact congrFun e k
  exact hv ((mul_eq_zero.1 this).resolve_left hx)
end Ring
end Vrf.Math
