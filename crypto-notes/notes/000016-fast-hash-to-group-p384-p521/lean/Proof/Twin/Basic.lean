import Proof.Constants
import Proof.Standard
import Proof.Derive.Count
import Spec.Points
import Theorems.Rfc9380.Field

/-! # The curves of Spec and of the proofs

The proofs work over ZMod p with Mathlib's points. A `Twin` identifies the fields and the groups. -/
namespace HashToGroup
open NistP
open Standards hiding Pt IsAff coords
open HashToGroup.Proof (Consts ConstsFourth root toPt Reps xOf yOf)
open Rfc9380 (CMOV)
open scoped Classical

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

structure Twin (E : Weierstrass (GF p)) [E.Smooth] (C : HashToGroup.Proof.Curve) where
  φ : GF p ≃+* C.F
  ψ : E.Point ≃+ C.Point
  p_eq : C.p = p
  val_φ : ∀ x, (φ x).val = x.val
  φ_b : φ E.b = C.b
  isAff : ∀ x y h, IsAff (ψ ⟨some (x, y), h⟩) (φ x) (φ y)

variable {E : Weierstrass (GF p)}

noncomputable def Twin.ofGF [E.Smooth] (ha h4 h3 n hn odd) : Twin E (.ofGF E ha h4 h3 n hn odd) where
  φ := GF.equivZMod
  ψ := HashToGroup.Proof.Curve.pointEquiv E ha h4 h3 n hn odd
  p_eq := rfl
  val_φ x := ZMod.val_cast_of_lt x.val_lt
  φ_b := rfl
  isAff _ _ h := HashToGroup.Proof.Curve.isAff_pointEquiv E ha h4 h3 n hn odd h

/-- The twin of an admissible curve. -/
noncomputable abbrev curve (E : Weierstrass (GF p)) [h : Admissible E] : HashToGroup.Proof.Curve :=
  .ofGF E h.a_eq (by have := h.p_mod; omega) (by have := h.p_mod; omega) (N E) rfl (Nat.odd_iff.1 h.odd_order)

noncomputable def twin (E : Weierstrass (GF p)) [Admissible E] : Twin E (curve E) := .ofGF ..

noncomputable def twin384 : Twin E384 HashToGroup.Proof.P384 := by unfold HashToGroup.Proof.P384; exact .ofGF ..
noncomputable def twin521 : Twin E521 HashToGroup.Proof.P521 := by unfold HashToGroup.Proof.P521; exact .ofGF ..

namespace Twin
variable [E.Smooth] {C : HashToGroup.Proof.Curve} (T : Twin E C) (k : Consts C)

/-- The identification on pairs and triples. -/
def φ₂ : GF p × GF p ≃ C.F × C.F := T.φ.toEquiv.prodCongr T.φ.toEquiv
def φ₃ : Triple p ≃ C.F × C.F × C.F := T.φ.toEquiv.prodCongr T.φ₂

@[simp] theorem φ₂_mk (x y) : T.φ₂ (x, y) = (T.φ x, T.φ y) := rfl
@[simp] theorem φ₃_mk (x y z) : T.φ₃ (x, y, z) = (T.φ x, T.φ y, T.φ z) := rfl

include T in
theorem n_eq : C.n = N E := C.card_eq.symm.trans (Nat.card_congr T.ψ.toEquiv).symm

include T in
theorem trace_eq : HashToGroup.Proof.trace C = τ E := by rw [HashToGroup.Proof.trace, τ, T.n_eq, T.p_eq]

/-- Numerals of `GF p` as Spec writes them. -/
@[simp] theorem φ_numeral (n : ℕ) [n.AtLeastTwo] :
    T.φ (no_index (@OfNat.ofNat _ n GF.instOfNat)) = OfNat.ofNat n := map_natCast T.φ n

@[simp] theorem φ_CMOV (a b : GF p) (c : Bool) : T.φ (CMOV a b c) = if c then T.φ b else T.φ a := by
  cases c <;> rfl

@[simp] theorem φ_CNEG (a : GF p) (c : Bool) : T.φ (CNEG a c) = if c then -T.φ a else T.φ a := by
  rw [CNEG, φ_CMOV, map_neg]

@[simp] theorem φ_g (x : GF p) : T.φ (g E x) = HashToGroup.Proof.g C (T.φ x) := by
  simp [g, HashToGroup.Proof.g, T.φ_b, sub_eq_add_neg]

@[simp] theorem φ_SQRT (A : GF p) : T.φ (SQRT A).2 = root (T.φ A) := by simp [SQRT, root, T.p_eq]

theorem eq_iff (a b : GF p) : a = b ↔ T.φ a = T.φ b := T.φ.injective.eq_iff.symm

theorem SQRT_iff (A : GF p) : (SQRT A).1 ↔ root (T.φ A) ^ 2 = T.φ A := by
  rw [← φ_SQRT, ← map_pow, ← T.eq_iff]; exact decide_eq_true_iff

theorem odd_iff (a : GF p) : odd a ↔ HashToGroup.Proof.odd (T.φ a) := by
  rw [HashToGroup.Proof.odd, T.val_φ]; exact decide_eq_true_iff

theorem isSquare_iff (a : GF p) : IsSquare a ↔ IsSquare (T.φ a) :=
  ⟨fun h => h.map T.φ, fun h => by simpa using h.map T.φ.symm⟩

theorem IS_SQUARE_iff (a : GF p) : IS_SQUARE a ↔ IsSquare (T.φ a) :=
  have : Fact (3 < p) := ⟨T.p_eq ▸ C.three_lt_p⟩
  Rfc9380.is_square_iff.trans (T.isSquare_iff a)

theorem φ_ETA : T.φ (ETA E) = k.eta := by simp [k.eq_byRule, ETA, Consts.byRule, T.φ_b]
theorem φ_X0 : T.φ (X0 E) = k.x0 := by simp [X0, T.φ_ETA k, T.φ_b, ← k.x0_eq, C.two_ne_zero']
theorem φ_X1 : T.φ (X1 E) = k.x1 := by simp [X1, T.φ_ETA k, T.φ_X0 k, Consts.x1]

theorem good_iff (s : GF p) : IS_SQUARE (g E (X0 E - ETA E * s ^ 2)) ↔ k.good (T.φ s) := by
  simp [T.IS_SQUARE_iff, T.φ_ETA k, T.φ_X0 k, Consts.good]

/-! ## Points -/

theorem ψ_none (h) : T.ψ ⟨none, h⟩ = 0 := map_zero T.ψ

theorem xOf_ψ (x y h) : xOf (T.ψ ⟨some (x, y), h⟩) = T.φ x := (HashToGroup.Proof.IsAff.xOf_eq (T.isAff x y h)).1
theorem yOf_ψ (x y h) : yOf (T.ψ ⟨some (x, y), h⟩) = T.φ y := (HashToGroup.Proof.IsAff.xOf_eq (T.isAff x y h)).2
theorem ψ_ne_zero (xy h) : T.ψ ⟨some xy, h⟩ ≠ 0 := (T.isAff xy.1 xy.2 h).ne_zero

theorem isAff_iff (P : E.Point) (x y) : IsAff (T.ψ P) (T.φ x) (T.φ y) ↔ P.1 = some (x, y) := by
  obtain ⟨_ | ⟨x', y'⟩, h⟩ := P
  · exact ⟨fun e => absurd (T.ψ_none h) e.ne_zero, nofun⟩
  · refine ⟨fun e => ?_, fun e => by cases e; exact T.isAff ..⟩
    obtain ⟨e1, e2⟩ := HashToGroup.Proof.IsAff.xOf_eq e
    rw [xOf_ψ] at e1; rw [yOf_ψ] at e2
    exact congrArg some (Prod.ext (T.φ.injective e1) (T.φ.injective e2))

theorem reps_iff (S : Triple p) (P : E.Point) : Represents E S P ↔ Reps (T.ψ P) (T.φ₃ S) := by
  obtain ⟨X, Y, Z⟩ := S
  obtain ⟨_ | ⟨x, y⟩, h⟩ := P
  · simp only [Represents, Reps, Rep.proj, ψ_none, φ₃_mk, map_eq_zero, ne_eq, true_and]
    exact ⟨fun e => .inl ⟨e.2.1, e.1, e.2.2⟩, fun e => e.elim (fun e => ⟨e.2.1, e.1, e.2.2⟩)
      fun ⟨_, _, e, _⟩ => absurd rfl e.ne_zero⟩
  · simp only [Represents, Reps, Rep.proj, φ₃_mk, map_eq_zero, ne_eq, T.ψ_ne_zero, false_and, false_or]
    refine ⟨fun e => ⟨_, _, T.isAff x y h, e.2.2, by rw [e.1, map_mul], by rw [e.2.1, map_mul]⟩, fun ⟨x', y', e, hZ, hX, hY⟩ => ?_⟩
    obtain ⟨rfl, rfl⟩ := HashToGroup.Proof.IsAff.xOf_eq e
    rw [xOf_ψ, ← map_mul] at hX; rw [yOf_ψ, ← map_mul] at hY
    exact ⟨T.φ.injective hX, T.φ.injective hY, hZ⟩

omit T k in
theorem _root_.HashToGroup.Represents.affine_eq {S : Triple p} {P : E.Point} (h : Represents E S P) : affine S = P.1 := by
  obtain ⟨X, Y, Z⟩ := S
  obtain ⟨_ | ⟨x, y⟩, hP⟩ := P
  · exact if_pos h.2.2
  · obtain ⟨rfl, rfl, hZ⟩ := h
    simp [affine, hZ]

omit T k in
theorem _root_.HashToGroup.Represents.point_eq {S : Triple p} {P : E.Point} (h : Represents E S P) : point E S = P := by
  simp only [point, toPoint, h.affine_eq, P.2, dite_true]

/-- A valid triple represents the same point on both sides. -/
theorem ψ_point {S : Triple p} {Q : C.Point} (h : Reps Q (T.φ₃ S)) : T.ψ (point E S) = Q ∧ Represents E S (point E S) := by
  obtain ⟨P, rfl⟩ := T.ψ.surjective Q
  have := (T.reps_iff S P).2 h
  rw [this.point_eq]; exact ⟨rfl, this⟩

theorem isP0_iff (P : E.Point) : k.IsP0 (T.ψ P) ∧ P ≠ 0 ↔ P.1 = some (P0 E) := by
  obtain ⟨_ | ⟨x, y⟩, h⟩ := P
  · exact ⟨fun e => absurd rfl e.2, nofun⟩
  · have e := HashToGroup.Proof.yOf_sq (T.ψ_ne_zero _ h)
    have : (⟨some (x, y), h⟩ : E.Point) ≠ 0 := nofun
    rw [Consts.IsP0, ← e]
    simp only [xOf_ψ, yOf_ψ, P0, Option.some.injEq, Prod.mk.injEq, T.eq_iff x, T.eq_iff y, φ_SQRT,
      map_pow, T.φ_ETA k, T.φ_X0 k, ne_eq, this, not_false_iff, and_true]
    exact and_congr_right fun e => by rw [e, k.g_x0, eq_comm]

end Twin
end HashToGroup
