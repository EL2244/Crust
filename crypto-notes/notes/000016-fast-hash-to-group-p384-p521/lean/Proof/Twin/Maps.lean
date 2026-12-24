import Proof.Instances
import Proof.Game.Simulators
import Proof.FourthRoot.Inverse
import Proof.Twin.Basic

/-! # Each function of Spec equals its counterpart over ZMod p -/
namespace HashToGroup.Twin
open NistP
open Standards hiding Pt IsAff coords
open HashToGroup.Proof (Consts ConstsFourth root toPt Reps xOf yOf nested addProj)
open scoped Classical

variable {p : ℕ} [NeZero p] [GF.OddPrime p] {E : Weierstrass (GF p)} [E.Smooth] {C : HashToGroup.Proof.Curve}
  (T : Twin E C) (k : Consts C)

theorem SQRT_fst (A : GF p) : (SQRT A).1 = decide (root (T.φ A) ^ 2 = T.φ A) := by
  rw [Bool.eq_iff_iff, T.SQRT_iff, decide_eq_true_iff]
theorem IS_SQUARE_eq (A : GF p) : IS_SQUARE A = decide (IsSquare (T.φ A)) := by
  rw [Bool.eq_iff_iff, T.IS_SQUARE_iff, decide_eq_true_iff]
theorem odd_eq (a : GF p) : odd a = decide (HashToGroup.Proof.odd (T.φ a)) := by
  rw [Bool.eq_iff_iff, T.odd_iff, decide_eq_true_iff]
theorem φ₂_CMOV (a b : GF p × GF p) (c : Bool) : T.φ₂ (Rfc9380.CMOV a b c) = if c then T.φ₂ b else T.φ₂ a := by
  cases c <;> rfl
theorem CMOV_bool (a b c : Bool) : Rfc9380.CMOV a b c = if c then b else a := by cases c <;> rfl
theorem decide_eq (a b : GF p) : decide (a = b) = decide (T.φ a = T.φ b) := by simp only [T.eq_iff a b]

/-- Moves φ inwards and turns the flags into propositions. -/
macro "twin " T:term:max k:term:max " [" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$defs,*, φ₂_mk, φ₃_mk, φ_CMOV, φ₂_CMOV, CMOV_bool, φ_CNEG, φ_g, φ_SQRT, φ_numeral, SQRT_fst $T,
    IS_SQUARE_eq $T, odd_eq $T, decide_eq $T, φ_ETA $T $k, φ_X0 $T $k, φ_X1 $T $k, φ_b, map_add, map_sub, map_mul, map_neg,
    map_pow, map_div₀, map_zero, map_one, apply_ite (Twin.φ $T), Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, p_eq $T])

theorem mix_eq (h) : T.φ₂ (mix h) = HashToGroup.Proof.mix (T.φ₂ h) := by
  obtain ⟨a, b⟩ := h; simp [mix, HashToGroup.Proof.mix]
theorem unmix_eq (h) : T.φ₂ (unmix h) = HashToGroup.Proof.unmix (T.φ₂ h) := by
  obtain ⟨a, b⟩ := h; simp [unmix, HashToGroup.Proof.unmix]

theorem formB_eq (s t) : T.φ₃ (formB E (s, t)) = k.codeCore (T.φ s) (T.φ t) := by
  twin T k [formB, lines, Consts.codeCore, Consts.good]
  grind

theorem formA_eq (s t) : T.φ₃ (formA E (s, t)) = k.twoRootForm (T.φ s) (T.φ t) := by
  twin T k [formA, Consts.twoRootForm, mul_neg, ← sub_eq_add_neg]
  grind

theorem formC_eq (s t) : T.φ₂ (formC E (s, t)) = k.affineForm (T.φ s) (T.φ t) := by
  twin T k [formC, Consts.affineForm, Consts.good]
  have e (a d : C.F) (n : ℕ) : (a * d ^ 2) ^ n = (a * d * d) ^ n := by ring
  by_cases h : IsSquare (HashToGroup.Proof.g C (k.x0 - k.eta * T.φ s ^ 2)) <;>
    simp only [h, ite_true, ite_false, and_comm (a := HashToGroup.Proof.odd _), pow_eq_zero_iff two_ne_zero, ite_not, e,
      ← mul_assoc]

theorem formC'_eq (s t) : T.φ₂ (formC' E (s, t)) = k.gcdForm (T.φ s) (T.φ t) := by
  twin T k [formC', Consts.gcdForm]
  have e (a b c : C.F) : a * b * c * b * c = a * (b * c) ^ 2 := by ring
  have e' (a b c d D : C.F) : a * b * c * d / D = D⁻¹ * a * b * c * d := by ring
  simp only [and_comm (a := HashToGroup.Proof.odd _), e, e']

theorem formD_eq (s t) : T.φ₂ (formD E (s, t)) = k.xOnlyForm' (T.φ s) (T.φ t) := by
  twin T k [formD, Consts.xOnlyForm', Consts.good]
  by_cases h : IsSquare (HashToGroup.Proof.g C (k.x0 - k.eta * T.φ s ^ 2)) <;> simp [h] <;> split_ifs <;> rfl

theorem ψ_formB (st) : T.ψ (point E (formB E st)) = k.mapCore (T.φ₂ st) ∧ Represents E (formB E st) (point E (formB E st)) :=
  T.ψ_point (T.formB_eq k .. ▸ k.codeCore_reps ..)

theorem ψ_onPairs (h) : T.ψ (onPairs E h) = k.mapMixed (T.φ₂ h) := by
  rw [onPairs, (T.ψ_formB k _).1, mix_eq, Consts.mapMixed]

theorem TRY_eq (P h c z) : (TRY E P (c, z)).map T.φ₂ = k.trySpec (T.ψ ⟨some P, h⟩) (c, T.φ z) := by
  obtain ⟨x, y⟩ := P
  cases c <;>
    twin T k [TRY, Consts.trySpec, xOf_ψ, yOf_ψ, apply_ite (Option.map _), Option.map_some, Option.map_none, ne_eq,
      T.eq_iff _ 0, Bool.false_eq_true, ite_false, ite_true] <;>
    grind

theorem TRY3_eq (hp : p % 8 = 7) (P h c z) :
    (TRY3 E P (c, z)).map T.φ₂ = k.sampleCore3 (T.ψ ⟨some P, h⟩) (c, T.φ z) := by
  have e := k.trySpec_eq (T.p_eq ▸ hp) (T.ψ_ne_zero P h)
  have hP0 : P = P0 E ↔ k.IsP0 (T.ψ ⟨some P, h⟩) := by
    have := T.isP0_iff k ⟨some P, h⟩
    have h0 : (⟨some P, h⟩ : E.Point) ≠ 0 := nofun
    simpa [h0] using this.symm
  match c with
  | 0 => exact (T.TRY_eq k P h ..).trans (e _)
  | 1 => exact (T.TRY_eq k P h ..).trans (e _)
  | 2 => simp [TRY3, Consts.sampleCore3, hP0, apply_ite (Option.map _), ← T.good_iff k]

/-! ## The fourth-root map -/
section
open FourthRoot
variable (k : ConstsFourth C) (h2 : IsSquare k.sqrt2)

theorem ROOT_eq (s q : GF p) : T.φ₂ (ROOT s q).2 = nested (T.φ s) (T.φ q) := by simp [ROOT, nested, T.p_eq]

theorem ROOT_fst (s q : GF p) : (ROOT s q).1 = decide ((nested (T.φ s) (T.φ q)).1 ^ 2 = T.φ s) := by
  simp only [ROOT, T.decide_eq, nested, map_pow, map_mul, T.p_eq]

theorem ADD_eq (S S' : Triple p) : T.φ₃ (ADD E S S') = addProj (T.φ₃ S) (T.φ₃ S') := by
  obtain ⟨_, _, _⟩ := S; obtain ⟨_, _, _⟩ := S'
  simp only [ADD, addProj, φ₃_mk, map_add, map_sub, map_mul, φ_numeral, T.φ_b, mul_sub]

include h2 in
theorem φ_constants : T.φ (FourthRoot.B E) = k.B ∧ T.φ (BINV E) = k.Binv ∧ T.φ (K E) = k.K ∧ T.φ SQRT2 = k.sqrt2 := by
  rw [k.eq_byRule h2]
  simp [FourthRoot.B, BINV, K, SQRT2, ConstsFourth.byRule, T.φ_b, root, T.p_eq]

include h2 in
theorem second_eq (s : GF p) (sign : Bool) :
    let zr := nested (T.φ s) (k.q (T.φ s))
    (second E s sign).1 = decide (zr.1 ^ 2 = T.φ s) ∧ T.φ (second E s sign).2.1 = zr.1 ∧
      T.φ₃ (second E s sign).2.2 = k.second (zr.1 ^ 2 = T.φ s) (T.φ s) zr.1 (if sign then -zr.2 else zr.2) := by
  obtain ⟨hP0, hI, hK, hS⟩ := T.φ_constants k h2
  have hz (s q : GF p) : T.φ (ROOT s q).2.1 = (nested (T.φ s) (T.φ q)).1 := congrArg Prod.fst (T.ROOT_eq s q)
  have hr (s q : GF p) : T.φ (ROOT s q).2.2 = (nested (T.φ s) (T.φ q)).2 := congrArg Prod.snd (T.ROOT_eq s q)
  twin T k.toConsts [second, ConstsFourth.second, ConstsFourth.q, T.ROOT_fst, hz, hr, hP0, hI, hK, hS]
  and_intros <;> first | trivial | congr

include h2 in
theorem points_eq (u v : GF p) :
    T.φ₃ (points E (u, v)).1 = (k.parts (T.φ u) (T.φ v)).1 ∧ T.φ₃ (points E (u, v)).2 = (k.parts (T.φ u) (T.φ v)).2 := by
  have := T.second_eq k h2
  simp only [forall_and] at this
  twin T k.toConsts [points, ConstsFourth.parts, ConstsFourth.first, this.1, this.2.1, this.2.2]
  and_intros <;> first | trivial | congr

include h2 in
theorem MAP_eq (u v : GF p) : T.φ₃ (MAP E (u, v)) = k.codeFourth (T.φ u) (T.φ v) := by
  rw [ConstsFourth.codeFourth, ← (T.points_eq k h2 u v).1, ← (T.points_eq k h2 u v).2, ← ADD_eq]; rfl

include h2 in
theorem ψ_fourthRoot (uv) : T.ψ (FourthRoot.onPairs E uv) = k.mapFourth (T.φ₂ uv) :=
  (T.ψ_point (T.MAP_eq k h2 .. ▸ k.codeFourth_reps ..)).1

include h2 in
theorem fourthRoot_TRY_eq (P : E.Point) (s bit) :
    (FourthRoot.TRY E P.1 (s, bit)).map T.φ₂ = k.sampleFourth (T.ψ P) (T.φ s, bit) := by
  by_cases hs : s = 0
  · simp [FourthRoot.TRY, ConstsFourth.sampleFourth, hs]
  have hs' : T.φ s ≠ 0 := (map_ne_zero _).2 hs
  obtain ⟨e1, e2, e3⟩ := T.second_eq k h2 s bit
  have hr : Reps (k.secondPt (T.φ s) bit) (T.φ₃ (second E s bit).2.2) := by
    obtain ⟨z1, z2, -⟩ := k.z_sq hs'
    have z3 := (HashToGroup.Proof.nested_spec k.p_mod hs' (k.q_ne_zero (T.φ s))).2.1
    rw [e3, ConstsFourth.secondPt]
    exact k.second_reps hs' (by grind) (by split <;> simpa using z3)
  obtain ⟨h3, h4⟩ := T.ψ_point hr
  have hQ : E.add P.1 (Weierstrass.neg (affine (second E s bit).2.2)) = (P - point E (second E s bit).2.2).1 := by
    rw [h4.affine_eq, sub_eq_add_neg]; rfl
  simp only [FourthRoot.TRY, ConstsFourth.sampleFourth, hQ, ← h3, ← map_sub]
  obtain ⟨_ | ⟨x, y⟩, h⟩ := P - point E (second E s bit).2.2
  · simp [hs, ψ_none]
  · twin T k.toConsts [xOf_ψ, yOf_ψ, ψ_ne_zero, hs, hs', e1, ← e2, guard, ne_eq, not_false_iff, ite_true, false_or,
      Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.map_bind, Function.comp_def, Option.map_some, HashToGroup.Proof.root_sq_iff, Consts.rootPar, T.eq_iff _ 0]
    generalize (if T.φ (second E s bit).2.1 ^ 2 = T.φ s then (T.φ x - k.x0) / k.eta else k.eta / (k.x1 - T.φ x)) = U
    by_cases a : IsSquare U <;> by_cases b : U = 0 ∧ bit = true <;> by_cases c : HashToGroup.Proof.odd (root U) <;>
      cases bit <;> simp_all [failure]

end
end HashToGroup.Twin
