import Proof.General
import Proof.Claims.Derive
import Proof.Twin.Distance

/-! # Preimages of points, and the inverse on field elements -/
namespace HashToGroup
open NistP
open Standards hiding Pt IsAff coords
open Sp800186
open HashToGroup.Proof (Consts root xOf yOf fibre k384 k521)
open scoped Classical

variable {p : ℕ} [NeZero p] [GF.OddPrime p]

namespace Twin
variable {E : Weierstrass (GF p)} [E.Smooth] {C : HashToGroup.Proof.Curve} (T : Twin E C) (k : Consts C)

theorem preimages_onPairs (P : E.Point) : preimages (onPairs E) P = fibre k.mapMixed (T.ψ P) :=
  preimages_congr T.φ₂ T.ψ.toEquiv (T.ψ_onPairs k) P

include T in
theorem bad_eq : {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard = k.bad :=
  ncard_congr T.φ.toEquiv fun s => by
    simp [T.isSquare_iff, T.φ_ETA k, T.φ_X0 k, Consts.good]

theorem not_isP0 {P : E.Point} (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E)) : T.ψ P ≠ 0 ∧ ¬k.IsP0 (T.ψ P) :=
  ⟨(map_ne_zero_iff _ T.ψ.injective).2 h0, fun e => hP0 ((T.isP0_iff k P).1 ⟨e, h0⟩)⟩

theorem affine_formB_iff (P h st) : affine (formB E st) = some P ↔ k.mapCore (T.φ₂ st) = T.ψ ⟨some P, h⟩ := by
  obtain ⟨e, r⟩ := T.ψ_formB k st
  rw [r.affine_eq, ← e, T.ψ.injective.eq_iff, Subtype.ext_iff]

/-- The coins of TRY. -/
def coin (α : Type) : α × GF p ≃ α × C.F := (Equiv.refl α).prodCongr T.φ.toEquiv

theorem TRY_sampleCore (hp : p % 8 = 7) (P h c) : (TRY E P c).map T.φ₂ = k.sampleCore (T.ψ ⟨some P, h⟩) (T.coin _ c) :=
  (T.TRY_eq k P h c.1 c.2).trans (k.trySpec_eq (T.p_eq ▸ hp) (T.ψ_ne_zero P h) _)

theorem success_TRY (hp : p % 8 = 7) (P h) :
    success (TRY E P) = ((Finset.univ.filter fun c => (k.sampleMixed (T.ψ ⟨some P, h⟩) c).isSome).card : ℝ) / (2 * C.p) := by
  rw [k.card_sampleMixed, success_congr (T.coin _) (a' := k.sampleCore (T.ψ ⟨some P, h⟩)) fun c => by rw [← T.TRY_sampleCore k hp P h, Option.isSome_map]]
  simp

include T k in
theorem count (hp : p % 8 = 7) (x y : GF p) (h : E.OnCurve (some (x, y))) :
    let bad := {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard
    let parity (y0 : GF p) := if IS_SQUARE y0 then (p + 1) / 2 else (p - 1) / 2
    let W₁ := (x - X0 E) / ETA E
    let W₂ := ETA E / (X1 E - x)
    let s₂ := CNEG (SQRT W₂).2 (!odd (SQRT W₂).2)
    preimages (onPairs E) ⟨some (x, y), h⟩ =
      (if IS_SQUARE W₁ ∧ W₁ ≠ 0 then bad else parity y) + (if IS_SQUARE W₂ then bad else parity (y * W₂ * s₂)) +
        if (x, y) = P0 E then bad else 0 := by
  replace hp : C.p % 8 = 7 := T.p_eq ▸ hp
  have h0 := T.ψ_ne_zero _ h
  have hP0 : (x, y) = P0 E ↔ (T.φ x - k.x0) / k.eta = 0 ∧ IsSquare (T.φ y) := by
    have := T.isP0_iff k ⟨_, h⟩
    simp only [Consts.IsP0, T.xOf_ψ, T.yOf_ψ, HashToGroup.Proof.root_sq_eq_iff hp, Option.some.injEq] at this
    rw [← this, div_eq_zero_iff, or_iff_left k.eta_ne_zero, sub_eq_zero, and_iff_left nofun]
  have hW := k.otherW_ne_zero h0
  have hy := HashToGroup.Proof.yOf_ne_zero h0
  simp only [T.preimages_onPairs k, k.fibre_mapMixed, k.fibre_mapCore h0, Consts.direct, Consts.other, T.bad_eq k,
    HashToGroup.Proof.root_sq_eq_iff hp, T.xOf_ψ, T.yOf_ψ, T.IS_SQUARE_iff, ne_eq, T.eq_iff _ 0, map_div₀, map_sub, map_mul,
    map_zero, T.φ_ETA k, T.φ_X0 k, T.φ_X1 k, T.φ_CNEG, T.φ_SQRT, T.odd_eq, Bool.not_eq_true', decide_eq_false_iff_not, T.p_eq] at hW hy ⊢
  simp only [hP0]
  generalize k.eta / (k.x1 - T.φ x) = W at *
  have hs : (if ¬HashToGroup.Proof.odd (root W) then -root W else root W) = Consts.rootPar W True := by
    simp only [Consts.rootPar, iff_true, ite_not]
  have (hW' : ¬IsSquare W) : IsSquare (T.φ y * W * Consts.rootPar W True) ↔ ¬IsSquare (T.φ y * Consts.rootPar W True ^ 3) := by
    have e : Consts.rootPar W True ^ 2 = -W := (HashToGroup.Proof.rootPar_sq _).trans (if_neg hW')
    have : Consts.rootPar W True ≠ 0 := fun z => hW (by simpa [z] using e)
    rw [← HashToGroup.Proof.isSquare_neg_iff (mul_ne_zero hy (pow_ne_zero _ this)), pow_succ, e]; congr! 1; ring
  rw [hs]
  grind

end Twin

namespace Claim
variable (E : Weierstrass (GF p)) [Admissible E]

theorem not_good : (2 * {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard : ℤ) = p - 1 + 2 * τ E := by
  rw [(twin E).bad_eq (.byRule _), ← (twin E).trace_eq]; exact Consts.bad_eq _

theorem count (x y : GF p) (h : E.OnCurve (some (x, y))) :
    let bad := {s | ¬IsSquare (g E (X0 E - ETA E * s ^ 2))}.ncard
    let parity (y0 : GF p) := if IS_SQUARE y0 then (p + 1) / 2 else (p - 1) / 2
    let W₁ := (x - X0 E) / ETA E
    let W₂ := ETA E / (X1 E - x)
    let s₂ := CNEG (SQRT W₂).2 (!odd (SQRT W₂).2)
    preimages (onPairs E) ⟨some (x, y), h⟩ =
      (if IS_SQUARE W₁ ∧ W₁ ≠ 0 then bad else parity y) + (if IS_SQUARE W₂ then bad else parity (y * W₂ * s₂)) +
        if (x, y) = P0 E then bad else 0 :=
  (twin E).count (.byRule _) (Admissible.p_mod E) x y h

theorem count_P0 (P : E.Point) (hP0 : P.1 = some (P0 E)) : (2 * preimages (onPairs E) P : ℤ) = 3 * p - 1 + 4 * τ E := by
  obtain ⟨h, h0⟩ := ((twin E).isP0_iff (.byRule _) P).2 hP0
  rw [(twin E).preimages_onPairs (.byRule _), ← (twin E).trace_eq]
  exact Consts.fibre_isP0 _ ((map_ne_zero_iff _ (twin E).ψ.injective).2 h0) h

theorem count_identity : preimages (onPairs E) 0 = 0 := by
  rw [(twin E).preimages_onPairs (.byRule _), map_zero, Consts.fibre_mapMixed, Consts.fibre_mapCore_zero]

theorem count_bounds (P : E.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E)) :
    p - 1 + 2 * min (τ E) 0 ≤ preimages (onPairs E) P ∧ preimages (onPairs E) P ≤ p - 1 + 2 * max (τ E) 1 := by
  obtain ⟨h, h'⟩ := (twin E).not_isP0 (.byRule _) h0 hP0
  rw [(twin E).preimages_onPairs (.byRule _), ← (twin E).trace_eq, Consts.fibre_mapMixed]
  exact ⟨Consts.fibre_mapCore_ge _ h, Consts.fibre_mapCore_le_of_not_isP0 _ h h'⟩

theorem pointwise (P : E.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E)) :
    |(preimages (onPairs E) P : ℝ) / p ^ 2 * N E - 1| ≤ (|(τ E : ℝ)| + 13) / p := by
  obtain ⟨h, h'⟩ := (twin E).not_isP0 (.byRule _) h0 hP0
  rw [(twin E).preimages_onPairs (.byRule _), ← (twin E).trace_eq, div_mul_eq_mul_div]
  exact Consts.abs_relative_le _ h h'

theorem pointwise_384 (P : E384.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E384)) :
    |(preimages (onPairs E384) P : ℝ) / P384.p ^ 2 * P384.n - 1| ≤ 1 / 2 ^ 194 := by
  obtain ⟨h, h'⟩ := twin384.not_isP0 k384.toConsts h0 hP0
  rw [twin384.preimages_onPairs k384.toConsts, ← order.1, ← twin384.n_eq, div_mul_eq_mul_div]
  simpa only [twin384.p_eq] using HashToGroup.Proof.pointwise_384 h h'

theorem pointwise_521 (P : E521.Point) (h0 : P ≠ 0) (hP0 : P.1 ≠ some (P0 E521)) :
    |(preimages (onPairs E521) P : ℝ) / P521.p ^ 2 * P521.n - 1| ≤ 1 / 2 ^ 262 := by
  obtain ⟨h, h'⟩ := twin521.not_isP0 k521.toConsts h0 hP0
  rw [twin521.preimages_onPairs k521.toConsts, ← order.2.1, ← twin521.n_eq, div_mul_eq_mul_div]
  simpa only [twin521.p_eq] using HashToGroup.Proof.pointwise_521 h h'

theorem on_lines (a : GF p) (P : E.Point) :
    ∀ f ∈ [fun h => onPairs E (a, h), fun h => onPairs E (h, a), fun h => onPairs E (h, h)],
      preimages f P ≤ if P.1 = some (P0 E) then 3 else 2 := by
  let T := twin E
  let k := Consts.byRule (curve E)
  have e {f f'} (h) := preimages_congr T.φ.toEquiv T.ψ.toEquiv (f := f) (f' := f') h P
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  rw [e (f' := fun h => k.mapMixed (T.φ a, h)) fun h => T.ψ_onPairs k (a, h),
    e (f' := fun h => k.mapMixed (h, T.φ a)) fun h => T.ψ_onPairs k (h, a),
    e (f' := fun h => k.mapMixed (h, h)) fun h => T.ψ_onPairs k (h, h)]
  split
  · exact ⟨k.fibre_fix_left _ _, k.fibre_fix_right _ _, k.fibre_diag _⟩
  by_cases h0 : P = 0
  · have (f : _ → _) : fibre (fun h : (curve E).F => k.mapMixed (f h)) (T.ψ.toEquiv P) ≤ 2 := by
      have : ∀ h, k.mapMixed h ≠ 0 := fun _ => k.mapCore_ne_zero _ _
      simp [h0, fibre, this]
    exact ⟨this _, this _, this _⟩
  · have h := (T.not_isP0 k h0 ‹_›).2
    exact ⟨k.fibre_fix_left_two _ h, k.fibre_fix_right_two _ h, k.fibre_diag_two h⟩

theorem try_sound (P : GF p × GF p) (h : E.OnCurve (some P)) (c st) (e : TRY E P c = some st) :
    affine (formB E st) = some P := by
  let k := Consts.byRule (curve E)
  have := (twin E).TRY_sampleCore k (Admissible.p_mod E) P h c
  exact ((twin E).affine_formB_iff k P h st).2 (k.sampleCore_sound ((twin E).ψ_ne_zero P h) (e ▸ this).symm)

theorem try_exact (P : GF p × GF p) (h : E.OnCurve (some P)) (hP0 : P ≠ P0 E) :
    Exact (TRY E P) {st | affine (formB E st) = some P} := by
  let k := Consts.byRule (curve E)
  obtain ⟨h0, hP0⟩ := (twin E).not_isP0 k (P := ⟨some P, h⟩) nofun (by simpa using hP0)
  exact (exact_congr _ _ ((twin E).TRY_sampleCore k (Admissible.p_mod E) P h) fun st =>
    ((twin E).affine_formB_iff k P h st).trans (and_iff_right trivial).symm).2 (k.sampleCore_exact h0 hP0)

theorem try3_exact (P : GF p × GF p) (h : E.OnCurve (some P)) :
    Exact (TRY3 E P) {st | affine (formB E st) = some P} := by
  let k := Consts.byRule (curve E)
  exact (exact_congr ((twin E).coin _) _ (fun c => (twin E).TRY3_eq k (Admissible.p_mod E) P h c.1 c.2) fun st =>
    ((twin E).affine_formB_iff k P h st).trans (and_iff_right trivial).symm).2
      (k.sampleCore3_exact ((twin E).ψ_ne_zero P h))

theorem success_near_half (P) (h : E.OnCurve (some P)) (hP0 : P ≠ P0 E) :
    |success (TRY E P) - 1 / 2| ≤ (2 * |(τ E : ℝ)| + 1) / (2 * p) := by
  obtain ⟨h0, hP0⟩ := (twin E).not_isP0 (.byRule _) (P := ⟨some P, h⟩) nofun (by simpa using hP0)
  rw [(twin E).success_TRY (.byRule _) (Admissible.p_mod E) P h, ← (twin E).trace_eq]
  exact Consts.success_le _ h0 hP0

theorem success_384 (P) (h : E384.OnCurve (some P)) (hP0 : P ≠ P0 E384) :
    |success (TRY E384 P) - 1 / 2| ≤ 1 / 2 ^ 194 := by
  obtain ⟨h0, hP0⟩ := twin384.not_isP0 k384.toConsts (P := ⟨some P, h⟩) nofun (by simpa using hP0)
  rw [twin384.success_TRY k384.toConsts admissible.1.p_mod P h]
  exact HashToGroup.Proof.success_384 h0 hP0

theorem success_521 (P) (h : E521.OnCurve (some P)) (hP0 : P ≠ P0 E521) :
    |success (TRY E521 P) - 1 / 2| ≤ 1 / 2 ^ 262 := by
  obtain ⟨h0, hP0⟩ := twin521.not_isP0 k521.toConsts (P := ⟨some P, h⟩) nofun (by simpa using hP0)
  rw [twin521.success_TRY k521.toConsts admissible.2.p_mod P h]
  exact HashToGroup.Proof.success_521 h0 hP0

end Claim
end HashToGroup
