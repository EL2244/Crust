import Proof.General
import Proof.Hasse
import Proof.Twin.Maps

/-! # The curves, the tiling and DERIVE on field elements -/
namespace HashToGroup.Claim
open NistP
open Standards hiding Pt IsAff coords
open Sp800186
open HashToGroup.Proof (Consts root xOf yOf)
open Sec1 (clog2)

variable {p : ℕ} [NeZero p] [GF.OddPrime p] (E : Weierstrass (GF p)) [Admissible E] {L : ℕ}

theorem order : N E384 = P384.n ∧ N E521 = P521.n ∧ clog2 P384.p = 8 * 48 ∧ clog2 P521.p + 7 = 8 * 66 :=
  ⟨P384.valid.card.trans (one_mul _), P521.valid.card.trans (one_mul _), by decide +kernel, by decide +kernel⟩

theorem admissible : Admissible E384 ∧ Admissible E521 :=
  ⟨{ a_eq := rfl, odd_order := order.1 ▸ Nat.odd_iff.2 (by decide +kernel), p_mod := by decide +kernel },
   { a_eq := rfl, odd_order := order.2.1 ▸ Nat.odd_iff.2 (by decide +kernel), p_mod := by decide +kernel }⟩

theorem trace_le : τ E ^ 2 ≤ 4 * p := (twin E).trace_eq ▸ HashToGroup.Proof.trace_sq_le (curve E)

theorem onCurve_iff (x y : GF p) : E.OnCurve (some (x, y)) ↔ y ^ 2 = g E x := by
  rw [Weierstrass.OnCurve, Admissible.a_eq, g, neg_mul, ← sub_eq_add_neg]

theorem sqrt (h : p % 8 = 7) (A : GF p) :
    (SQRT A).1 = IS_SQUARE A ∧ (IS_SQUARE A ↔ IsSquare A) ∧
      (SQRT A).2 ^ 2 = (if IS_SQUARE A then A else -A) ∧ IsSquare (SQRT A).2 := by
  have : Fact (3 < p) := ⟨by omega⟩
  have e : (SQRT A).2 ^ 2 = A * A ^ (p / 2) := by
    rw [SQRT, ← pow_mul, ← pow_succ', show (p + 1) / 4 * 2 = p / 2 + 1 by omega]
  have sq : (SQRT A).2 ^ 2 = if IS_SQUARE A then A else -A := by
    by_cases h0 : A = 0
    · rw [e]; simp [h0]
    · obtain ⟨a, b⟩ | ⟨a, b⟩ := GF.pow_half A h0 <;> simp [e, a, b, Rfc9380.is_square_iff]
  refine ⟨Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨fun s => Rfc9380.is_square_iff.2 ⟨_, s.symm.trans (pow_two _)⟩,
    fun s => sq.trans (if_pos s)⟩), Rfc9380.is_square_iff, sq, A ^ ((p + 1) / 8), ?_⟩
  rw [SQRT, ← pow_add, show (p + 1) / 8 + (p + 1) / 8 = (p + 1) / 4 by omega]

theorem no_root (x : GF p) : g E x ≠ 0 := fun e =>
  HashToGroup.Proof.g_ne_zero ((twin E).φ x) (by rw [← (twin E).φ_g, e, map_zero])

theorem tiling : 3 * ETA E ^ 2 = 4 - E.b ^ 2 ∧ g E (X0 E) = ETA E ^ 3 ∧ g E (X1 E) = -ETA E ^ 3 ∧
    ∀ W ≠ 0, g E (X1 E - ETA E / W) = -g E (X0 E + ETA E * W) / W ^ 3 := by
  let T := twin E
  let k := Consts.byRule (curve E)
  refine ⟨T.φ.injective ?_, T.φ.injective ?_, T.φ.injective ?_, fun W hW => T.φ.injective ?_⟩ <;>
    simp only [map_mul, map_sub, map_add, map_neg, map_div₀, map_pow, map_ofNat, T.φ_g, T.φ_ETA k, T.φ_X0 k, T.φ_X1 k, T.φ_b]
  exacts [k.eta_sq, k.g_x0, k.g_x1, by
    rw [← k.moebius ((map_ne_zero T.φ).2 hW), mul_div_cancel_left₀ _ (pow_ne_zero _ ((map_ne_zero T.φ).2 hW))]]

/-- In every field with a root α of g, the Möbius map cycles the three roots. -/
theorem cycle {K : Type} [Field K] (ι : GF p →+* K) (α : K) (h : α ^ 3 - 3 * α + ι E.b = 0) :
    let μ (x : K) := ι (X1 E) - ι (ETA E) / ((x - ι (X0 E)) / ι (ETA E))
    μ (μ (μ α)) = α ∧ ∀ x, x ^ 3 - 3 * x + ι E.b = (x - α) * (x - μ α) * (x - μ (μ α)) := by
  let T := twin E
  let k := Consts.byRule (curve E)
  let _ := (ι.comp T.φ.symm.toRingHom).toAlgebra
  have e (a : GF p) : algebraMap (curve E).F K (T.φ a) = ι a := congrArg ι (T.φ.symm_apply_apply a)
  have mu {x y : K} (h : k.mu (some x) = some y) : ι (X1 E) - ι (ETA E) / ((x - ι (X0 E)) / ι (ETA E)) = y := by
    rw [Consts.mu, ← T.φ_X1 k, ← T.φ_X0 k, ← T.φ_ETA k, e, e, e] at h
    split at h
    · cases h
    · rw [div_div_eq_mul_div, ← sq]; exact Option.some.inj h
  obtain ⟨β, γ, h1, h2, h3, -, -, -, f⟩ := k.mu_cycle (α := α) (by simpa [HashToGroup.Proof.cubic, ← T.φ_b, e, map_ofNat] using h)
  simp only [mu h1, mu h2, mu h3, true_and]
  intro x
  simpa [HashToGroup.Proof.cubic, ← T.φ_b, e] using congrArg (Polynomial.eval x) f

theorem eta_unique (η : GF p) : η = ETA E ↔ 3 * η ^ 2 = 4 - E.b ^ 2 ∧ IsSquare η := by
  let T := twin E
  let k := Consts.byRule (curve E)
  have sq (x : GF p) : IsSquare (T.φ x) ↔ IsSquare x :=
    ⟨fun h => by simpa using h.map T.φ.symm, fun h => h.map T.φ⟩
  refine ⟨fun e => ⟨e ▸ (tiling E).1, (sq _).1 (by rw [e, T.φ_ETA k]; exact k.eta_isSquare)⟩, fun ⟨h, s⟩ => ?_⟩
  exact T.φ.injective (T.φ_ETA
    { eta := T.φ η, x0 := ((curve E).b - T.φ η) / 2, eta_isSquare := (sq _).2 s
      eta_sq := by simpa only [map_mul, map_sub, map_pow, map_ofNat, T.φ_b] using congrArg T.φ h
      x0_eq := by rw [mul_div_cancel₀ _ (curve E).two_ne_zero', sub_add_cancel] }).symm

theorem tiles (r : GF p) (hr : r ≠ 0) :
    (IsSquare (g E (X0 E + ETA E * r ^ 2)) ↔ ¬IsSquare (g E (X1 E - ETA E / r ^ 2))) ∧
    (IsSquare (g E (X0 E + ETA E * -r ^ 2)) ↔ IsSquare (g E (X1 E - ETA E / -r ^ 2))) := by
  have scale (a : GF p) : IsSquare (a / (r ^ 2) ^ 3) ↔ IsSquare a := by
    rw [(twin E).isSquare_iff a, ← HashToGroup.Proof.isSquare_mul_sq_iff (v := (twin E).φ (r ^ 3)⁻¹) (by simpa using hr),
      (twin E).isSquare_iff, ← map_pow, ← map_mul, inv_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
  rw [(tiling E).2.2.2 _ (pow_ne_zero 2 hr), (tiling E).2.2.2 _ (neg_ne_zero.2 (pow_ne_zero 2 hr)),
    Odd.neg_pow (by decide), neg_div_neg_eq, scale, scale, (twin E).isSquare_iff (-_), map_neg,
    HashToGroup.Proof.isSquare_neg_iff ((map_ne_zero _).2 (no_root E _)), ← (twin E).isSquare_iff, not_not]
  exact ⟨.rfl, .rfl⟩

theorem total_onPairs (h : GF p × GF p) : Represents E (formB E (mix h)) (onPairs E h) ∧ onPairs E h ≠ 0 :=
  have k := Consts.byRule (curve E)
  ⟨((twin E).ψ_formB k _).2, fun e => k.mapCore_ne_zero _ _ (((twin E).ψ_formB k _).1.symm.trans
    ((congrArg _ e).trans (map_zero _)))⟩

/-- Coordinates of form B may be read on the other side. -/
private theorem affine_formB (k : Consts (curve E)) (st x y)
    (h : IsAff (k.mapCore ((twin E).φ₂ st)) ((twin E).φ x) ((twin E).φ y)) : affine (formB E st) = some (x, y) := by
  obtain ⟨e, r⟩ := (twin E).ψ_formB k st
  rw [r.affine_eq, ← (twin E).isAff_iff, e]; exact h

theorem forms (st : GF p × GF p) :
    formA E st = formB E st ∧ affine (formB E st) = some (formC E st) ∧ formC' E st = formC E st ∧
      (formD E st).2 ≠ 0 ∧ (formD E st).1 / (formD E st).2 = (formC E st).1 := by
  obtain ⟨s, t⟩ := st
  let T := twin E
  let k := Consts.byRule (curve E)
  have hC := k.affineForm_isAff (T.φ s) (T.φ t)
  have hC' := k.gcdForm_isAff (T.φ s) (T.φ t)
  have hD := k.xOnlyForm_eq (T.φ s) (T.φ t)
  rw [← T.formC_eq] at hC; rw [← T.formC'_eq] at hC'; rw [← k.xOnlyForm'_eq, ← T.formD_eq] at hD
  have e := affine_formB E k (s, t) _ _ hC
  refine ⟨T.φ₃.injective ?_, e, Option.some.inj ((affine_formB E k (s, t) _ _ hC').symm.trans e),
    (map_ne_zero T.φ).1 hD.1, T.φ.injective ?_⟩
  · rw [T.formA_eq k, T.formB_eq k, k.twoRootForm_eq]
  · rw [map_div₀]; exact hD.2.symm.trans (HashToGroup.Proof.IsAff.xOf_eq hC).1

theorem abscissa (s t : GF p) :
    let good := IS_SQUARE (g E (X0 E - ETA E * s ^ 2))
    let W := if good then -s ^ 2 else t ^ 2
    let other := if good then odd s else !IS_SQUARE (g E (X0 E + ETA E * W))
    (affine (formB E (s, t))).map (·.1) = some (if other then X1 E - ETA E / W else X0 E + ETA E * W) := by
  obtain ⟨-, e, -, hZ, hx⟩ := forms E (s, t)
  rw [e, Option.map_some, ← hx]
  revert hZ
  simp only [formD, Rfc9380.CMOV]
  cases IS_SQUARE (g E (X0 E - ETA E * s ^ 2)) <;> cases odd s <;> cases h : IS_SQUARE (g E (X0 E + ETA E * t ^ 2)) <;>
    simp [h] <;> intro h <;> field_simp <;> ring

theorem form_AC (st : GF p × GF p) : formAC E st = formC E st := by
  obtain ⟨s, t⟩ := st
  have hp := Admissible.p_mod E
  have flag (A D : GF p) (hA : A ≠ 0) (hD : D ≠ 0) :
      decide (A * D * (A * D ^ 2) ^ ((p - 3) / 4) * (A * D ^ 2) ^ ((p - 3) / 4) * D = 1) = IS_SQUARE A := by
    have : A * D * (A * D ^ 2) ^ ((p - 3) / 4) * (A * D ^ 2) ^ ((p - 3) / 4) * D = A ^ (p / 2) * (D ^ (p / 2)) ^ 2 := by
      rw [show p / 2 = 2 * ((p - 3) / 4) + 1 by omega]; ring
    have ne : (-1 : GF p) ≠ 1 := fun e => GF.two_ne_zero' (p := p) (by linear_combination -e)
    rw [this, Bool.eq_iff_iff, (sqrt hp A).2.1]
    obtain ⟨a, e⟩ | ⟨a, e⟩ := GF.pow_half A hA <;> obtain ⟨-, e'⟩ | ⟨-, e'⟩ := GF.pow_half D hD <;> simp [a, e, e', ne]
  have hD (r : GF p) : Rfc9380.CMOV (r ^ 2) 1 (r = 0) ≠ 0 := by by_cases h : r = 0 <;> simp [Rfc9380.CMOV, h]
  have yes {α} (a b : α) : Rfc9380.CMOV a b true = b := rfl
  have no {α} (a b : α) : Rfc9380.CMOV a b false = a := rfl
  simp only [formAC, formC, flag _ _ (no_root E _) (hD _), sub_eq_add_neg, ← mul_neg]
  cases h : IS_SQUARE (g E (X0 E + ETA E * -s ^ 2)) <;>
    simp only [yes, no, h, Bool.true_or, Bool.false_or]

theorem not_abscissa (y : GF p) : ¬E.OnCurve (some (X1 E, y)) := fun h =>
  (Consts.byRule (curve E)).x_ne_x1 ((twin E).ψ_ne_zero _ h) (((twin E).xOf_ψ _ _ h).trans ((twin E).φ_X1 _))

theorem neg_t (s t : GF p) (ht : t ≠ 0) : point E (formB E (s, -t)) = -point E (formB E (s, t)) := by
  have k := Consts.byRule (curve E)
  apply (twin E).ψ.injective
  rw [map_neg, ((twin E).ψ_formB k _).1, ((twin E).ψ_formB k _).1, Twin.φ₂_mk, map_neg]
  exact k.mapCore_neg_t _ ((map_ne_zero _).2 ht)

theorem mixing (h : GF p × GF p) : unmix (mix h) = h ∧ mix (unmix h) = h := by
  obtain ⟨a, b⟩ := h; simp [mix, unmix]

end HashToGroup.Claim
