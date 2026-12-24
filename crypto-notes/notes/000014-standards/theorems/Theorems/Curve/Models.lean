import Theorems.Curve.Count
import Theorems.Curve.Order

/-! Montgomery curves in Weierstrass form, and their twists. -/
namespace Standards.Montgomery
variable {F : Type} [Field F] [DecidableEq F] (M : Montgomery F) [h : M.Smooth] (three : (3 : F) ≠ 0)

def weierstrass : Weierstrass F := ⟨(3 - M.A ^ 2) / (3 * M.B ^ 2), (2 * M.A ^ 3 - 9 * M.A) / (27 * M.B ^ 3)⟩

include three

omit [DecidableEq F] in
private theorem ne27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by norm_num]; exact pow_ne_zero _ three

omit [DecidableEq F] in
theorem smooth_weierstrass : M.weierstrass.Smooth := by
  have := h.B; have := ne27 three
  refine ⟨h.two, ?_⟩
  rw [show 4 * M.weierstrass.a ^ 3 + 27 * M.weierstrass.b ^ 2 = (4 - M.A ^ 2) / M.B ^ 6 by
    simp only [weierstrass]; field_simp; ring]
  exact div_ne_zero (sub_ne_zero.2 h.A.symm) (pow_ne_zero _ h.B)

omit [DecidableEq F] in
private theorem onCurve_weierstrass (u v : F) :
    M.weierstrass.OnCurve (some (u / M.B + M.A / (3 * M.B), v / M.B)) ↔ M.OnCurve (some (u, v)) := by
  have := h.B; have := ne27 three
  rw [Weierstrass.OnCurve, OnCurve, ← sub_eq_zero, ← mul_eq_zero_iff_left (pow_ne_zero 3 h.B),
    ← sub_eq_zero (a := M.B * v ^ 2)]
  refine Eq.congr_left ?_
  simp only [weierstrass]; field_simp; ring

/-- The map `(u, v) ↦ (u / B + A / 3 B, v / B)` is an isomorphism of groups. -/
noncomputable def equivWeierstrass : have := M.smooth_weierstrass three; M.Point ≃+ M.weierstrass.Point :=
  have := M.smooth_weierstrass three
  have hB := h.B
  { toFun P := ⟨P.1.map fun (u, v) => (u / M.B + M.A / (3 * M.B), v / M.B), by
      obtain ⟨_ | ⟨u, v⟩, e⟩ := P
      exacts [trivial, (M.onCurve_weierstrass three u v).2 e]⟩
    invFun P := ⟨P.1.map fun (x, y) => (M.B * x - M.A / 3, M.B * y), by
      obtain ⟨_ | ⟨x, y⟩, e⟩ := P
      exacts [trivial, (M.onCurve_weierstrass three ..).1 (by convert e <;> field_simp; ring)]⟩
    left_inv P := Subtype.ext (by obtain ⟨_ | _, _⟩ := P <;> simp [Prod.ext_iff]; constructor <;> field_simp; ring)
    right_inv P := Subtype.ext (by obtain ⟨_ | _, _⟩ := P <;> simp [Prod.ext_iff]; constructor <;> field_simp; ring)
    map_add' P Q := Subtype.ext (by
      change Option.map _ (M.add P.1 Q.1) = M.weierstrass.add (P.1.map _) (Q.1.map _)
      obtain ⟨_ | ⟨u₁, v₁⟩, _⟩ := P <;> obtain ⟨_ | ⟨u₂, v₂⟩, _⟩ := Q <;> try rfl
      simp only [add, Weierstrass.add, Option.map_some, add_left_inj, ← neg_div, div_left_inj' hB]
      split_ifs
      · rfl
      · rw [show 3 * (u₁ / M.B + M.A / (3 * M.B)) ^ 2 + M.weierstrass.a = (3 * u₁ ^ 2 + 2 * M.A * u₁ + 1) / M.B ^ 2 by
            simp only [weierstrass]; field_simp; ring,
          show 2 * (v₁ / M.B) = 2 * M.B * v₁ / M.B ^ 2 by field_simp, div_div_div_cancel_right₀ (pow_ne_zero 2 hB),
          Option.map_some]
        generalize _ / (2 * M.B * v₁) = l
        congr 2 <;> field_simp <;> ring
      · rw [add_sub_add_right_eq_sub, ← sub_div, ← sub_div, div_div_div_cancel_right₀ hB, Option.map_some]
        generalize _ / (u₂ - u₁) = l
        congr 2 <;> field_simp <;> ring) }

/-- The curve and its twist have `2 q + 2` points together. -/
theorem card_add_card_twist [Fintype F] {d : F} (hd : ¬IsSquare d) :
    Nat.card M.Point + Nat.card (Point ⟨M.A, M.B * d⟩) = 2 * Fintype.card F + 2 := by
  have d0 : d ≠ 0 := fun e => hd (e ▸ IsSquare.zero)
  have : Smooth ⟨M.A, M.B * d⟩ := ⟨h.two, mul_ne_zero h.B d0, h.A⟩
  have := M.smooth_weierstrass three; have := smooth_weierstrass ⟨M.A, M.B * d⟩ three
  rw [Nat.card_congr (M.equivWeierstrass three).toEquiv, Nat.card_congr (equivWeierstrass _ three).toEquiv,
    ← M.weierstrass.card_add_card_twist h.two (d := d⁻¹) (by simpa)]
  have := h.B; have := ne27 three
  congr 3
  simp only [weierstrass, Weierstrass.twist]; congr 1 <;> field_simp

end Standards.Montgomery
