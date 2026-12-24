import Theorems.Curve.Isogeny
import Theorems.Rfc7748.Curves

/-! The 4-isogeny of 4.2. -/
namespace Standards.Rfc7748
open Edwards
set_option exponentiation.threshold 448

private theorem edwards_iff {x y : F448} :
    edwards448.OnCurve (x, y) ↔ 1 * x ^ 2 + y ^ 2 = 1 + -39081 * x ^ 2 * y ^ 2 := Iff.rfl
private theorem montgomery_iff {u v : F448} :
    curve448.OnCurve (some (u, v)) ↔ 1 * v ^ 2 = u ^ 3 + 156326 * u ^ 2 + u := Iff.rfl

private theorem dual_den_ne {u v : F448} (c : curve448.OnCurve (some (u, v))) (h : u ≠ 0) :
    u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1 ≠ 0 ∧ u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u ≠ 0 := by
  rw [montgomery_iff] at c
  have two : (2 : F448) ≠ 0 := GF.two_ne_zero'
  have n₁ : u ^ 4 - 2 * u ^ 2 + 4 * v ^ 2 + 1 ≠ 0 := fun e =>
    not_sq (E := edwards448) (s := 2 ^ 2 * u) (t := (u + 1) ^ 2) (by simp [*])
      (show -39081 * _ = _ by linear_combination -e + 4 * c)
  have n₂ : u ^ 5 - 2 * u ^ 2 * v ^ 2 - 2 * u ^ 3 - 2 * v ^ 2 + u ≠ 0 := fun e =>
    GF.not_isSquare (x := (39081 * 39082 : F448)) (by decide +kernel) ⟨v ^ 2 / (2 ^ 2 * u ^ 2), by
      field_simp; clear * - e c; grind⟩
  exact ⟨n₁, n₂⟩

private theorem add_self (P : edwards448.Point) :
    (P + P).1 = (2 * P.1.1 * P.1.2 / (P.1.1 ^ 2 + P.1.2 ^ 2), (P.1.2 ^ 2 - P.1.1 ^ 2) / (2 - P.1.1 ^ 2 - P.1.2 ^ 2)) ∧
      P.1.1 ^ 2 + P.1.2 ^ 2 ≠ 0 ∧ 2 - P.1.1 ^ 2 - P.1.2 ^ 2 ≠ 0 := by
  obtain ⟨⟨x, y⟩, c⟩ := P
  obtain ⟨hg, hf⟩ := den_ne c c
  have c' := edwards_iff.1 c
  have eg : 1 + edwards448.d * x * x * y * y = x ^ 2 + y ^ 2 := by
    change 1 + -39081 * _ * _ * _ * _ = _; linear_combination -c'
  have ef : 1 - edwards448.d * x * x * y * y = 2 - x ^ 2 - y ^ 2 := by
    change 1 - -39081 * _ * _ * _ * _ = _; linear_combination c'
  simp only [Point.val_add, Edwards.add, eg, ef, show edwards448.a = 1 from rfl] at hg hf ⊢
  exact ⟨by congr 2 <;> ring, hg, hf⟩

private theorem compose (P : edwards448.Point) (h : 4 • P ≠ 0) :
    curve448.toEdwards448 (edwards448.toMontgomery P.1) = (4 • P).1 := by
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 (mt P.four_nsmul_eq_zero.2 h)
  obtain ⟨e, hg, hf⟩ := add_self P
  rw [show 4 • P = (P + P) + (P + P) by abel, (add_self (P + P)).1, e]
  obtain ⟨⟨x, y⟩, c⟩ := P
  simp only at hx hy hg hf
  simp only [curve448.toEdwards448, edwards448.toMontgomery]
  generalize hX : 2 * x * y / (x ^ 2 + y ^ 2) = X
  generalize hY : (y ^ 2 - x ^ 2) / (2 - x ^ 2 - y ^ 2) = Y
  have k : ((x ^ 2 + y ^ 2) * (2 - x ^ 2 - y ^ 2) / x ^ 4) ^ 2 ≠ 0 := by simp [*]
  have k' : -(y ^ 2 / x ^ 2) * ((x ^ 2 + y ^ 2) * (2 - x ^ 2 - y ^ 2) / x ^ 4) ^ 2 ≠ 0 := by simp [*]
  congr 1
  · rw [← mul_div_mul_left _ (X ^ 2 + Y ^ 2) k]; subst X Y; congr 1 <;> field_simp <;> ring
  · rw [← mul_div_mul_left _ (2 - X ^ 2 - Y ^ 2) k']; subst X Y; congr 1 <;> field_simp <;> ring

/-- The maps are homomorphisms where they are defined, which is outside `(0, 1)`, `(0, -1)` and `(0, 0)`. The
first followed by the second is multiplication by four, and the first takes one base point to the other. -/
theorem isogeny448 : ∃ (ψ : edwards448.Point →+ curve448.Point) (ψ' : curve448.Point →+ edwards448.Point),
    (∀ P, P.1.1 ≠ 0 → (ψ P).1 = some (edwards448.toMontgomery P.1)) ∧
    (∀ Q u v, Q.1 = some (u, v) → u ≠ 0 → (ψ' Q).1 = curve448.toEdwards448 (u, v)) ∧
    (∀ P, ψ' (ψ P) = 4 • P) ∧ ψ edwards448.base = curve448.base := by
  have m : E448.Matches ⟨-curve448.A, -curve448.B⟩ (-sqrt156324) := ⟨by decide +kernel, by decide +kernel⟩
  have := m.smooth
  have two : (2 : F448) ≠ 0 := GF.two_ne_zero'
  have c0 : sqrt156324 ≠ 0 := by decide +kernel
  let φ := m.addEquiv.trans curve448.flip
  have hφ (P : E448.Point) (h : P.1.2 ≠ 1) :
      (φ P).1 = some ((P.1.2 + 1) / (P.1.2 - 1), sqrt156324 * ((P.1.2 + 1) / (P.1.2 - 1)) / P.1.1) := by
    change (toMontgomery _ P.1).map _ = _
    have e : (1 + P.1.2) / (1 - P.1.2) = -((P.1.2 + 1) / (P.1.2 - 1)) := by rw [← div_neg]; congr 1 <;> ring
    simp only [toMontgomery, h, ite_false, e, Option.map_some, neg_neg, neg_mul_neg]
  obtain ⟨θ, hθ⟩ := exists_isogeny (E := edwards448) (E' := E448) (α := sqrt156324) false rfl rfl
    (GF.not_isSquare (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  obtain ⟨θ', hθ'⟩ := exists_isogeny (E := E448) (E' := edwards448) (α := 4 / sqrt156324) true rfl rfl
    (GF.not_isSquare (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have first (P : edwards448.Point) (hx : P.1.1 ≠ 0) : (φ (θ P)).1 = some (edwards448.toMontgomery P.1) := by
    obtain ⟨-, f, -, k⟩ := isogeny_den_ne (E := edwards448) rfl (GF.not_isSquare (by decide +kernel)) P.2
    have e := hθ P
    obtain ⟨⟨x, y⟩, c⟩ := P
    simp only [isogeny, Bool.false_eq_true, ite_false] at e f k hx
    have u : ((x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) + 1) / ((x ^ 2 + y ^ 2) / (y ^ 2 - x ^ 2) - 1) = y ^ 2 / x ^ 2 := by
      rw [div_add_one k, div_sub_one k, div_div_div_cancel_right₀ k, ← mul_div_mul_left (y ^ 2) _ two]; congr 1 <;> ring
    rw [hφ _ (by rw [e, Ne, div_eq_one_iff_eq k]; grind), e, u, edwards448.toMontgomery, sub_sub]
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · congr 2; field_simp
  have second (Q u v) (e : Q.1 = some (u, v)) (hu : u ≠ 0) : (θ' (φ.symm Q)).1 = curve448.toEdwards448 (u, v) := by
    obtain ⟨n₁, n₂⟩ := dual_den_ne (e ▸ Q.2) hu
    obtain ⟨⟨⟨x, y⟩, c⟩, rfl⟩ := φ.surjective Q
    obtain ⟨c', -, g, k⟩ := isogeny_den_ne (E := E448) rfl (GF.not_isSquare (by decide +kernel)) c
    have hy : y ≠ 1 := by
      rintro rfl; obtain rfl := (x_eq_zero c).2 (.inl rfl); cases (congrArg Subtype.val φ.map_zero).symm.trans e
    rw [hφ _ hy] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    have hx : x ≠ 0 := fun h => by rcases (x_eq_zero c).1 h with rfl | rfl <;> simp at hy hu
    have := sub_ne_zero.2 hy
    have s := sqrt_sq.2
    have d : E448.d * 39081 = 39082 := by decide +kernel
    rw [φ.symm_apply_apply, hθ', curve448.toEdwards448]
    simp only [isogeny, ite_true, Prod.mk.injEq] at n₁ n₂ ⊢
    rw [div_eq_div_iff k n₁, div_eq_div_iff g n₂]
    clear * - c' s d hx this c0
    generalize sqrt156324 = r, E448.d = D at *
    have h : 39081 * (x ^ 2 + y ^ 2) = 39081 + 39082 * x ^ 2 * y ^ 2 := by linear_combination 39081 * c' + x ^ 2 * y ^ 2 * d
    clear c' d
    constructor <;> field_simp <;> grind
  have generic (P) (h : 4 • P ≠ 0) : θ' (φ.symm (φ (θ P))) = 4 • P := by
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.1 (mt P.four_nsmul_eq_zero.2 h)
    exact Subtype.ext ((second _ _ _ (first P hx) (by simp [hx, hy])).trans (compose P h))
  refine ⟨φ.toAddMonoidHom.comp θ, θ'.comp φ.symm.toAddMonoidHom, first, second, fun P => ?_,
    Subtype.ext ((first _ (by decide +kernel)).trans (by decide +kernel))⟩
  by_cases h : 4 • P = 0
  · have b : 4 • edwards448.base ≠ 0 := mt (Point.four_nsmul_eq_zero _).1 (by decide +kernel)
    have := generic (P + edwards448.base) (by rwa [nsmul_add, h, zero_add])
    rw [map_add, map_add, map_add, map_add, generic _ b, nsmul_add] at this
    exact add_right_cancel this
  · exact generic P h

end Standards.Rfc7748
