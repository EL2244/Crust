import Proof.Basic
import NistP.Formulas.Standard.AddCompleteRcb12m

/-! # The fourth-root map: the primitive and totality -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

private theorem isSquare_mul_sq_iff {a c : C.F} (hc : c ≠ 0) : IsSquare (a * c ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w / c, by field_simp; linear_combination hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w * c, by rw [hw]; ring⟩

private theorem not_both {a : C.F} (ha : a ≠ 0) (h : IsSquare a) (h' : IsSquare (-a)) : False :=
  (isSquare_neg_iff ha).1 h' h

/-- What the primitive returns, and that this determines it. -/
theorem nested_spec (hp : C.p % 16 = 15) {s q : C.F} (hs : s ≠ 0) (hq : q ≠ 0) :
    (nested s q).1 ^ 2 = (if IsSquare s then s else -s) ∧ (nested s q).2 ^ 2 * q = (nested s q).1 ∧
      IsSquare (q * (nested s q).2) := by
  obtain ⟨j, hj⟩ : ∃ j, C.p = 16 * j + 15 := ⟨C.p / 16, by omega⟩
  have e1 : (C.p - 7) / 8 = 2 * j + 1 := by omega
  have e2 : C.p / 2 = 8 * j + 7 := by omega
  have hc : s * q ^ 2 ≠ 0 := mul_ne_zero hs (pow_ne_zero 2 hq)
  simp only [nested, e1]
  refine ⟨?_, trivial, ⟨(s * q ^ 2) ^ (j + 1), by ring⟩⟩
  have key : (((s * q ^ 2) ^ (2 * j + 1) * s * q) ^ 2 * q) ^ 2 = s * (s * q ^ 2) ^ (C.p / 2) := by
    rw [e2]; ring
  rw [key]
  by_cases h : IsSquare s
  · rw [if_pos h, (ZMod.euler_criterion C.p hc).1 ((isSquare_mul_sq_iff hq).2 h), mul_one]
  · rw [if_neg h]
    rcases ZMod.pow_div_two_eq_neg_one_or_one C.p hc with h1 | h1
    · exact absurd ((isSquare_mul_sq_iff hq).1 ((ZMod.euler_criterion C.p hc).2 h1)) h
    · rw [h1]; ring

theorem nested_unique (hp : C.p % 16 = 15) {s q z r : C.F} (hs : s ≠ 0) (hq : q ≠ 0)
    (h1 : z ^ 2 = s ∨ z ^ 2 = -s) (h2 : r ^ 2 * q = z) (h3 : IsSquare (q * r)) : nested s q = (z, r) := by
  obtain ⟨a1, a2, a3⟩ := nested_spec hp hs hq
  generalize nested s q = N at a1 a2 a3
  obtain ⟨z', r'⟩ := N
  simp only at a1 a2 a3
  have hz : z ≠ 0 := by
    rintro rfl
    rcases h1 with h | h
    · exact hs (by linear_combination -h)
    · exact hs (by linear_combination h)
  have hzz : z' ^ 2 = z ^ 2 := by
    rcases h1 with h | h
    · rw [a1, if_pos ⟨z, by linear_combination -h⟩, h]
    · rw [a1, if_neg fun h' => not_both hs h' ⟨z, by linear_combination -h⟩, h]
  have ez : z' = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hzz with h | h
    · exact h
    · exact (not_both (mul_ne_zero hz hq) ⟨r * q, by linear_combination -q * h2⟩
        ⟨r' * q, by linear_combination -q * a2 - q * h⟩).elim
  have hr : r ≠ 0 := by rintro rfl; exact hz (by linear_combination -h2)
  have hrr : r' ^ 2 = r ^ 2 := mul_right_cancel₀ hq (by rw [a2, h2, ez])
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrr with h | h
  · rw [ez, h]
  · exact (not_both (mul_ne_zero hq hr) h3 (by rw [h] at a3; simpa using a3)).elim

theorem addProj_reps {P Q : C.Point} {S T} (hP : Reps P S) (hQ : Reps Q T) : Reps (P + Q) (addProj S T) := by
  obtain ⟨X3, Y3, Z3, ε⟩ :=
    Formulas.add_complete_rcb_12m.shape S.1 S.2.1 S.2.2 T.1 T.2.1 T.2.2 (C.b : C.F)
  have h := Formulas.add_complete_rcb_12m.correct C.two_ne_zero' C.three_ne_zero' hP hQ ε (by
    rintro ⟨h2, hne⟩
    refine Curve.two_smul_ne_zero (sub_ne_zero.2 hne) ?_
    rw [two_zsmul, two_zsmul] at h2
    rw [two_nsmul]
    linear_combination (norm := abel1) h2)
  have e : addProj S T = (X3, Y3, Z3) := by
    refine Formulas.add_complete_rcb_12m.lines ε ?_
    intro xx yy zz xy yz xz u m n v w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    rfl
  rw [e]; exact h

/-- A nonzero solution of the homogeneous equation represents a point. -/
theorem reps_of_hom {X Y Z : C.F} (h : Y ^ 2 * Z = X ^ 3 - 3 * X * Z ^ 2 + C.b * Z ^ 3)
    (h0 : Z = 0 → Y ≠ 0) : Reps (toPt (X, Y, Z)) (X, Y, Z) := by
  by_cases hZ : Z = 0
  · subst hZ
    have hX : X = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination -h)
    exact Or.inl ⟨by simp [toPt], h0 rfl, hX, rfl⟩
  · exact (reps_of_eqn hZ (by unfold g; field_simp; linear_combination h)).1

namespace ConstsFourth
variable (k : ConstsFourth C)

theorem B_ne_zero : k.B ≠ 0 := left_ne_zero_of_mul_eq_one k.Binv_eq
theorem Binv_ne_zero : k.Binv ≠ 0 := right_ne_zero_of_mul_eq_one k.Binv_eq

theorem q_ne_zero (s : C.F) : k.q s ≠ 0 := by
  have h2 := C.two_ne_zero'
  by_cases hl : 1 - s = 0
  · have : k.q s = k.B * 2 ^ 12 := by
      have : s = 1 := by linear_combination -hl
      subst this; unfold q; ring
    rw [this]; exact mul_ne_zero k.B_ne_zero (pow_ne_zero _ h2)
  · intro hq
    obtain ⟨i, hi⟩ : ∃ i, i * (1 - s) = 1 := ⟨_, inv_mul_cancel₀ hl⟩
    have key : ∀ (n l : C.F), n = l ^ 2 + 16 * s → i * l = 1 →
        k.B * (n ^ 3 + k.K * s * l * l ^ 3) = 0 → g C (4 * k.B * n * i ^ 2) = 0 := by
      intro n l hn hi hq
      unfold g
      rw [← k.B_eq]
      rw [k.K_eq] at hq
      linear_combination 64 * k.B ^ 2 * i ^ 6 * hq
        + 192 * k.B * s * l ^ 4 * i ^ 6 * (k.B * k.Binv + 1) * k.Binv_eq
        - 12 * k.B * i ^ 2 * hn
        + (192 * k.B * s * i ^ 2 * ((i * l) ^ 3 + (i * l) ^ 2 + i * l + 1) - 12 * k.B * (i * l + 1)) * hi
    exact g_ne_zero _ (key _ _ rfl hi hq)

private theorem hom_of_key {X0 Z0 Y e r qq z i : C.F} (hZ : Z0 = i * z * e ^ 2) (hr : r ^ 2 * qq = z)
    (key : X0 ^ 3 - 3 * X0 * Z0 ^ 2 + C.b * Z0 ^ 3 = Y ^ 2 * (i * qq)) :
    Y ^ 2 * (Z0 * (r * e)) = (X0 * (r * e)) ^ 3 - 3 * (X0 * (r * e)) * (Z0 * (r * e)) ^ 2
      + C.b * (Z0 * (r * e)) ^ 3 := by
  linear_combination -(r * e) ^ 3 * key + Y ^ 2 * (r * e) * hZ - Y ^ 2 * i * r * e ^ 3 * hr

private theorem Binv_q (s : C.F) : k.Binv * k.q s
    = ((1 - s) ^ 2 + 16 * s) ^ 3 + -3 * k.Binv ^ 2 * s * (1 - s) * (1 - s) ^ 3 := by
  unfold q
  rw [k.K_eq]
  linear_combination (((1 - s) ^ 2 + 16 * s) ^ 3 + -3 * k.Binv ^ 2 * s * (1 - s) * (1 - s) ^ 3) * k.Binv_eq

private theorem b_Binv : (C.b : C.F) * k.Binv ^ 3 = 12 * k.Binv ^ 2 := by
  rw [← k.B_eq]; linear_combination 12 * k.Binv ^ 2 * k.Binv_eq

/-- The second point is valid whenever z^2 = s or -s (as sq says), r^2 q(s) = z and s is not 0. -/
theorem second_reps {sq : Prop} {s z r : C.F} (hs : s ≠ 0) (hz : z ^ 2 = if sq then s else -s)
    (hr : r ^ 2 * k.q s = z) : Reps (toPt (k.second sq s z r)) (k.second sq s z r) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    split_ifs at hz
    · exact hs (by linear_combination -hz)
    · exact hs (by linear_combination hz)
  have hr0 : r ≠ 0 := by rintro rfl; exact hz0 (by linear_combination -hr)
  by_cases h : sq
  · simp only [second, if_pos h] at hz ⊢
    refine reps_of_hom (hom_of_key rfl hr ?_) (fun _ => by simp)
    rw [k.Binv_q]
    subst hz
    linear_combination z ^ 3 * (1 + z) ^ 6 * k.b_Binv
  · simp only [second, if_neg h] at hz ⊢
    have hs' : s = -z ^ 2 := by linear_combination hz
    refine reps_of_hom (hom_of_key rfl hr ?_) ?_
    · rw [k.Binv_q, k.K_eq]
      have e2 : (k.sqrt2 * (1 - z) * (1 - s + 4 * z)) ^ 2 = 2 * ((1 - z) * (1 - s + 4 * z)) ^ 2 := by
        linear_combination ((1 - z) * (1 - s + 4 * z)) ^ 2 * k.sqrt2_sq
      rw [e2]
      subst hs'
      linear_combination (z * (2 * ((1 - z) * (1 - -z ^ 2 + 4 * z)) ^ 2)) ^ 3 * k.b_Binv
    · intro hZ hY
      have h2 := C.two_ne_zero'
      have hs2 : k.sqrt2 ≠ 0 := fun e => h2 (by rw [← k.sqrt2_sq, e]; ring)
      have he : k.sqrt2 * (1 - z) * (1 - s + 4 * z) = 0 := by
        by_contra he
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero k.Binv_ne_zero hz0) (pow_ne_zero 2 he))
          (mul_ne_zero hr0 he) hZ
      rw [k.K_eq] at hY
      rcases mul_eq_zero.1 he with he | he
      · have h1 : z = 1 := by
          have := (mul_eq_zero.1 he).resolve_left hs2
          linear_combination -this
        subst h1 hs'
        apply C.disc_ne
        rw [← k.B_eq]
        linear_combination 18 * k.B ^ 2 * hY + 108 * (k.B * k.Binv + 1) * k.Binv_eq
      · rw [he] at hY
        have hl : 1 - s ≠ 0 := fun e =>
          neg_one_not_isSquare (C := C) ⟨z, by linear_combination -hz - e⟩
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero C.three_ne_zero' (pow_ne_zero 2 k.Binv_ne_zero)) hs) hl
          (by linear_combination hY)

theorem second_neg (sq : Prop) (s z r : C.F) : toPt (k.second sq s z (-r)) = -toPt (k.second sq s z r) := by
  simp only [second]
  rw [← toPt_neg]
  congr 2
  · ring
  · congr 1; ring

/-- The first point. -/
theorem first_isAff {sq : Prop} {u v z : C.F} (hv : v ≠ 0) (hsq : sq ↔ IsSquare (g C (k.x0 + k.eta * u ^ 2)))
    (hz : z ^ 2 = (if sq then 1 else -1) * (g C (k.x0 + k.eta * u ^ 2) * v ^ 2)) :
    Reps (toPt (k.first sq u v z)) (k.first sq u v z) ∧
    if sq then IsAff (toPt (k.first sq u v z)) (k.x0 + k.eta * u ^ 2) (z / v)
    else u ≠ 0 ∧ IsAff (toPt (k.first sq u v z)) (k.toConsts.x1 - k.eta / u ^ 2) (z / (v * u ^ 3)) := by
  by_cases h : sq
  · simp only [first, if_pos h] at hz ⊢
    have eX : (k.x0 + k.eta * u ^ 2) * 1 * v / (1 ^ 3 * v) = k.x0 + k.eta * u ^ 2 := by field_simp
    have eY : z / (1 ^ 3 * v) = z / v := by simp
    have := reps_of_eqn (X := (k.x0 + k.eta * u ^ 2) * 1 * v) (Y := z) (Z := 1 ^ 3 * v) (by simpa using hv)
      (by rw [eX, eY, div_pow, hz]; field_simp)
    rwa [eX, eY] at this
  · simp only [first, if_neg h] at hz ⊢
    have hu : u ≠ 0 := by
      rintro rfl
      apply h
      rw [hsq]
      obtain ⟨w, hw⟩ := k.eta_isSquare
      have := k.toConsts.g_x0
      exact ⟨w ^ 3, by rw [show k.x0 + k.eta * 0 ^ 2 = k.x0 by ring, this, hw]; ring⟩
    have eX : (k.toConsts.x1 * u ^ 2 - k.eta) * u * v / (u ^ 3 * v) = k.toConsts.x1 - k.eta / u ^ 2 := by
      field_simp
    have eY : z / (u ^ 3 * v) = z / (v * u ^ 3) := by rw [mul_comm]
    have hm := k.toConsts.moebius (pow_ne_zero 2 hu)
    have := reps_of_eqn (X := (k.toConsts.x1 * u ^ 2 - k.eta) * u * v) (Y := z) (Z := u ^ 3 * v)
      (mul_ne_zero (pow_ne_zero 3 hu) hv)
      (by
        rw [eX, div_pow, hz, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 3 hu) hv))]
        linear_combination -v ^ 2 * hm)
    rw [eX, eY] at this
    exact ⟨this.1, hu, this.2⟩

theorem parts_reps (u v : C.F) :
    Reps (toPt (k.parts u v).1) (k.parts u v).1 ∧ Reps (toPt (k.parts u v).2) (k.parts u v).2 := by
  simp only [parts]
  have hv : (if v = 0 then 1 else v) ≠ 0 := by split_ifs with h <;> simp [h]
  generalize (if v = 0 then 1 else v) = v at hv
  have hs : g C (k.x0 + k.eta * u ^ 2) * v ^ 2 ≠ 0 := mul_ne_zero (g_ne_zero _) (pow_ne_zero 2 hv)
  have hi := isSquare_mul_sq_iff (a := g C (k.x0 + k.eta * u ^ 2)) hv
  obtain ⟨a1, a2, -⟩ := nested_spec k.p_mod hs (k.q_ne_zero _)
  set s := g C (k.x0 + k.eta * u ^ 2) * v ^ 2 with hsdef
  generalize nested s (k.q s) = N at a1 a2
  have hsq : N.1 ^ 2 = s ↔ IsSquare s := by
    constructor
    · intro h; exact ⟨N.1, by linear_combination -h⟩
    · intro h; rw [a1, if_pos h]
  have hz : N.1 ^ 2 = if N.1 ^ 2 = s then s else -s := by
    by_cases h : N.1 ^ 2 = s
    · rw [if_pos h, h]
    · rw [if_neg h, a1, if_neg (mt hsq.2 h)]
  refine ⟨(k.first_isAff hv (hsq.trans hi) ?_).1, k.second_reps hs (by convert hz) ?_⟩
  · by_cases h : N.1 ^ 2 = s
    · rw [if_pos h, one_mul]; exact h
    · rw [if_neg h] at hz ⊢; rw [hz]; ring
  · split_ifs
    · rw [neg_sq]; exact a2
    · exact a2

/-- On every input the code returns a valid triple of the point mapFourth. -/
theorem codeFourth_reps (u v : C.F) : Reps (k.mapFourth (u, v)) (k.codeFourth u v) :=
  addProj_reps (k.parts_reps u v).1 (k.parts_reps u v).2

end ConstsFourth

end HashToGroup.Proof
