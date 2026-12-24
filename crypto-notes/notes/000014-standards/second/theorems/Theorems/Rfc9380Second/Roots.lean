import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Theorems.Rfc9380Second.Maps

/-! The procedures of Appendices F, G.2 and I compute what sections 4 and 6 define. -/
namespace Standards.Rfc9380Second
open Entries Spec

theorem twos_eq (n : ℕ) : twos n = padicValNat 2 n := by
  fun_induction twos n with
  | case1 n h ih => 
    have : 2 ∣ n := by omega
    rw [ih, padicValNat.div this]; have := one_le_padicValNat_of_dvd h.2 this; omega
  | case2 n h => rcases eq_or_ne n 0 with rfl | _; exacts [by simp, (padicValNat.eq_zero_of_not_dvd (by omega)).symm]

section
variable {F : Type} [Field F] [DecidableEq F]

theorem descend_zero (i : ℕ) (t c : F) : descend i 0 t c = 0 := by
  induction i using Nat.strongRecOn generalizing t c with
  | _ i ih => rcases i with _ | _ | i <;> simp [descend, ih]

theorem descend_sq {j : ℕ} {z t c : F} (hc : c ^ 2 ^ j = -1) (ht : t ^ 2 ^ j = 1) :
    descend (j + 1) z t c ^ 2 * t = z ^ 2 := by
  induction j generalizing z t c with
  | zero => simp_all [descend]
  | succ j ih =>
    have c0 : c ≠ 0 := by rintro rfl; simp at hc
    rw [pow_succ', pow_mul] at hc; rw [pow_succ, pow_mul] at ht
    rw [descend]; split
    · exact ih hc ‹_›
    · have := ih (z := z * c) (t := t * c ^ 2) hc (by rw [mul_pow, hc, (sq_eq_one_iff.1 ht).resolve_left ‹_›]; simp)
      exact mul_right_cancel₀ (pow_ne_zero 2 c0) (by linear_combination this)

end

namespace Lawful
variable {F : Type} [Field F] [DecidableEq F] [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F]
  {β : Module.Basis (Fin (m F)) (ZMod (p F)) F} (h : Lawful β) {sqrt : F → F} {A B Z J K i u v x n d : F}
include h

section
omit [DecidableEq F]

private theorem split : ∃ j k, twos (q F - 1) = j + 1 ∧ oddPart F = 2 * k + 1 ∧ q F / 2 = (2 * k + 1) * 2 ^ j := by
  have := h.odd_q
  have e : 2 ^ twos (q F - 1) * oddPart F = q F - 1 := Nat.mul_div_cancel' (twos_eq _ ▸ pow_padicValNat_dvd)
  have odd : ¬2 ∣ oddPart F := fun ⟨k, hk⟩ => pow_succ_padicValNat_not_dvd (p := 2) (n := q F - 1) (by omega)
    ⟨k, by rw [← twos_eq, pow_succ, mul_assoc, ← hk, e]⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := twos (q F - 1)) fun z => by simp [z] at e; omega
  refine ⟨j, oddPart F / 2, hj, by omega, ?_⟩
  rw [show 2 * (oddPart F / 2) + 1 = oddPart F by omega]
  rw [hj, pow_succ, mul_comm, ← mul_assoc, mul_comm] at e; omega

private theorem euler_neg (hx : ¬IsSquare x) : x ^ (q F / 2) = -1 :=
  ((h.euler (by rintro rfl; simp at hx)).resolve_left (hx ·.1)).2

omit h [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F] in
private theorem isSquare_div (hd : d ≠ 0) (k : ℕ) : IsSquare (n * d ^ (2 * k + 1)) ↔ IsSquare (n / d) :=
  ⟨fun ⟨r, e⟩ => ⟨r / d ^ (k + 1), by rw [div_mul_div_comm, ← e, div_eq_div_iff hd (by simp [hd])]; ring⟩,
    fun ⟨r, e⟩ => ⟨r * d ^ (k + 1), by rw [(div_eq_iff hd).1 e]; ring⟩⟩

/-- If `q / 2 = a * b`, then `ε = (n * d^(2k + 1))^a` has `ε^b = ±1`. -/
private theorem character (hd : d ≠ 0) (hn : n ≠ 0) (k : ℕ) {a b : ℕ} (e : q F / 2 = a * b) :
    IsSquare (n / d) ∧ ((n * d ^ (2 * k + 1)) ^ a) ^ b = 1 ∨ ¬IsSquare (n / d) ∧ ((n * d ^ (2 * k + 1)) ^ a) ^ b = -1 := by
  rw [← pow_mul, ← e, ← isSquare_div hd k]; exact h.euler (by simp [hd, hn])

theorem root3_sq (hq : q F % 4 = 3) (hd : d ≠ 0) :
    IsSquare (n / d) ∧ root3 n d ^ 2 * d = n ∨ ¬IsSquare (n / d) ∧ n ≠ 0 ∧ root3 n d ^ 2 * d = -n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [root3]
  have : root3 n d ^ 2 * d = ((n * d ^ (2 * 1 + 1)) ^ (2 * ((q F - 3) / 4) + 1)) ^ 1 * n := by rw [root3]; ring
  rcases h.character hd hn 1 (a := 2 * ((q F - 3) / 4) + 1) (b := 1) (by omega) with e | e <;> simp_all

theorem root5_sq (hq : q F % 8 = 5) (hd : d ≠ 0) : ∃ ε, root5 n d ^ 2 * d = ε * n ∧
    (IsSquare (n / d) ∧ ε ^ 2 = 1 ∨ ¬IsSquare (n / d) ∧ n ≠ 0 ∧ ε ^ 2 = -1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp [root5]⟩
  exact ⟨(n * d ^ (2 * 3 + 1)) ^ (2 * ((q F - 5) / 8) + 1), by rw [root5]; ring,
    by simpa [hn] using h.character hd hn 3 (b := 2) (by omega)⟩

/-- I.1. -/
theorem sqrt3mod4_isSqrt (hq : q F % 4 = 3) : IsSqrt (sqrt3mod4 : F → F) := fun x hx => by
  have : sqrt3mod4 x = root3 x 1 := by simp [sqrt3mod4, root3, ← pow_succ, show (q F - 3) / 4 + 1 = (q F + 1) / 4 by omega]
  have := h.root3_sq (n := x) hq one_ne_zero
  simp_all

end

/-- I.2. -/
theorem sqrt5mod8_isSqrt (hq : q F % 8 = 5) (hi : i ^ 2 = -1) : IsSqrt (sqrt5mod8 i) := fun x hx => by
  have : x ^ ((q F + 3) / 8) = root5 x 1 := by simp [root5, ← pow_succ, show (q F - 5) / 8 + 1 = (q F + 3) / 8 by omega]
  obtain ⟨ε, e, _⟩ := h.root5_sq (n := x) hq one_ne_zero
  simp only [sqrt5mod8, this, div_one] at *
  grind

/-- I.3. -/
theorem sqrt9mod16_isSqrt {c1 c2 c3 : F} (hq : q F % 16 = 9) (h1 : c1 ^ 2 = -1) (h2 : c2 ^ 2 = c1) (h3 : c3 ^ 2 = -c1) :
    IsSqrt (sqrt9mod16 c1 c2 c3) := fun x hx => by
  simp only [sqrt9mod16]
  cases e : List.find? _ _ with
  | some r => simpa using List.find?_some e
  | none =>
    rcases eq_or_ne x 0 with rfl | x0
    · simp [show (q F + 7) / 16 ≠ 0 by omega]
    have := h.character one_ne_zero x0 0 (a := 2 * (q F / 16) + 1) (b := 4) (by omega)
    have r : (x ^ ((q F + 7) / 16)) ^ 2 = x ^ (2 * (q F / 16) + 1) * x := by
      rw [show (q F + 7) / 16 = q F / 16 + 1 by omega]; ring
    simp only [List.find?_eq_none, List.forall_mem_cons, decide_eq_true_eq, mul_pow, r, Option.elim_none, h1, h2, h3] at e ⊢
    simp only [hx, one_pow, mul_one, div_one] at this
    generalize x ^ (2 * (q F / 16) + 1) = ε at *
    have : (ε - 1) * ((ε + 1) * ((c1 * ε - 1) * (c1 * ε + 1))) = 0 := by grind
    grind

/-- I.4. -/
theorem tonelliShanks_isSqrt (hZ : ¬IsSquare Z) : IsSqrt (tonelliShanks Z) := fun x hx => by
  obtain ⟨j, k, hj, hk, e⟩ := h.split
  simp only [tonelliShanks, hj, hk, show (2 * k + 1 - 1) / 2 = k by omega]
  rcases eq_or_ne x 0 with rfl | x0
  · simp [descend_zero]
  have := descend_sq (j := j) (z := x ^ k * x) (t := (x ^ k) ^ 2 * x) (c := Z ^ (2 * k + 1))
    (by rw [← pow_mul, ← e, h.euler_neg hZ])
    (by rw [← pow_mul, ← pow_succ, mul_comm k, ← pow_mul, ← e]; exact ((h.euler x0).resolve_right (·.1 hx)).2)
  exact mul_right_cancel₀ (show (x ^ k) ^ 2 * x ≠ 0 by simp [x0]) (by linear_combination this)

/-- F.2.1.1, if `u ≠ 0`. -/
theorem sqrtRatio_spec (hZ : ¬IsSquare Z) (hu : u ≠ 0) (hv : v ≠ 0) :
    SqrtRatio Z u v (sqrtRatio Z u v).1 (sqrtRatio Z u v).2 := by
  obtain ⟨j, k, hj, hk, e⟩ := h.split
  have Z0 : Z ≠ 0 := by rintro rfl; simp at hZ
  have : (-1 : F) ≠ 1 := fun e => h.two_ne (by linear_combination -e)
  simp only [sqrtRatio, hj, hk, show 2 * k / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
    Nat.add_sub_cancel]
  generalize 2 ^ (j + 1) - 1 = a
  have χ := h.character hv hu a e
  rw [show (u * v ^ (2 * a + 1)) ^ (2 * k + 1) = ((u * v ^ (2 * a + 1)) ^ k * v ^ a) ^ 2 * u * v by ring] at χ
  have w0 : (u * v ^ (2 * a + 1)) ^ k * v ^ a ≠ 0 := by simp [hu, hv]
  generalize (u * v ^ (2 * a + 1)) ^ k * v ^ a = w at *
  have hc : (Z ^ (2 * k + 1)) ^ 2 ^ j = -1 := by rw [← pow_mul, ← e, h.euler_neg hZ]
  split_ifs with t
  · refine ⟨by grind, mul_right_cancel₀ (show w ^ 2 * u ≠ 0 by simp [*]) ?_⟩
    simp only [ite_true]; linear_combination descend_sq (z := w * u) hc t
  · refine ⟨by grind, mul_right_cancel₀ (show w ^ 2 * u * Z ^ (2 * k + 1) ≠ 0 by simp [*]) ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    linear_combination descend_sq (z := w * u * Z ^ (k + 1)) (t := w ^ 2 * u * v * Z ^ (2 * k + 1)) hc
      (by rw [mul_pow, hc]; grind)

/-- F.2.1.1: for `u = 0` the procedure gives False, and the description of its output asks for True. -/
theorem sqrtRatio_zero : sqrtRatio Z 0 v = (false, 0) ∧ ¬SqrtRatio Z 0 v false 0 := by
  have := h; simp [sqrtRatio, descend_zero, SqrtRatio]

/-- F.2.1.2. -/
theorem sqrtRatio3mod4_spec {c2 : F} (hq : q F % 4 = 3) (h2 : c2 ^ 2 = -Z) (hv : v ≠ 0) :
    SqrtRatio Z u v (sqrtRatio3mod4 c2 u v).1 (sqrtRatio3mod4 c2 u v).2 := by
  have := h.root3_sq (n := u) hq hv; have := h.two_ne
  simp only [sqrtRatio3mod4, SqrtRatio]; grind

/-- F.2.1.3. -/
theorem sqrtRatio5mod8_spec {c3 : F} (hq : q F % 8 = 5) (hi : i ^ 2 = -1) (h3 : c3 ^ 2 = Z / i) (hv : v ≠ 0) :
    SqrtRatio Z u v (sqrtRatio5mod8 Z i c3 u v).1 (sqrtRatio5mod8 Z i c3 u v).2 := by
  obtain ⟨ε, e, hε⟩ := h.root5_sq (n := u) hq hv
  have := h.two_ne
  obtain rfl : Z = c3 ^ 2 * i := by rw [h3, div_mul_cancel₀]; rintro rfl; simp at hi
  simp only [sqrtRatio5mod8, SqrtRatio]
  generalize root5 u v = y at *
  rcases hε with ⟨sq, hε⟩ | ⟨sq, u0, hε⟩
  · have : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    grind
  · have : (ε - i) * (ε + i) = 0 := by linear_combination hε - hi
    grind

omit [DecidableEq F] in
theorem signed_congr {s} {y : F} (e : x ^ 2 = y ^ 2) : signed s x = signed s y :=
  (h.signed_eq_iff .rfl).2 (e ▸ (h.signed_eq_iff .rfl).1 rfl)

/-- F.1. -/
theorem svdwStraight_eq :
    svdwStraight sqrt A B Z (signed false (sqrt (-g A B Z * (3 * Z ^ 2 + 4 * A)))) u = svdw sqrt A B Z u := by
  simp only [svdwStraight, svdw, svdwCandidates, h.inv0_eq]
  generalize signed false (sqrt _) = c, u ^ 2 * g A B Z = t
  by_cases e : (1 + t) * (1 - t) = 0
  · simp only [mul_comm (1 - t), e]; split_ifs <;> simp_all
  · have ⟨_, _⟩ := not_or.1 (mt mul_eq_zero.2 e)
    rw [show u * (1 - t) * ((1 - t) * (1 + t))⁻¹ * c = u * c / (1 + t) by field_simp,
      show ((1 + t) ^ 2 * ((1 - t) * (1 + t))⁻¹) ^ 2 * (-4 * g A B Z / (3 * Z ^ 2 + 4 * A)) + Z =
        Z - 4 * g A B Z / (3 * Z ^ 2 + 4 * A) * ((1 + t) / (1 - t)) ^ 2 by field_simp; ring]
    simp only [e]; split_ifs <;> simp_all

/-- F.2, if `ratio` meets its description on the values of `g`. -/
theorem sswuStraight_eq {ratio : F → F → Bool × F} (hs : IsSqrt sqrt) (hA : A ≠ 0) (hZ : ¬IsSquare Z)
    (four : IsSquare (g A B (B / (Z * A))))
    (hr : ∀ x d, d ≠ 0 → SqrtRatio Z (g A B x * d) d (ratio (g A B x * d) d).1 (ratio (g A B x * d) d).2) :
    sswuStraight ratio A B Z u = sswu sqrt A B Z u := by
  have Z0 : Z ≠ 0 := by rintro rfl; simp at hZ
  simp only [sswuStraight, sswu, show ∀ t : F, t * (t + 1) = t ^ 2 + t from fun t => by ring]
  set t := Z * u ^ 2 with ht
  set d := A * if t ^ 2 + t = 0 then Z else -(t ^ 2 + t) with hd
  set x₁ := if t ^ 2 + t = 0 then B / (Z * A) else -B / A * (1 + 1 / (t ^ 2 + t)) with hx
  have d0 : d ≠ 0 := by rw [hd]; split_ifs with e; exacts [mul_ne_zero hA Z0, mul_ne_zero hA (neg_ne_zero.2 e)]
  have n : B * (t ^ 2 + t + 1) = x₁ * d := by
    rw [hx, hd]; generalize t ^ 2 + t = s; split_ifs with e
    · simp [e]; field_simp
    · field_simp
  obtain ⟨b, e⟩ := hr x₁ (d ^ 3) (by simp [d0])
  rw [n, show (x₁ * d) ^ 3 + A * (x₁ * d) * d ^ 2 + B * d ^ 3 = g A B x₁ * d ^ 3 by rw [g]; ring]
  rw [mul_div_cancel_right₀ _ (by simp [d0])] at b
  generalize ratio _ _ = r at *
  obtain ⟨_ | _, y⟩ := r
  · have sq : ¬IsSquare (g A B x₁) := by simpa using b
    have t0 : t ^ 2 + t ≠ 0 := fun e => sq (by rwa [hx, if_yes e])
    have : g A B (t * x₁) = (t * u * y) ^ 2 := by
      have : y ^ 2 = Z * g A B x₁ := mul_left_cancel₀ (pow_ne_zero 3 d0) (by simp at e; linear_combination e)
      rw [hd, if_no t0] at n
      rw [mul_pow, this, ht]; rw [ht] at n; simp only [g]; linear_combination (1 - Z * u ^ 2) * n
    simp only [h.isSquare_iff, sq, ite_false, ← mul_assoc, mul_div_cancel_right₀ _ d0]
    rw [h.signed_congr ((hs _ (this ▸ .sq _)).trans this)]
  · have sq : IsSquare (g A B x₁) := by simpa using b
    simp only [h.isSquare_iff, sq, ite_true, mul_div_cancel_right₀ _ d0]
    rw [h.signed_congr (x := y) (y := sqrt _) (mul_left_cancel₀ (pow_ne_zero 3 d0) (by simp at e; rw [hs _ sq]; linear_combination e))]

omit h [Fact (p F).Prime] [Algebra (ZMod (p F)) F] in
/-- The common form of F.3 and G.2: `t` is `Z * u^2`, or 0 in the exceptional case, and `r = g(x1)`. -/
private theorem elligator2_eq {t r : F} (hK : K ≠ 0) (ht : t = if Z * u ^ 2 = -1 then 0 else Z * u ^ 2)
    (hr : r = numerator J K ((1 + t) * K) / (((1 + t) * K) ^ 3 * K ^ 2)) : 1 + t ≠ 0 ∧ elligator2 sqrt J K Z u =
      if isSquare r then (-J / (1 + t), K * signed true (sqrt r)) else (-J * t / (1 + t), K * signed false (sqrt (t * r))) := by
  have t1 : 1 + t ≠ 0 := by grind
  have s : (if 1 + Z * u ^ 2 = 0 then -J else -J / (1 + Z * u ^ 2)) = -J / (1 + t) := by grind
  have e₁ : ((-J / (1 + t)) ^ 3 + J * (-J / (1 + t)) ^ 2 + -J / (1 + t)) / K ^ 3 = r := by
    rw [hr, numerator]; field_simp; ring
  have e₂ : -(-J / (1 + t)) - J = -J * t / (1 + t) := by field_simp; ring
  have e₃ : ((-J * t / (1 + t)) ^ 3 + J * (-J * t / (1 + t)) ^ 2 + -J * t / (1 + t)) / K ^ 3 = t * r := by
    rw [hr, numerator]; field_simp; ring
  refine ⟨t1, ?_⟩
  simp only [elligator2, s, e₁, e₂]
  split_ifs with c <;> simp only [c, e₁, e₃]

/-- F.3. -/
theorem elligator2Straight_eq (hK : K ≠ 0) : elligator2Straight sqrt J K Z u = elligator2 sqrt J K Z u := by
  obtain ⟨t1, e⟩ := elligator2_eq (sqrt := sqrt) (J := J) (Z := Z) (u := u) hK rfl rfl
  simp only [e, elligator2Straight, h.inv0_eq]
  generalize (if Z * u ^ 2 = -1 then 0 else Z * u ^ 2) = t at *
  rw [add_comm t, show (-(J / K) * (1 + t)⁻¹) ^ 3 + J / K * (-(J / K) * (1 + t)⁻¹) ^ 2 + 1 / K ^ 2 * (-(J / K) * (1 + t)⁻¹) =
    numerator J K ((1 + t) * K) / (((1 + t) * K) ^ 3 * K ^ 2) by rw [numerator]; field_simp; ring]
  split_ifs <;> refine Prod.ext ?_ (mul_comm ..) <;> field_simp; ring

theorem choose3_eq {t : F} (hs : IsSqrt sqrt) (hq : q F % 4 = 3) (hd : d ≠ 0) (ht : t = if u ^ 2 = 1 then 0 else u ^ 2) :
    choose3 J u t n d =
      if isSquare (n / d) then (-J, signed true (sqrt (n / d))) else (t * J, signed false (sqrt (-t * (n / d)))) := by
  have := h.two_ne
  simp only [choose3]
  rcases h.root3_sq (n := n) hq hd with ⟨sq, e⟩ | ⟨sq, n0, e⟩
  · rw [if_yes e, if_yes ((h.isSquare_iff _).2 sq), h.signed_congr ((hs _ sq).trans ((eq_div_iff hd).2 e).symm)]
  · have : -t * (n / d) = (if u ^ 2 = 1 then 0 else root3 n d * u) ^ 2 := by grind
    rw [if_no (by grind), if_no (mt (h.isSquare_iff _).1 sq), h.signed_congr ((hs _ (this ▸ .sq _)).trans this)]

omit [DecidableEq F] in
theorem not_isSquare_two (hq : q F % 8 = 5) : ¬IsSquare (2 : F) := by
  have := h.finite; have := Fintype.ofFinite F
  rw [FiniteField.isSquare_two_iff, ← Nat.card_eq_fintype_card, h.card]; omega

theorem choose5_eq (hs : IsSqrt sqrt) (hq : q F % 8 = 5) (hi : i ^ 2 = -1) (hd : d ≠ 0) :
    choose5 i J u (2 * u ^ 2) n d = if isSquare (n / d) then (-J, signed true (sqrt (n / d)))
      else (-J * (2 * u ^ 2), signed false (sqrt (2 * u ^ 2 * (n / d)))) := by
  have := h.two_ne
  obtain ⟨ε, e, hε⟩ := h.root5_sq (n := n) hq hd
  obtain ⟨η, e', hη⟩ := h.root5_sq (n := 2) hq one_ne_zero
  simp only [choose5, show (2 : F) ^ ((q F + 3) / 8) = root5 2 1 by
    simp [root5, ← pow_succ, show (q F - 5) / 8 + 1 = (q F + 3) / 8 by omega]]
  simp only [div_one, h.not_isSquare_two hq, false_and, false_or] at hη
  generalize root5 n d = y, root5 (2 : F) 1 = c at *
  rcases hε with ⟨sq, hε⟩ | ⟨sq, n0, hε⟩
  · have : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    have : (if y ^ 2 * d = n then y else y * i) ^ 2 * d = n := by grind
    rw [if_yes this, if_yes ((h.isSquare_iff _).2 sq), h.signed_congr ((hs _ sq).trans ((eq_div_iff hd).2 this).symm)]
  · have : (ε * η - 1) * (ε * η + 1) = 0 := by grind
    have : 2 * u ^ 2 * (n / d) = (if (y * u * c) ^ 2 * d = n * (2 * u ^ 2) then y * u * c else y * u * c * i) ^ 2 := by
      rw [← mul_div_assoc, div_eq_iff hd]; grind
    rw [if_no (by grind), if_no (mt (h.isSquare_iff _).1 sq), h.signed_congr ((hs _ (this ▸ .sq _)).trans this)]

/-- G.2.5. -/
theorem elligator2_3mod4_eq (hs : IsSqrt sqrt) (hq : q F % 4 = 3) (hK : K ≠ 0) :
    (elligator2_3mod4 J K u).xd ≠ 0 ∧ (elligator2_3mod4 J K u).affine = elligator2 sqrt J K (-1) u := by
  simp only [elligator2_3mod4, Ratios.affine]
  generalize ht : (if u ^ 2 = 1 then 0 else u ^ 2) = t
  obtain ⟨t1, e⟩ := elligator2_eq (sqrt := sqrt) (J := J) (Z := -1) (u := u) (t := -t) hK (by grind) rfl
  rw [← sub_eq_add_neg] at e t1
  rw [e, h.choose3_eq hs hq (by simp [*]) ht.symm]
  refine ⟨by simp [*], ?_⟩
  split_ifs <;> refine Prod.ext ?_ ?_ <;> field_simp

/-- G.2.6. -/
theorem elligator2_5mod8_eq (hs : IsSqrt sqrt) (hq : q F % 8 = 5) (hi : i ^ 2 = -1) (hK : K ≠ 0) :
    (elligator2_5mod8 i J K u).xd ≠ 0 ∧ (elligator2_5mod8 i J K u).affine = elligator2 sqrt J K 2 u := by
  simp only [elligator2_5mod8, Ratios.affine]
  have : 2 * u ^ 2 ≠ -1 := fun e => h.not_isSquare_two hq ⟨2 * u * i, by linear_combination 2 * e - 4 * u ^ 2 * hi⟩
  obtain ⟨t1, e⟩ := elligator2_eq (sqrt := sqrt) (J := J) (Z := 2) (u := u) hK (if_no this ..).symm rfl
  rw [add_comm] at e t1
  rw [e, h.choose5_eq hs hq hi (by simp [*])]
  refine ⟨by simp [*], ?_⟩
  generalize 2 * u ^ 2 = t at *
  split_ifs <;> refine Prod.ext ?_ ?_ <;> field_simp

omit h [Fact (p F).Prime] [Algebra (ZMod (p F)) F] in
/-- G.2.1, G.2.3: the case `K = 1` of G.2.6 and G.2.5. -/
theorem K_eq_one : elligator2Curve25519 i J u = elligator2_5mod8 i J 1 u ∧ elligator2Curve448 J u = elligator2_3mod4 J 1 u := by
  simp only [elligator2Curve25519, elligator2_5mod8, elligator2Curve448, elligator2_3mod4, numerator, mul_one, one_pow]
  constructor <;> congr 3 <;> ring

omit h [Fact (p F).Prime] [Algebra (ZMod (p F)) F] [Entries F] in
theorem affine_orIdentity (R : Ratios F) : R.orIdentity.affine = R.edwards := by
  unfold Ratios.orIdentity Ratios.edwards; split <;> simp [Ratios.affine]

omit h [Fact (p F).Prime] [Algebra (ZMod (p F)) F] [Entries F] in
private theorem edwards_smul {R : Ratios F} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (⟨a * R.xn, a * R.xd, b * R.yn, b * R.yd⟩ : Ratios F).edwards = R.edwards := by
  simp [Ratios.edwards, mul_div_mul_left, *]

/-- G.2.2. -/
theorem elligator2Edwards25519_eq {c : F} (hs : IsSqrt sqrt) (hq : q F % 8 = 5) (hi : i ^ 2 = -1) :
    (elligator2Edwards25519 i c J u).affine = (birational c (elligator2 sqrt J 1 2 u)).edwards := by
  obtain ⟨d0, e⟩ := h.elligator2_5mod8_eq (J := J) (u := u) hs hq hi one_ne_zero
  have : (elligator2_5mod8 i J 1 u).yd = 1 := rfl
  rw [elligator2Edwards25519, affine_orIdentity, K_eq_one.1, ← e, ← edwards_smul (R := birational ..) d0 d0, Ratios.affine, birational, this]
  congr 2 <;> field_simp

/-- G.2.4. -/
theorem elligator2Edwards448_eq (hs : IsSqrt sqrt) (hq : q F % 4 = 3) :
    (elligator2Edwards448 J u).affine = (fourIsogeny (elligator2 sqrt J 1 (-1) u)).edwards := by
  obtain ⟨d0, e⟩ := h.elligator2_3mod4_eq (J := J) (u := u) hs hq one_ne_zero
  have : (elligator2_3mod4 J 1 u).yd = 1 := rfl
  rw [elligator2Edwards448, (K_eq_one (i := 0)).2, ← e, ← edwards_smul (R := fourIsogeny _) (pow_ne_zero 4 d0) (pow_ne_zero 5 d0)]
  generalize elligator2_3mod4 J 1 u = R at *
  obtain ⟨xn, xd, yn, yd⟩ := R
  simp only [affine_orIdentity]
  simp only [Ratios.affine, fourIsogeny] at *
  subst this
  congr 2 <;> field_simp

end Lawful
end Standards.Rfc9380Second
