import Proof.Sum
import Proof.FourthRoot.Factors

/-! # The total branch whose ordinate feeds a second map

With s = g(x0 + eta u^2) v^2 and z^2 = s or -s, the quotient z / v is the ordinate of the total branch and s is
independent of the point, given the branch. So any second point that depends on s and the parity of u can be
added. -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

namespace Consts
variable (k : Consts C)

/-- The nonzero inputs of one case of the total branch. -/
abbrev Case (e : Bool) := {u : C.F // u ≠ 0 ∧ (IsSquare (g C (k.x0 + k.eta * u ^ 2)) ↔ e = true)}

/-- The nonzero squares or the nonsquares, with a bit. -/
abbrev Coin (C : Curve) (e : Bool) := {s : C.F // s ≠ 0 ∧ (IsSquare s ↔ e = true)} × Bool

theorem card_coin (e : Bool) : (Fintype.card (Coin C e) : ℝ) = C.p - 1 := by
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_bool, mul_comm]
  have := card_sq_class (C := C) e
  rw [← Nat.cast_one, ← Nat.cast_sub C.p_prime.one_le, ← this]

theorem card_case : (Fintype.card (k.Case true) : ℝ) + Fintype.card (k.Case false) = C.p - 1 := by
  have := card_filter_add_card_filter_not (s := univ.erase (0 : C.F))
    fun u => IsSquare (g C (k.x0 + k.eta * u ^ 2))
  rw [card_erase_of_mem (mem_univ _), card_univ, card_F] at this
  rw [Fintype.card_subtype, Fintype.card_subtype, ← Nat.cast_add, ← Nat.cast_one,
    ← Nat.cast_sub C.p_prime.one_le, ← this]
  congr 3 <;> ext u <;> simp

private theorem fibre_case (e : Bool) (P : C.Point) :
    fibre (fun u : k.Case e => k.mapTotal u) P
      = #{u : C.F | (u ≠ 0 ∧ (IsSquare (g C (k.x0 + k.eta * u ^ 2)) ↔ e = true)) ∧ k.mapTotal u = P} := by
  rw [fibre_eq_card]
  exact card_bij (fun u _ => u.1) (fun u h => by simpa using ⟨u.2, by simpa using h⟩)
    (fun _ _ _ _ h => Subtype.ext h) fun u h => ⟨⟨u, (mem_filter.1 h).2.1⟩, by simpa using (mem_filter.1 h).2.2, rfl⟩

private theorem two_mul_fibre_case (e : Bool) {P : C.Point} (hP : P ≠ 0) :
    2 * (fibre (fun u : k.Case e => k.mapTotal u) P : ℤ)
      = if e then xchi k.x0 P + 1 - (if xOf P = k.x0 then 1 else 0) else 1 - xchi k.x1 P := by
  have hx (c : C.F) : xchi c P = quadraticChar C.F (xOf P - c) := by
    cases P with
    | zero => exact absurd rfl hP
    | some x y h => simp only [xchi, xOf]
  have he := k.eta_ne_zero
  have hY := yOf_ne_zero hP
  have hW' := k.otherW_ne_zero hP
  have s1 {t : C.F} (h : t ^ 2 = (xOf P - k.x0) / k.eta) : IsSquare (g C (k.x0 + k.eta * t ^ 2)) := by
    rw [(k.direct_iff _).2 h, yOf_sq hP]; exact ⟨_, sq _⟩
  have s2 {t : C.F} (h : t ^ 2 = k.eta / (k.x1 - xOf P)) :
      t ≠ 0 ∧ ¬IsSquare (g C (k.x0 + k.eta * t ^ 2)) := by
    have ht : t ≠ 0 := by rintro rfl; exact hW' (by rw [← h]; ring)
    have e2 : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [k.g_other hP h]; ring
    rw [e2, isSquare_neg_iff (pow_ne_zero _ (mul_ne_zero hY (pow_ne_zero _ ht))), not_not]
    exact ⟨ht, _, sq _⟩
  rw [fibre_case, hx, hx]
  simp only [k.mapTotal_eq_iff hP]
  cases e
  · have h1 := sub_ne_zero.2 (k.x_ne_x1 hP)
    rw [filter_congr (q := fun t => t ^ 2 = k.eta / (k.x1 - xOf P) ∧ root (-(yOf P * t ^ 3) ^ 2) = yOf P * t ^ 3)
      fun t _ => ⟨fun h => h.2.resolve_left fun a => by simpa [s1 a.1] using h.1.2,
        fun h => ⟨⟨(s2 h.1).1, by simp [(s2 h.1).2]⟩, .inr h⟩⟩, k.card_other_root hP]
    have b : IsSquare (k.eta / (k.x1 - xOf P)) ↔ ¬IsSquare (xOf P - k.x1) := by
      rw [← isSquare_neg_iff h1, neg_sub]
      exact ⟨fun h => by simpa [he] using k.eta_isSquare.div h, fun h => k.eta_isSquare.div h⟩
    by_cases q : IsSquare (xOf P - k.x1)
    · simp [b, q, (quadraticChar_one_iff_isSquare h1).2 q]
    · simp [b, q, quadraticChar_neg_one_iff_not_isSquare.2 q]
  · by_cases h0 : xOf P = k.x0
    · rw [filter_false_of_mem]
      · simp [h0]
      · rintro t - ⟨⟨ht, hs⟩, h | h⟩
        · exact ht (by simpa [h0] using h.1)
        · exact (s2 h.1).2 (hs.2 rfl)
    · have h1 := sub_ne_zero.2 h0
      have hW := div_ne_zero h1 he
      rw [filter_congr (q := fun t => t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P))
        fun t _ => ⟨fun h => h.2.resolve_right fun a => (s2 a.1).2 (h.1.2.2 rfl),
          fun h => ⟨⟨by rintro rfl; exact hW (by rw [← h.1]; ring), by simp [s1 h.1]⟩, .inl h⟩⟩,
        k.card_direct_root hP h0]
      have a : IsSquare ((xOf P - k.x0) / k.eta) ↔ IsSquare (xOf P - k.x0) :=
        ⟨fun h => by simpa [he] using h.mul k.eta_isSquare, fun h => h.div k.eta_isSquare⟩
      by_cases q : IsSquare (xOf P - k.x0)
      · simp [a, q, h0, (quadraticChar_one_iff_isSquare h1).2 q]
      · simp [a, q, h0, quadraticChar_neg_one_iff_not_isSquare.2 q]

/-- The character sums of the two cases. -/
theorem norm_sum_case_le (e : Bool) (ψ : AddChar C.Point ℂ) (hψ : ψ ≠ 1) :
    ‖∑ u : k.Case e, ψ (k.mapTotal u)‖ ≤ √(C.p : ℝ) + if e then 2 else 1 := by
  have z : fibre (fun u : k.Case e => k.mapTotal u) 0 = 0 := by
    rw [fibre_eq_card, card_eq_zero, filter_eq_empty_iff]; exact fun u _ => k.mapTotal_ne_zero u
  have x0 (c : C.F) : xchi c (0 : C.Point) = 0 := rfl
  have pt (P : C.Point) : 2 * ((fibre (fun u : k.Case e => k.mapTotal u) P : ℂ) * ψ P)
      = (if e then xchi k.x0 P * ψ P - (if P ≠ 0 ∧ xOf P = k.x0 then ψ P else 0) else -(xchi k.x1 P * ψ P))
        + ψ P - if P = 0 then 1 else 0 := by
    by_cases hP : P = 0
    · subst hP; cases e <;> simp [z, x0]
    · have := congrArg (Int.cast : ℤ → ℂ) (k.two_mul_fibre_case e hP)
      cases e <;> simp only [hP, ne_eq, not_false_eq_true, true_and, if_true, if_false, Bool.false_eq_true] at this ⊢
      · push_cast at this; linear_combination ψ P * this
      · split_ifs at this ⊢ <;> push_cast at this <;> linear_combination ψ P * this
  have hε : ‖∑ P, if P ≠ 0 ∧ xOf P = k.x0 then ψ P else 0‖ ≤ 2 := by
    rw [← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast k.card_above_x0
  have h0 := weil C k.x0 ψ
  have h1 := weil C k.x1 ψ
  have e2 := sum_congr rfl fun P (_ : P ∈ univ) => pt P
  rw [← mul_sum, ← sum_comp_eq (fun u : k.Case e => k.mapTotal u) fun P => ψ P, sum_sub_distrib, sum_add_distrib,
    AddChar.sum_eq_zero_of_ne_one hψ, add_zero, sum_ite_eq', if_pos (mem_univ _)] at e2
  have e3 := congrArg norm e2
  rw [norm_mul, Complex.norm_ofNat] at e3
  have t := e3.le.trans (norm_sub_le _ _)
  rw [norm_one] at t
  cases e
  · simp only [Bool.false_eq_true, if_false, sum_neg_distrib, norm_neg] at t ⊢
    linarith
  · simp only [if_true, sum_sub_distrib] at t ⊢
    linarith [norm_sub_le (∑ P, (xchi k.x0 P : ℂ) * ψ P) (∑ P, if P ≠ 0 ∧ xOf P = k.x0 then ψ P else 0)]

/-- P is the point of the total branch at u or -u whose ordinate is given by z / v. -/
def IsFirst (P : C.Point) (u v z : C.F) : Prop :=
  if IsSquare (g C (k.x0 + k.eta * u ^ 2)) then IsAff P (k.x0 + k.eta * u ^ 2) (z / v)
  else IsAff P (k.x1 - k.eta / u ^ 2) (z / (v * u ^ 3))

theorem IsFirst.unique {P Q : C.Point} {u v z : C.F} (h : k.IsFirst P u v z) (h' : k.IsFirst Q u v z) : P = Q := by
  unfold IsFirst at h h'
  split_ifs at h h' <;> exact h.point_eq h'

/-- The input that belongs to a point of the total branch, a value s with its root z, and a parity. -/
noncomputable def inputOf (w z : C.F) (b : Bool) : C.F × C.F :=
  let u := if odd w ↔ b = true then w else -w
  (u, if IsSquare (g C (k.x0 + k.eta * w ^ 2)) then z / yOf (k.mapTotal w) else z / (yOf (k.mapTotal w) * u ^ 3))

theorem inputOf_spec {w s z : C.F} (b : Bool) (hw : w ≠ 0) (hs : s ≠ 0)
    (hz : z ^ 2 = if IsSquare (g C (k.x0 + k.eta * w ^ 2)) then s else -s) :
    let uv := k.inputOf w z b
    uv.1 ^ 2 = w ^ 2 ∧ (odd uv.1 ↔ b = true) ∧ uv.2 ≠ 0 ∧ g C (k.x0 + k.eta * uv.1 ^ 2) * uv.2 ^ 2 = s ∧
      k.IsFirst (k.mapTotal w) uv.1 uv.2 z := by
  simp only [inputOf]
  have e1 : (if odd w ↔ b = true then w else -w) ^ 2 = w ^ 2 := by split_ifs <;> ring
  have e2 : odd (if odd w ↔ b = true then w else -w) ↔ b = true := by
    split_ifs with h
    · exact h
    · rw [odd_neg_iff hw]; tauto
  generalize (if odd w ↔ b = true then w else -w) = u at e1 e2
  have hu : u ≠ 0 := by rintro rfl; exact hw (by simpa using e1.symm)
  have hG := k.mapTotal_ne_zero w
  have hy := yOf_ne_zero hG
  have hg := yOf_sq hG
  have aG := isAff_xOf_yOf hG
  simp only [IsFirst, e1, true_and]
  split_ifs at hz ⊢ with q
  · have hz0 : z ≠ 0 := by rintro rfl; exact hs (by simpa using hz.symm)
    rw [(IsAff.xOf_eq (k.mapTotal_sq w q)).1] at hg aG
    refine ⟨e2, by positivity, by rw [hg, ← hz]; field_simp, ?_⟩
    convert aG using 1; field_simp
  · have hz0 : z ≠ 0 := by rintro rfl; exact hs (by simpa using hz.symm)
    rw [(IsAff.xOf_eq (k.mapTotal_nsq w q)).1] at hg aG
    have hm := k.moebius (pow_ne_zero 2 hw)
    rw [hg] at hm
    refine ⟨e2, by positivity, ?_, ?_⟩
    · rw [← neg_neg (g C _), ← hm, ← e1]; field_simp; linear_combination -hz
    · convert aG using 1; field_simp

/-- The distance from uniform of the first point plus any second point S s b with fibres of at most m e points
on the coins of case e. -/
theorem tv_first_add_le (H : C.F × C.F → C.Point) (ζ : C.F → C.F) (S : C.F → Bool → C.Point)
    (hζ : ∀ s ≠ 0, ζ s ^ 2 = if IsSquare s then s else -s)
    (hH : ∀ u v P, v ≠ 0 → k.IsFirst P u v (ζ (g C (k.x0 + k.eta * u ^ 2) * v ^ 2)) →
      H (u, v) = P + S (g C (k.x0 + k.eta * u ^ 2) * v ^ 2) (decide (odd u)))
    (m : Bool → ℕ) (hm : ∀ e Q, fibre (fun c : Coin C e => S c.1 c.2) Q ≤ m e) :
    tv H ≤ ((√(C.p : ℝ) + 2) * √(m true * C.n * (C.p - 1) - (C.p - 1) ^ 2)
        + (√(C.p : ℝ) + 1) * √(m false * C.n * (C.p - 1) - (C.p - 1) ^ 2)) / (2 * C.p ^ 2)
      + (2 * C.p - 1) / C.p ^ 2 := by
  have hp : (3 : ℝ) < C.p := by exact_mod_cast C.three_lt_p
  let f (e : Bool) (c : k.Case e × Coin C e) : C.Point := k.mapTotal c.1 + S c.2.1 c.2.2
  let Φ (c : (e : Bool) × (k.Case e × Coin C e)) : C.F × C.F := k.inputOf c.2.1 (ζ c.2.2.1) c.2.2.2
  have spec (e : Bool) (c : k.Case e × Coin C e) := k.inputOf_spec c.2.2 c.1.2.1 c.2.1.2.1 (by
    rw [hζ _ c.2.1.2.1, if_congr (c.2.1.2.2.trans c.1.2.2.symm) rfl rfl])
  have inj : Function.Injective Φ := by
    rintro ⟨e, ⟨w, hw⟩, ⟨s, hs⟩, b⟩ ⟨e', ⟨w', hw'⟩, ⟨s', hs'⟩, b'⟩ h
    obtain ⟨a1, a2, -, a4, a5⟩ := spec e (⟨w, hw⟩, ⟨s, hs⟩, b)
    obtain ⟨b1, b2, -, b4, b5⟩ := spec e' (⟨w', hw'⟩, ⟨s', hs'⟩, b')
    simp only [Φ] at h a1 a2 a4 a5 b1 b2 b4 b5
    rw [h] at a1 a2 a4 a5
    obtain rfl : s = s' := a4.symm.trans b4
    obtain rfl : b = b' := Bool.eq_iff_iff.2 (a2.symm.trans b2)
    obtain rfl : e = e' := Bool.eq_iff_iff.2 (hs.2.symm.trans hs'.2)
    have hG := IsFirst.unique k a5 b5
    obtain rfl : w = w' := by
      cases e
      · exact k.mapTotal_inj_nsq (by simpa using hw.2) (by simpa using hw'.2) hG
      · exact k.mapTotal_inj_sq (hw.2.2 rfl) (hw'.2.2 rfl) hG
    rfl
  have le (P : C.Point) : ∑ e, (fibre (f e) P : ℝ) ≤ fibre H P := by
    norm_cast
    simp only [fibre_eq_card]
    rw [← card_sigma]
    refine card_le_card_of_injOn Φ (fun c hc => ?_) inj.injOn
    obtain ⟨-, a2, a3, a4, a5⟩ := spec c.1 c.2
    have := hH (Φ c).1 (Φ c).2 (k.mapTotal c.2.1) a3 (by rw [a4]; exact a5)
    rw [a4, show decide (odd (Φ c).1) = c.2.2.2 from Bool.eq_iff_iff.2 (decide_eq_true_iff.trans a2)] at this
    simpa using this.trans (by simpa using hc)
  have h := tv_le_of_parts H (fun e P => (fibre (f e) P : ℝ)) le
  have l1 (e : Bool) : ∑ P, |(fibre (f e) P : ℝ) - (∑ Q, (fibre (f e) Q : ℝ)) / Fintype.card C.Point|
      ≤ (√(C.p : ℝ) + if e then 2 else 1) * √(m e * C.n * (C.p - 1) - (C.p - 1) ^ 2) := by
    have := sum_abs_fibre_add_le (fun u : k.Case e => k.mapTotal u) (fun c : Coin C e => S c.1 c.2)
      (k.norm_sum_case_le e)
    rw [sum_fibre_cast, Fintype.card_prod (k.Case e), Nat.cast_mul]
    refine this.trans ?_
    have hc : (collisions (fun c : Coin C e => S c.1 c.2) : ℝ) ≤ m e * (C.p - 1) := by
      rw [← card_coin e]; exact_mod_cast collisions_le (hm e)
    rw [card_coin, card_point, mul_comm (m e : ℝ), mul_assoc]
    have : 0 ≤ √(C.p : ℝ) + if e then 2 else 1 := by split_ifs <;> positivity
    gcongr
  have tot : ∑ e, ∑ Q, (fibre (f e) Q : ℝ) = (C.p - 1) ^ 2 := by
    simp only [sum_fibre_cast, Fintype.card_prod (k.Case _), Nat.cast_mul, card_coin, Fintype.sum_bool]
    rw [← add_mul, card_case, sq]
  rw [tot, Fintype.card_prod, card_F, Fintype.sum_bool, Nat.cast_mul, ← sq] at h
  refine h.trans (add_le_add ?_ (le_of_eq (by field_simp; ring)))
  gcongr
  exacts [l1 true, l1 false]

end Consts
end HashToGroup.Proof
