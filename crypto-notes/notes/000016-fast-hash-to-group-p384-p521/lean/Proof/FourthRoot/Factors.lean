import Proof.FourthRoot.Code
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.ComputeDegree

/-! # The fourth-root map: the two factors -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

/-- Half of the nonzero elements are squares. -/
theorem card_sq_class (e : Bool) :
    2 * #{s : C.F | s ≠ 0 ∧ (IsSquare s ↔ e = true)} = C.p - 1 := by
  have hs := quadraticChar_sum_zero (F := C.F) ringChar_ne_two
  have h1 : ∑ s : C.F, quadraticChar C.F s
      = (#{s : C.F | s ≠ 0 ∧ IsSquare s} : ℤ) - #{s : C.F | s ≠ 0 ∧ ¬IsSquare s} := by
    rw [card_filter, card_filter]; push_cast; rw [← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h0 : s = 0
    · simp [h0]
    by_cases h : IsSquare s
    · simp [h0, h, (quadraticChar_one_iff_isSquare h0).2 h]
    · simp [h0, h, quadraticChar_neg_one_iff_not_isSquare.2 h]
  have h2 : #{s : C.F | s ≠ 0 ∧ IsSquare s} + #{s : C.F | s ≠ 0 ∧ ¬IsSquare s} = C.p - 1 := by
    rw [← filter_filter, ← filter_filter, card_filter_add_card_filter_not, filter_ne', card_erase_of_mem (mem_univ _), card_univ, card_F]
  cases e
  · simp only [Bool.false_eq_true, iff_false]; omega
  · simp only [iff_true]; omega

private theorem card_roots_le (f : Polynomial C.F) (d : ℕ) (hd : f.natDegree ≤ d) (h0 : f.eval 0 ≠ 0) :
    #{z : C.F | f.eval z = 0} ≤ d := by
  have hf : f ≠ 0 := fun e => h0 (by simp [e])
  refine le_trans (card_le_card (t := f.roots.toFinset) fun z hz => ?_) ?_
  · simpa [hf] using hz
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hd)

theorem eq_zero_of_eq_neg {Q : C.Point} (h : Q = -Q) : Q = 0 := by
  by_contra h0
  obtain ⟨x, y, hxy⟩ := exists_isAff h0
  exact Curve.two_mul_y_ne_zero hxy (hxy.add_self_eq_zero_iff.1 (add_eq_zero_iff_eq_neg.2 h))

/-- An abscissa belongs to two points or to none. -/
theorem card_xOf (x : C.F) :
    #{P : C.Point | P ≠ 0 ∧ xOf P = x} = if IsSquare (g C x) then 2 else 0 := by
  split_ifs with h
  · obtain ⟨y, hy⟩ := h
    obtain ⟨P, hP⟩ := Curve.exists_isAff_of_eqn (C := C) (x := x) (y := y) (by rw [sq, ← hy]; rfl)
    have hne : P ≠ -P := fun e => hP.ne_zero (eq_zero_of_eq_neg e)
    rw [← card_pair hne]; congr 1; ext Q
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h0, hx⟩
      exact ((isAff_xOf_yOf h0).x_eq_iff hP).1 hx
    · rintro (rfl | rfl)
      · exact ⟨hP.ne_zero, (IsAff.xOf_eq hP).1⟩
      · exact ⟨hP.neg.ne_zero, (IsAff.xOf_eq hP.neg).1⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro P - ⟨h0, rfl⟩
    exact h ⟨yOf P, by rw [← sq, (isAff_xOf_yOf h0).eqn]; rfl⟩

theorem card_points (S : C.F → Prop) :
    #{P : C.Point | P ≠ 0 ∧ S (xOf P)} = 2 * #{x : C.F | S x ∧ IsSquare (g C x)} := by
  rw [card_eq_sum_card_fiberwise (f := xOf) (t := univ) (fun _ _ => mem_univ _), card_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  by_cases hS : S x
  · have : ({P : C.Point | (P ≠ 0 ∧ S (xOf P)) ∧ xOf P = x} : Finset C.Point) = ({P | P ≠ 0 ∧ xOf P = x} : Finset C.Point) := by
      ext P; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hS⟩, h.2⟩⟩
    rw [this, card_xOf]; simp [hS]
  · simp only [hS, false_and, ite_false, mul_zero, card_eq_zero, filter_eq_empty_iff]
    rintro P - ⟨⟨-, h⟩, rfl⟩; exact hS h

private theorem isSquare_mul_iff {a b : C.F} (ha : IsSquare a) (ha0 : a ≠ 0) :
    IsSquare (a * b) ↔ IsSquare b := by
  obtain ⟨c, rfl⟩ := ha
  have hc : c ≠ 0 := fun e => ha0 (by simp [e])
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d / c, by field_simp; linear_combination hd⟩
  · rintro ⟨d, rfl⟩; exact ⟨c * d, by ring⟩

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- Second factor: coins (s, sign) with s a nonzero square (e = true) or a nonsquare. -/
noncomputable def bCount (e : Bool) (Q : C.Point) : ℕ :=
  #{c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧ k.secondPt c.1 c.2 = Q}

/-- First factor: the indicator of the points that the first map reaches from u not 0. -/
noncomputable def aCount (e : Bool) (P : C.Point) : ℕ :=
  if P ≠ 0 ∧ (if e then xOf P ≠ k.x0 ∧ IsSquare (xOf P - k.x0) else IsSquare (k.toConsts.x1 - xOf P)) then 1 else 0

theorem sum_bCount (e : Bool) : ∑ Q, k.bCount e Q = C.p - 1 := by
  have h := card_eq_sum_card_fiberwise (f := fun c : C.F × Bool => k.secondPt c.1 c.2)
    (s := {c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true)}) (t := univ) (fun _ _ => mem_univ _)
  simp only [filter_filter, and_assoc] at h
  unfold bCount
  rw [← h, ← card_sq_class e, mul_comm, ← Fintype.card_bool, ← card_univ, ← card_product]
  congr 1; ext c; simp

/-- The data behind the second point. -/
theorem second_data {s : C.F} (hs : s ≠ 0) (neg : Bool) :
    ∃ r, r ≠ 0 ∧ (nested s (k.q s)).1 ≠ 0 ∧
      (nested s (k.q s)).1 ^ 2 = (if IsSquare s then s else -s) ∧
      Reps (k.secondPt s neg) (k.second (IsSquare s) s (nested s (k.q s)).1 r) := by
  obtain ⟨h1, h2, -⟩ := nested_spec k.p_mod hs (k.q_ne_zero s)
  have hz : (nested s (k.q s)).1 ≠ 0 := fun e => by
    rw [e] at h1; split_ifs at h1
    · exact hs (by linear_combination -h1)
    · exact hs (by linear_combination h1)
  have hr : (nested s (k.q s)).2 ≠ 0 := fun e => hz (by rw [← h2, e]; ring)
  have hp : ((nested s (k.q s)).1 ^ 2 = s) = IsSquare s := by
    apply propext; constructor
    · intro h; exact ⟨_, by rw [← h, sq]⟩
    · intro h; rw [h1, ite_eq_left h]
  refine ⟨if neg then -(nested s (k.q s)).2 else (nested s (k.q s)).2, ?_, hz, h1, ?_⟩
  · split_ifs <;> simpa using hr
  · unfold secondPt
    simp only [hp]
    refine k.second_reps hs (by convert h1) ?_
    split_ifs
    · rw [neg_sq, h2]
    · exact h2

theorem secondPt_true (s : C.F) : k.secondPt s true = -k.secondPt s false := by
  unfold secondPt; simpa using k.second_neg _ s _ _

theorem s_eq {e : Bool} {s s' : C.F} (hs : s ≠ 0) (hs' : s' ≠ 0) (h : IsSquare s ↔ e = true)
    (h' : IsSquare s' ↔ e = true) (hz : (nested s (k.q s)).1 = (nested s' (k.q s')).1) : s = s' := by
  obtain ⟨-, -, -, a, -⟩ := k.second_data hs false
  obtain ⟨-, -, -, a', -⟩ := k.second_data hs' false
  rw [hz, a'] at a
  cases e
  · rw [ite_eq_right (by simpa using h'), ite_eq_right (by simpa using h)] at a; linear_combination a
  · rw [ite_eq_left (h.2 rfl), ite_eq_left (h'.2 rfl)] at a; exact a.symm

open Polynomial in
theorem bCount_le (e : Bool) (Q : C.Point) : k.bCount e Q ≤ if e then 4 else 8 := by
  have hB : k.Binv ≠ 0 := fun h => by have := k.Binv_eq; rw [h] at this; simp at this
  have h2 : k.sqrt2 ≠ 0 := fun h => by
    have := k.sqrt2_sq; rw [h] at this; exact C.two_ne_zero' (by linear_combination -this)
  by_cases hQ : Q = 0
  · subst hQ
    let f : C.F[X] := if e then 1 + X else (1 - X) * (1 + X ^ 2 + 4 * X)
    have hf : #{z : C.F | f.eval z = 0} ≤ if e then 1 else 3 := by
      apply card_roots_le
      · cases e <;> simp only [f, ite_true, Bool.false_eq_true, ite_false] <;> compute_degree
      · cases e <;> simp [f]
    have : k.bCount e 0 ≤ #(({z : C.F | f.eval z = 0} : Finset _) ×ˢ (univ : Finset Bool)) := by
      refine card_le_card_of_injOn (fun c => ((nested c.1 (k.q c.1)).1, c.2)) ?_ ?_
      · intro c hc
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc
        obtain ⟨hs, he, hp⟩ := hc
        obtain ⟨r, hr, hz, hz2, hR⟩ := k.second_data hs c.2
        rw [hp] at hR
        simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, coe_univ, Set.mem_univ, and_true]
        rcases hR with ⟨-, -, -, hZ⟩ | ⟨x, y, h, -⟩
        swap; · exact absurd rfl h.ne_zero
        generalize (nested c.1 (k.q c.1)).1 = z at *
        cases e
        · have hn : ¬IsSquare c.1 := by simpa using he
          simp only [second, hn, ite_false] at hZ hz2
          have : k.sqrt2 * (1 - z) * (1 - c.1 + 4 * z) = 0 := by
            by_contra h; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB hz) (pow_ne_zero 2 h)) (mul_ne_zero hr h) hZ
          have h3 : (1 - z) * (1 - c.1 + 4 * z) = 0 := by
            rw [mul_assoc] at this; exact (mul_eq_zero.1 this).resolve_left h2
          simp only [f, Bool.false_eq_true, ite_false, eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_pow, eval_ofNat]
          linear_combination h3 + (1 - z) * hz2
        · have hn : IsSquare c.1 := he.2 rfl
          simp only [second, hn, ite_true] at hZ hz2
          have : (1 + z) * 1 = 0 := by
            by_contra h; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB hz) (pow_ne_zero 2 h)) (mul_ne_zero hr h) hZ
          simpa [f] using this
      · intro c hc c' hc' h
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (k.s_eq hc.1 hc'.1 hc.2.1 hc'.2.1 h.1) h.2
    rw [card_product, card_univ, Fintype.card_bool] at this
    cases e <;> simp at hf this ⊢ <;> omega
  · let c0 : C.F := xOf Q * k.Binv
    let f : C.F[X] := if e then (1 - X ^ 2) ^ 2 + 16 * X ^ 2 - Polynomial.C c0 * X * (1 + X) ^ 2
      else ((1 + X ^ 2) ^ 2 - 16 * X ^ 2) * (1 + X ^ 2 + 4 * X) ^ 2 - Polynomial.C k.K * X ^ 2 * (1 + X ^ 2) ^ 2
        - Polynomial.C (2 * c0) * X * ((1 - X) * (1 + X ^ 2 + 4 * X)) ^ 2
    have hf : #{z : C.F | f.eval z = 0} ≤ if e then 4 else 8 := by
      apply card_roots_le
      · cases e <;> simp only [f, ite_true, Bool.false_eq_true, ite_false] <;> compute_degree
      · cases e <;> simp [f]
    refine le_trans ?_ hf
    refine card_le_card_of_injOn (fun c => (nested c.1 (k.q c.1)).1) ?_ ?_
    · intro c hc
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨hs, he, hp⟩ := hc
      obtain ⟨r, hr, hz, hz2, hR⟩ := k.second_data hs c.2
      rw [hp] at hR
      rcases hR with ⟨h, -⟩ | ⟨x, y, h, hZ, hX, -⟩
      · exact absurd h hQ
      have hx : xOf Q = x := (IsAff.xOf_eq h).1
      generalize (nested c.1 (k.q c.1)).1 = z at *
      cases e
      · have hn : ¬IsSquare c.1 := by simpa using he
        simp only [second, hn, ite_false] at hZ hX hz2
        have hs' : c.1 = -z ^ 2 := by linear_combination hz2
        rw [hs'] at hZ hX
        have hf0 := right_ne_zero_of_mul hZ
        simp only [f, c0, hx, Bool.false_eq_true, ite_false, eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_pow, eval_ofNat, eval_C]
        apply mul_right_cancel₀ hf0
        linear_combination hX + x * k.Binv * z * ((1 - z) * (1 + z ^ 2 + 4 * z)) ^ 2 * (r * (k.sqrt2 * (1 - z) * (1 - -z ^ 2 + 4 * z))) * k.sqrt2_sq
      · have hn : IsSquare c.1 := he.2 rfl
        simp only [second, hn, ite_true] at hZ hX hz2
        rw [← hz2] at hX
        have hf0 := right_ne_zero_of_mul hZ
        simp only [f, c0, hx, ite_true, eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_pow, eval_ofNat, eval_C]
        apply mul_right_cancel₀ hf0
        linear_combination hX
    · rintro ⟨s, b⟩ hc ⟨s', b'⟩ hc' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc' h
      obtain rfl := k.s_eq hc.1 hc'.1 hc.2.1 hc'.2.1 h
      have := k.secondPt_true s
      cases b <;> cases b'
      · rfl
      · exact absurd (eq_zero_of_eq_neg (by rw [hc.2.2, hc'.2.2] at this; exact this)) hQ
      · exact absurd (eq_zero_of_eq_neg (by rw [hc.2.2, hc'.2.2] at this; exact this)) hQ
      · rfl

theorem sum_aCount : ∑ P, k.aCount true P + ∑ P, k.aCount false P = C.p - 1 := by
  have he := k.toConsts.eta_ne_zero
  have hes := k.eta_isSquare
  unfold aCount
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [← card_filter, ← card_filter]
  have e1 : #{i : C.Point | i ≠ 0 ∧ xOf i ≠ k.x0 ∧ IsSquare (xOf i - k.x0)}
      = 2 * #{x : C.F | (x ≠ k.x0 ∧ IsSquare (x - k.x0)) ∧ IsSquare (g C x)} := by
    convert card_points (C := C) (fun x => x ≠ k.x0 ∧ IsSquare (x - k.x0))
  have e2 : #{i : C.Point | i ≠ 0 ∧ IsSquare (k.toConsts.x1 - xOf i)}
      = 2 * #{x : C.F | IsSquare (k.toConsts.x1 - x) ∧ IsSquare (g C x)} := by
    convert card_points (C := C) (fun x => IsSquare (k.toConsts.x1 - x))
  rw [e1, e2, ← mul_add, ← card_sq_class (C := C) true]
  congr 1
  simp only [iff_true]
  rw [← card_filter_add_card_filter_not (s := ({s : C.F | s ≠ 0 ∧ IsSquare s} : Finset _))
    (fun W => IsSquare (g C (k.x0 + k.eta * W))), filter_filter, filter_filter]
  congr 1
  · symm
    refine card_bij (fun W _ => k.x0 + k.eta * W) ?_ ?_ ?_
    · intro W hW
      simp only [mem_filter, mem_univ, true_and] at hW ⊢
      refine ⟨⟨fun h => mul_ne_zero he hW.1.1 (by linear_combination h), ?_⟩, hW.2⟩
      rw [add_sub_cancel_left]; exact hes.mul hW.1.2
    · intro a _ b _ h; exact mul_left_cancel₀ he (add_left_cancel h)
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have e1 : k.x0 + k.eta * ((x - k.x0) / k.eta) = x := by field_simp; ring
      refine ⟨(x - k.x0) / k.eta, ⟨⟨div_ne_zero (sub_ne_zero.2 hx.1.1) he, hx.1.2.div hes⟩, ?_⟩, e1⟩
      rw [e1]; exact hx.2
  · symm
    have key : ∀ W : C.F, W ≠ 0 → IsSquare W →
        (IsSquare (g C (k.toConsts.x1 - k.eta / W)) ↔ ¬IsSquare (g C (k.x0 + k.eta * W))) := by
      intro W h0 hW
      rw [← isSquare_neg_iff (g_ne_zero _), ← k.toConsts.moebius h0,
        isSquare_mul_iff (hW.pow 3) (pow_ne_zero _ h0)]
    refine card_bij (fun W _ => k.toConsts.x1 - k.eta / W) ?_ ?_ ?_
    · intro W hW
      simp only [mem_filter, mem_univ, true_and] at hW ⊢
      refine ⟨?_, (key W hW.1.1 hW.1.2).2 hW.2⟩
      rw [sub_sub_cancel]; exact hes.div hW.1.2
    · intro a ha b hb h
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have := sub_right_injective h
      rw [div_eq_div_iff ha.1.1 hb.1.1] at this
      exact (mul_left_cancel₀ he this).symm
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have hne : k.toConsts.x1 - x ≠ 0 := fun h => by
        have e : x = k.toConsts.x1 := by linear_combination -h
        have := hx.2
        rw [e, k.toConsts.g_x1, isSquare_neg_iff (pow_ne_zero _ he)] at this
        exact this (hes.pow 3)
      have e1 : k.toConsts.x1 - k.eta / (k.eta / (k.toConsts.x1 - x)) = x := by field_simp; ring
      have h0 := div_ne_zero he hne
      have h1 := hes.div hx.1
      refine ⟨k.eta / (k.toConsts.x1 - x), ⟨⟨h0, h1⟩, (key _ h0 h1).1 ?_⟩, e1⟩
      rw [e1]; exact hx.2

private theorem sum_erase_char (ψ : AddChar C.Point ℂ) (hψ : ψ ≠ 1) :
    ∑ P ∈ univ.erase (0 : C.Point), ψ P = -1 := by
  have := add_sum_erase univ (fun P => ψ P) (mem_univ (0 : C.Point))
  rw [AddChar.sum_eq_zero_of_ne_one hψ, AddChar.map_zero_eq_one] at this
  linear_combination this

theorem aCount_char_true {β : ℝ} (h : CharBoundAt C k.x0 β) (ψ : AddChar C.Point ℂ) (hψ : ψ ≠ 1) :
    ‖∑ P, ((k.aCount true P : ℝ) : ℂ) * ψ P‖ ≤ (β + 3) / 2 := by
  have e : ∑ P, ((k.aCount true P : ℝ) : ℂ) * ψ P = (1 / 2) *
      (∑ P ∈ univ.erase (0 : C.Point), ((quadraticChar C.F (xOf P - k.x0) : ℤ) : ℂ) * ψ P
        + ∑ P ∈ univ.erase (0 : C.Point), ψ P
        - ∑ P ∈ ({P | P ≠ 0 ∧ xOf P = k.x0} : Finset C.Point), ψ P) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : C.Point)), sum_filter,
      ← add_sum_erase univ (fun P => if P ≠ 0 ∧ xOf P = k.x0 then ψ P else 0) (mem_univ (0 : C.Point))]
    simp only [aCount, ne_eq, not_true, false_and, ite_false, Nat.cast_zero, Complex.ofReal_zero, zero_mul, zero_add]
    rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    have h0 : P ≠ 0 := ne_of_mem_erase hP
    by_cases hx : xOf P = k.x0
    · simp [hx, h0]
    have hx' := sub_ne_zero.2 hx
    by_cases hs : IsSquare (xOf P - k.x0)
    · simp [hx, h0, hs, (quadraticChar_one_iff_isSquare hx').2 hs]; ring
    · simp [hx, h0, hs, quadraticChar_neg_one_iff_not_isSquare.2 hs]
  have b2 : ‖∑ P ∈ ({P | P ≠ 0 ∧ xOf P = k.x0} : Finset C.Point), ψ P‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [AddChar.norm_apply, sum_const, nsmul_eq_mul, mul_one, card_xOf]
    split_ifs <;> norm_num
  rw [e, sum_erase_char ψ hψ, norm_mul]
  have := h ψ hψ
  have t := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ (-1 : ℂ)).trans (add_le_add this le_rfl)) b2)
  simp only [norm_neg, norm_one] at t
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h12]; linarith

theorem aCount_char_false {β : ℝ} (h : CharBoundAt C k.toConsts.x1 β) (ψ : AddChar C.Point ℂ) (hψ : ψ ≠ 1) :
    ‖∑ P, ((k.aCount false P : ℝ) : ℂ) * ψ P‖ ≤ (β + 1) / 2 := by
  have e : ∑ P, ((k.aCount false P : ℝ) : ℂ) * ψ P = (1 / 2) *
      (∑ P ∈ univ.erase (0 : C.Point), ψ P -
        ∑ P ∈ univ.erase (0 : C.Point), ((quadraticChar C.F (xOf P - k.toConsts.x1) : ℤ) : ℂ) * ψ P) := by
    rw [← add_sum_erase univ _ (mem_univ (0 : C.Point))]
    simp only [aCount, ne_eq, not_true, false_and, ite_false, Nat.cast_zero, Complex.ofReal_zero, zero_mul, zero_add]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun P hP => ?_
    have h0 : P ≠ 0 := ne_of_mem_erase hP
    have hx' := sub_ne_zero.2 (k.toConsts.x_ne_x1 h0)
    have hn := isSquare_neg_iff hx'
    rw [neg_sub] at hn
    by_cases hs : IsSquare (xOf P - k.toConsts.x1)
    · simp [h0, hn, hs, (quadraticChar_one_iff_isSquare hx').2 hs]
    · simp [h0, hn, hs, quadraticChar_neg_one_iff_not_isSquare.2 hs]; ring
  rw [e, sum_erase_char ψ hψ, norm_mul]
  have t := (norm_sub_le (-1 : ℂ) _).trans (add_le_add le_rfl (h ψ hψ))
  simp only [norm_neg, norm_one] at t
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h12]; linarith
end ConstsFourth

end HashToGroup.Proof
