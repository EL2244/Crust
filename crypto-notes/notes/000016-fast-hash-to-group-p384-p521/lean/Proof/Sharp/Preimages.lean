import Proof.Sharp.Family
import Proof.Sharp.Radicand
import Proof.FourthRoot.Inverse

/-! # The fourth-root map: the number of preimages of every point -/
namespace HashToGroup.Proof
open NistP Finset Polynomial Stepanov
open scoped Classical

local notation "PC" => Polynomial.C

variable {C : Curve}

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- z^2 or -z^2. -/
def sOf (e : Bool) (z : C.F) : C.F := if e then z ^ 2 else -z ^ 2

private noncomputable def ordNum (e : Bool) : C.F[X] :=
  if e then 1 else (1 + X ^ 2 + 4 * X) ^ 3 + PC k.K * X ^ 2 * (1 + X ^ 2)

private noncomputable def denRoot (e : Bool) : C.F[X] :=
  if e then 1 + X else PC k.sqrt2 * (1 - X) * (1 + X ^ 2 + 4 * X)

private theorem den_eq (e : Bool) : k.secondDen e = X * k.denRoot e ^ 2 := by
  have h := congrArg PC k.sqrt2_sq
  rw [map_pow, map_ofNat] at h
  cases e <;> simp only [secondDen, denRoot, Bool.false_eq_true, if_false, if_true]
  linear_combination -X * ((1 - X) * (1 + X ^ 2 + 4 * X)) ^ 2 * h

private theorem cubic_eq (e : Bool) :
    k.secondNum e ^ 3 - 3 * k.secondNum e * k.secondDen e ^ 2 + PC (C.b : C.F) * k.secondDen e ^ 3
      = k.qPoly e * (PC k.B * k.ordNum e) ^ 2 := by
  have h := congrArg PC k.K_mul
  rw [← k.B_eq]
  simp only [map_mul, map_pow, map_neg, map_ofNat] at h ⊢
  have key : k.secondNum e ^ 3 + PC k.K * PC k.B ^ 2 * k.secondNum e * k.secondDen e ^ 2
      - 4 * PC k.K * PC k.B ^ 3 * k.secondDen e ^ 3 = k.qPoly e * (PC k.B * k.ordNum e) ^ 2 := by
    cases e <;> simp only [secondNum, secondDen, qPoly, ordNum, Bool.false_eq_true, if_false, if_true] <;> ring
  linear_combination key - (k.secondNum e * k.secondDen e ^ 2 - 4 * PC k.B * k.secondDen e ^ 3) * h

private theorem sOf_ne {e : Bool} {z : C.F} (hz : z ≠ 0) : sOf e z ≠ 0 := by
  cases e <;> simp [sOf, hz]

private theorem eval_f (e : Bool) (z : C.F) : (X * k.qPoly e).eval z = z * k.q (sOf e z) := by
  rw [eval_mul, eval_X, k.eval_qPoly, sOf]

/-- The second point as a function on the curve w^2 = z q(±z^2). -/
noncomputable def family (e : Bool) : Family C where
  f := X * k.qPoly e
  A := k.secondNum e
  D := k.secondDen e
  Y := PC k.B * k.ordNum e * k.denRoot e
  pt t := toPt (k.second (e = true) (sOf e t.1) t.1 (t.2 / k.q (sOf e t.1)))
  odd := by
    rw [natDegree_X_mul (ne_zero_of_not_isConstSq (k.not_isConstSq_qPoly e)), natDegree_qPoly]; decide
  D_lt := (k.natDegree_secondDen_le e).trans_lt (by rw [natDegree_secondNum]; cases e <;> decide)
  D_ne := right_ne_zero_of_mul (ne_zero_of_not_isConstSq (k.not_isConstSq_identity e 0))
  f_zero := by simp
  D_zero := by rw [den_eq]; simp
  A_zero := by cases e <;> simp [secondNum, k.B_ne_zero]
  eqn := by rw [cubic_eq, den_eq]; ring
  isAff z w hw h hD := by
    rw [eval_f] at h
    have hq := k.q_ne_zero (sOf e z)
    have hz : z ≠ 0 := fun e => hw (by simpa [e] using h)
    have hs : z ^ 2 = if e then sOf e z else -sOf e z := by cases e <;> simp [sOf]
    have hr : (w / k.q (sOf e z)) ^ 2 * k.q (sOf e z) = z := by field_simp; linear_combination h
    obtain ⟨f, e1, e2, e3⟩ := k.second_coords e (w / k.q (sOf e z)) hs
    have e4 : f = w / k.q (sOf e z) * (k.denRoot e).eval z := by rw [e3]; cases e <;> simp [denRoot]
    have e5 : (k.second (e = true) (sOf e z) z (w / k.q (sOf e z))).2.1 = (k.ordNum e).eval z := by
      cases e <;> simp [second, ordNum, sOf] <;> ring
    have e6 : (k.secondDen e).eval z = z * (k.denRoot e).eval z ^ 2 := by rw [den_eq]; simp
    have hE : (k.denRoot e).eval z ≠ 0 := fun e => hD (by simp [e6, e])
    have hf : f ≠ 0 := e4 ▸ mul_ne_zero (div_ne_zero hw hq) hE
    have hZ := mul_ne_zero (mul_ne_zero k.Binv_ne_zero hD) hf
    rcases k.second_reps (sq := e = true) (sOf_ne hz) (by convert hs) hr with ⟨-, -, -, h0⟩ | ⟨x, y, ha, -, hx, hy⟩
    · exact absurd (e2 ▸ h0) hZ
    rw [e1, e2] at hx
    rw [e5, e2] at hy
    convert ha
    · rw [div_eq_iff hD]
      exact mul_right_cancel₀ (mul_ne_zero k.Binv_ne_zero hf) (by linear_combination hx)
    · rw [div_eq_iff (pow_ne_zero 2 hD), eval_mul, eval_mul, eval_C, hy, e4, e6]
      field_simp
      linear_combination k.B * k.Binv * y * h + y * z * k.q (sOf e z) * k.Binv_eq

/-- The coins of a class are the points of the curve. -/
theorem card_coins (e : Bool) (S : C.F → C.Point → Prop)
    [DecidablePred fun c : C.F × Bool =>
      c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧ S (nested c.1 (k.q c.1)).1 (k.secondPt c.1 c.2)]
    [DecidablePred fun t : C.F × C.F => S t.1 ((k.family e).pt t)] :
    #{c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧ S (nested c.1 (k.q c.1)).1 (k.secondPt c.1 c.2)}
      = #{t ∈ (k.family e).pts | S t.1 ((k.family e).pt t)} := by
  have back {s : C.F} (hs : s ≠ 0) (he : IsSquare s ↔ e = true) : sOf e (nested s (k.q s)).1 = s := by
    have := (k.z_sq hs).1
    cases e
    · rw [if_neg (by simpa using he)] at this; simp [sOf, this]
    · rw [if_pos (he.2 rfl)] at this; simp [sOf, this]
  have same {s : C.F} (hs : s ≠ 0) (he : IsSquare s ↔ e = true) (b : Bool) : (k.family e).pt
      ((nested s (k.q s)).1, k.q s * if b then -(nested s (k.q s)).2 else (nested s (k.q s)).2) = k.secondPt s b := by
    simp only [family, secondPt, back hs he, mul_div_cancel_left₀ _ (k.q_ne_zero s),
      propext ((k.z_sq hs).2.1.trans he)]
  have rne {s : C.F} (hs : s ≠ 0) : (nested s (k.q s)).2 ≠ 0 := fun h => (k.z_sq hs).2.2 (by
    rw [← (nested_spec k.p_mod hs (k.q_ne_zero s)).2.1, h]; ring)
  refine card_bij (fun c _ => ((nested c.1 (k.q c.1)).1,
    k.q c.1 * if c.2 then -(nested c.1 (k.q c.1)).2 else (nested c.1 (k.q c.1)).2)) ?_ ?_ ?_
  · rintro ⟨s, b⟩ hc
    obtain ⟨hs, he, hS⟩ := (mem_filter.1 hc).2
    refine mem_filter.2 ⟨(Family.mem_pts _).2 ⟨mul_ne_zero (k.q_ne_zero s) ?_, ?_⟩, by rwa [same hs he]⟩
    · have := rne hs
      cases b <;> simpa
    · have := (nested_spec k.p_mod hs (k.q_ne_zero s)).2.1
      simp only [family, eval_f, back hs he]
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linear_combination k.q s * this
  · rintro ⟨s, b⟩ hc ⟨s', b'⟩ hc' h
    obtain ⟨hs, he, -⟩ := (mem_filter.1 hc).2
    obtain ⟨hs', he', -⟩ := (mem_filter.1 hc').2
    simp only [Prod.mk.injEq] at h hs he hs' he'
    obtain rfl : s = s' := by rw [← back hs he, h.1, back hs' he']
    have h2 := mul_left_cancel₀ (k.q_ne_zero s) h.2
    have := ne_neg_self' (rne hs)
    cases b <;> cases b'
    · rfl
    · exact absurd h2 this
    · exact absurd h2.symm this
    · rfl
  · rintro ⟨z, w⟩ ht
    obtain ⟨ht, hS⟩ := mem_filter.1 ht
    obtain ⟨hw, h⟩ := (Family.mem_pts _).1 ht
    simp only [family, eval_f] at h hw
    have hq := k.q_ne_zero (sOf e z)
    have hz : z ≠ 0 := fun e => hw (by simpa [e] using h)
    have he : IsSquare (sOf e z) ↔ e = true := by
      cases e
      · simp only [sOf, Bool.false_eq_true, if_false, iff_false, isSquare_neg_iff (pow_ne_zero 2 hz), not_not]
        exact ⟨z, sq z⟩
      · exact iff_of_true ⟨z, sq z⟩ rfl
    have h1 : z ^ 2 = sOf e z ∨ z ^ 2 = -sOf e z := by cases e <;> simp [sOf]
    obtain ⟨b, hb⟩ : ∃ b : Bool, ((nested (sOf e z) (k.q (sOf e z))).1, k.q (sOf e z) *
        if b then -(nested (sOf e z) (k.q (sOf e z))).2 else (nested (sOf e z) (k.q (sOf e z))).2) = (z, w) := by
      by_cases hs : IsSquare w
      · refine ⟨false, ?_⟩
        rw [nested_unique k.p_mod (sOf_ne hz) hq h1 (r := w / k.q (sOf e z))
          (by field_simp; linear_combination h) (by rwa [mul_div_cancel₀ _ hq])]
        simp [mul_div_cancel₀ _ hq]
      · refine ⟨true, ?_⟩
        rw [nested_unique k.p_mod (sOf_ne hz) hq h1 (r := -w / k.q (sOf e z))
          (by field_simp; linear_combination h) (by rwa [mul_div_cancel₀ _ hq, isSquare_neg_iff hw])]
        simp [neg_div, mul_div_cancel₀ _ hq]
    refine ⟨(sOf e z, b), mem_filter.2 ⟨mem_univ _, sOf_ne hz, he, ?_⟩, hb⟩
    rw [← same (sOf_ne hz) he b, hb, show (nested (sOf e z) (k.q (sOf e z))).1 = z from congrArg Prod.fst hb]
    exact hS

theorem card_pts (e : Bool) : (#(k.family e).pts : ℝ) = C.p - 1 := by
  have h1 := k.card_coins e fun _ _ => True
  have h2 := card_sq_class (C := C) e
  have h3 : #{c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧ True}
      = 2 * #{s : C.F | s ≠ 0 ∧ (IsSquare s ↔ e = true)} := by
    rw [mul_comm, ← Fintype.card_bool, ← card_univ, ← card_product]
    congr 1; ext c; simp
  rw [filter_true] at h1
  rw [← h1, h3, h2, Nat.cast_sub C.p_prime.one_le, Nat.cast_one]

private theorem not_isConstSq_f_mul (e : Bool) (c : C.F) :
    ¬IsConstSq (X * k.qPoly e * ((k.secondNum e - PC c * k.secondDen e) * k.secondDen e)) := fun h => by
  have hE : X * k.denRoot e ≠ 0 := fun z => (k.family e).D_ne (by
    change k.secondDen e = 0
    rw [den_eq, sq, ← mul_assoc, z, zero_mul])
  rw [show X * k.qPoly e * ((k.secondNum e - PC c * k.secondDen e) * k.secondDen e)
    = k.qPoly e * (k.secondNum e - PC c * k.secondDen e) * (X * k.denRoot e) ^ 2 by
      nth_rw 2 [den_eq]; ring] at h
  refine k.not_isConstSq_qPoly e ((h.of_mul_sq hE).of_isCoprime ?_)
  have h1 : IsCoprime (k.secondDen e) (k.secondNum e - PC c * k.secondDen e) := by
    simpa [sub_eq_add_neg] using (k.second_isCoprime e).symm.add_mul_right_right (-PC c)
  have h2 : IsCoprime (PC (g C c) * k.secondDen e ^ 3) (k.secondNum e - PC c * k.secondDen e) :=
    (isCoprime_mul_unit_left_left (isUnit_C.2 (g_ne_zero c).isUnit) _ _).2 h1.pow_left
  have h3 := h2.add_mul_left_left (k.secondNum e ^ 2 + PC c * k.secondNum e * k.secondDen e
    + (PC c ^ 2 - 3) * k.secondDen e ^ 2)
  refine h3.of_isCoprime_of_dvd_left ⟨(PC k.B * k.ordNum e) ^ 2, ?_⟩
  rw [← cubic_eq]
  simp only [g, map_add, map_mul, map_pow, map_neg, map_ofNat]
  ring

private theorem aCount_iff (e : Bool) (R : C.Point) : k.aCount e R = 1 ↔
    Hit (if e then 1 else -1) (if e then k.x0 else k.toConsts.x1) R := by
  cases e
  · simp only [aCount, Hit, Bool.false_eq_true, if_false, ite_eq_left_iff, zero_ne_one, imp_false, not_not,
      neg_mul, one_mul, neg_sub]
    exact and_congr_right fun h => (and_iff_right (k.toConsts.x_ne_x1 h)).symm
  · simp [aCount, Hit]

/-- On each branch about half of the p - 1 coins lead to a preimage. -/
theorem branch_count (e : Bool) (P : C.Point) :
    |2 * (#{c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧
        k.aCount e (P - k.secondPt c.1 c.2) = 1} : ℝ) - (C.p - 1)|
      ≤ if e then 456 * √(C.p : ℝ) + 80 else 584 * √(C.p : ℝ) + 160 := by
  have hσ : (if e then 1 else -1 : C.F) ≠ 0 := by cases e <;> simp
  have h : |2 * (#{t ∈ (k.family e).pts | Hit (if e then 1 else -1) (if e then k.x0 else k.toConsts.x1)
      (P - (k.family e).pt t)} : ℝ) - #(k.family e).pts|
      ≤ 8 * (4 * (k.family e).A.natDegree + 3 * (k.family e).f.natDegree + 2) * √C.p
        + 20 * (k.family e).A.natDegree := by
    by_cases hP : P = 0
    · subst hP
      exact (k.family e).count_zero hσ (k.not_isConstSq_identity e _) (k.not_isConstSq_f_mul e _)
    · refine (k.family e).count_of_ne_zero hP hσ ?_
      cases e
      · exact k.not_isConstSq_norm_false _ _
      · exact k.not_isConstSq_norm_true _
  have hf : (k.family e).f.natDegree = 13 := by
    change (X * k.qPoly e).natDegree = 13
    rw [natDegree_X_mul (ne_zero_of_not_isConstSq (k.not_isConstSq_qPoly e)), natDegree_qPoly]
  have hA : (k.family e).A.natDegree = if e then 4 else 8 := k.natDegree_secondNum e
  simp only [aCount_iff]
  rw [k.card_coins e fun _ Q => Hit _ _ (P - Q), ← k.card_pts e]
  refine h.trans (le_of_eq ?_)
  rw [hf, hA]
  cases e <;> simp <;> ring

private theorem card_good_eq (P : C.Point) :
    #{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P}
      = #{c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ true = true) ∧ k.aCount true (P - k.secondPt c.1 c.2) = 1}
        + #{c : C.F × Bool | c.1 ≠ 0 ∧ (IsSquare c.1 ↔ false = true) ∧
          k.aCount false (P - k.secondPt c.1 c.2) = 1} := by
  rw [k.card_good, card_filter, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by by_cases h : IsSquare c.1 <;> simp [h]

/-- The preimages with u and v not 0. -/
theorem good_count (P : C.Point) :
    |(#{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P} : ℝ) - (C.p - 1)| ≤ 520 * √(C.p : ℝ) + 120 := by
  have h1 := k.branch_count true P
  have h2 := k.branch_count false P
  simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
  rw [card_good_eq, Nat.cast_add]
  simp only [Bool.false_eq_true]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The fourth-root map is onto the whole group as soon as p ≥ 2^19. -/
theorem mapFourth_surjective (hp : 2 ^ 19 ≤ C.p) : Function.Surjective k.mapFourth := fun P => by
  have h := (abs_le.1 (k.good_count P)).1
  have h1 : (724 : ℝ) ≤ √(C.p : ℝ) := Real.le_sqrt_of_sq_le (by
    have : 724 ^ 2 ≤ C.p := le_trans (by norm_num) hp
    exact_mod_cast this)
  have h2 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) C.p)
  have h3 : (0 : ℝ) < #{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P} := by nlinarith
  obtain ⟨uv, huv⟩ := card_pos.1 (Nat.cast_pos.1 h3)
  exact ⟨uv, (mem_filter.1 huv).2.2.2⟩

private theorem coin_inj {P : C.Point} {a b : C.F × C.F} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) (ea : k.mapFourth a = P)
    (eb : k.mapFourth b = P) (h : k.coin a = k.coin b) : a = b := by
  have h1 := k.sampleFourth_coin (u := a.1) ha
  have h2 := k.sampleFourth_coin (u := b.1) hb
  rw [Prod.mk.eta] at h1 h2
  rw [ea, h, ← eb, h2] at h1
  exact (Option.some.inj h1).symm

theorem card_u_zero_le (P : C.Point) : #{uv : C.F × C.F | uv.1 = 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P} ≤ 8 := by
  have sq {v : C.F} (hv : v ≠ 0) : IsSquare (k.coin (0, v)).1 :=
    by_contra fun h => ((k.firstPt_isAff hv rfl rfl).2 h).1 rfl
  refine (card_le_mul_card_image_of_maps_to (f := k.firstPt) (t := {R | R ≠ 0 ∧ xOf R = k.x0}) ?_ 4
    fun R _ => ?_).trans (by rw [card_xOf]; split_ifs <;> omega)
  · rintro ⟨u, v⟩ h
    obtain ⟨rfl, hv, -⟩ : u = 0 ∧ v ≠ 0 ∧ _ := (mem_filter.1 h).2
    have := (k.firstPt_isAff hv rfl rfl).1 (sq hv)
    exact mem_filter.2 ⟨mem_univ _, this.ne_zero, by rw [(IsAff.xOf_eq this).1]; ring⟩
  · refine le_trans (card_le_card_of_injOn k.coin ?_ ?_) (k.bCount_le true (P - R))
    · rintro ⟨u, v⟩ h
      obtain ⟨h, hR⟩ := mem_filter.1 h
      obtain ⟨rfl, hv, e⟩ : u = 0 ∧ v ≠ 0 ∧ _ := (mem_filter.1 h).2
      refine mem_filter.2 ⟨mem_univ _, k.coin_ne hv, iff_of_true (sq hv) rfl, ?_⟩
      rw [← e, k.mapFourth_eq hv, hR, add_sub_cancel_left]
    · intro a ha b hb
      have ha := (mem_filter.1 (mem_filter.1 ha).1).2
      have hb := (mem_filter.1 (mem_filter.1 hb).1).2
      exact k.coin_inj ha.2.1 hb.2.1 ha.2.2 hb.2.2

theorem card_v_zero_le (P : C.Point) : #{uv : C.F × C.F | uv.2 = 0 ∧ k.mapFourth uv = P} ≤ 352 := by
  have one (u : C.F) : k.mapFourth (u, 0) = k.mapFourth (u, 1) := by simp [mapFourth, parts]
  have b1 := (k.family true).card_eqn_le P one_ne_zero 1 0
  have b2 := (k.family false).card_eqn_le P (pow_ne_zero 3 k.toConsts.eta_ne_zero) k.toConsts.x1 (-1)
  rw [← k.card_coins true fun z Q => P - Q ≠ 0 ∧ 1 * g C (xOf (P - Q)) = z ^ 2 * (1 + 0 * xOf (P - Q)) ^ 3,
    show (k.family true).A.natDegree = 4 from k.natDegree_secondNum true] at b1
  rw [← k.card_coins false fun z Q => P - Q ≠ 0 ∧
      k.eta ^ 3 * g C (xOf (P - Q)) = z ^ 2 * (k.toConsts.x1 + -1 * xOf (P - Q)) ^ 3,
    show (k.family false).A.natDegree = 8 from k.natDegree_secondNum false] at b2
  refine le_trans (card_le_card_of_injOn (fun uv => k.coin (uv.1, 1)) ?_ ?_)
    ((card_union_le _ _).trans (add_le_add b1 b2))
  · rintro ⟨u, v⟩ h
    obtain ⟨rfl, e⟩ : v = 0 ∧ _ := (mem_filter.1 h).2
    have hR : P - k.secondPt (k.coin (u, 1)).1 (k.coin (u, 1)).2 = k.firstPt (u, 1) := by
      rw [← e, one, k.mapFourth_eq one_ne_zero, add_sub_cancel_right]
    obtain ⟨a1, a2⟩ := k.firstPt_isAff (u := u) one_ne_zero rfl rfl
    simp only [coe_union, coe_filter, mem_univ, true_and, Set.mem_union, Set.mem_ofPred_eq, hR]
    by_cases hs : IsSquare (k.coin (u, 1)).1
    · have a := a1 hs
      refine .inl ⟨k.coin_ne one_ne_zero, iff_of_true hs trivial, a.ne_zero, ?_⟩
      rw [(IsAff.xOf_eq a).1, g, ← a.eqn]; ring
    · obtain ⟨hu, a⟩ := a2 hs
      refine .inr ⟨k.coin_ne one_ne_zero, iff_of_false hs (by simp), a.ne_zero, ?_⟩
      rw [(IsAff.xOf_eq a).1, g, ← a.eqn]; field_simp; ring
  · rintro ⟨u, v⟩ ha ⟨u', v'⟩ hb h
    obtain ⟨rfl, ea⟩ : v = 0 ∧ _ := (mem_filter.1 ha).2
    obtain ⟨rfl, eb⟩ : v' = 0 ∧ _ := (mem_filter.1 hb).2
    have := k.coin_inj (a := (u, 1)) (b := (u', 1)) one_ne_zero one_ne_zero (one u ▸ ea) (one u' ▸ eb) h
    rw [(Prod.mk.inj this).1]

private theorem card_split (P : C.Point) : #{uv : C.F × C.F | uv.2 ≠ 0 ∧ k.mapFourth uv = P}
    = #{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P}
      + #{uv : C.F × C.F | uv.1 = 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P} := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by by_cases h : c.1 = 0 <;> simp [h]

private theorem card_success (P : C.Point) :
    #{c | (k.sampleFourth P c).isSome} = #{uv : C.F × C.F | uv.2 ≠ 0 ∧ k.mapFourth uv = P} := by
  rw [(k.sampleFourth_exact P).card_success]; congr

/-- Of the 2p coins of the inverse, p + O(√p) succeed, at every point. -/
theorem sampleFourth_success (P : C.Point) :
    |(#{c | (k.sampleFourth P c).isSome} : ℝ) - C.p| ≤ 520 * √(C.p : ℝ) + 127 := by
  have h1 := k.good_count P
  have h2 := (Nat.cast_le (α := ℝ)).2 (k.card_u_zero_le P)
  have h3 := Nat.cast_nonneg (α := ℝ) #{uv : C.F × C.F | uv.1 = 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P}
  rw [card_success, card_split, Nat.cast_add]
  push_cast at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

/-- Every point, the identity included, has p + O(√p) preimages. -/
theorem abs_fibre_mapFourth_sub_le (P : C.Point) :
    |(fibre k.mapFourth P : ℝ) - C.p| ≤ 520 * √(C.p : ℝ) + 479 := by
  have h1 := k.sampleFourth_success P
  have h2 := (Nat.cast_le (α := ℝ)).2 (k.card_v_zero_le P)
  have h3 := Nat.cast_nonneg (α := ℝ) #{uv : C.F × C.F | uv.2 = 0 ∧ k.mapFourth uv = P}
  have e : fibre k.mapFourth P = #{uv : C.F × C.F | uv.2 ≠ 0 ∧ k.mapFourth uv = P}
      + #{uv : C.F × C.F | uv.2 = 0 ∧ k.mapFourth uv = P} := by
    rw [fibre, card_filter, card_filter, card_filter, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by by_cases h : c.2 = 0 <;> simp [h]
  rw [card_success] at h1
  rw [e, Nat.cast_add]
  push_cast at h2
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2]

end ConstsFourth
end HashToGroup.Proof
