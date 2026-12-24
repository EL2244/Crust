import Proof.Derive.Count

/-! # DERIVE: the preimage sampler -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem sq_cases {a b : C.F} (h : a ^ 2 = b ^ 2) : a = b ∨ a = -b := sq_eq_sq_iff_eq_or_eq_neg.1 h

theorem not_isSquare_neg_sq {a : C.F} (h : a ≠ 0) : ¬IsSquare (-a ^ 2) := fun e =>
  (isSquare_neg_iff (pow_ne_zero 2 h)).1 e (IsSquare.sq a)

theorem root_neg_sq_cases {a : C.F} (h : a ≠ 0) : root (-a ^ 2) = a ∨ root (-a ^ 2) = -a :=
  sq_cases (by rw [root_sq_of_not (not_isSquare_neg_sq h), neg_neg])

theorem rootPar_eq {a u : C.F} {o : Prop} (ha : a ≠ 0)
    (hu : u ^ 2 = if IsSquare a then a else -a) (ho : odd u ↔ o) : Consts.rootPar a o = u := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    split_ifs at hu
    · exact ha (by simpa using hu.symm)
    · exact ha (by simpa using hu.symm)
  rcases sq_cases ((rootPar_sq (a := a) o).trans hu.symm) with e | e
  · exact e
  · have := odd_rootPar ha o
    rw [e, odd_neg_iff hu0] at this
    tauto

theorem rootPar_zero (o : Prop) : Consts.rootPar (0 : C.F) o = 0 := by
  unfold Consts.rootPar; rw [root_zero]; simp

theorem y_sq {P : C.Point} (h : P ≠ 0) : yOf P ^ 2 = g C (xOf P) := (isAff_xOf_yOf h).eqn

namespace Consts
variable (k : Consts C)

theorem case_good_odd {P : C.Point} (h : P ≠ 0) {s t : C.F} (hg : k.good s) (ho : odd s) :
    s ≠ 0 ∧ (k.mapCore (s, t) = P ↔ k.x1 - k.eta / -s ^ 2 = xOf P ∧
      (if odd t then -root (g C (k.x0 + k.eta * -s ^ 2)) else root (g C (k.x0 + k.eta * -s ^ 2)))
        / (-s ^ 2 * s) = yOf P) := by
  have H := k.mapCore_isAff s t
  have hA := (k.good_iff s).1 hg
  simp only [hg, ho, hA, ite_true, and_true, or_true, and_self] at H
  exact ⟨fun e => H.1 (by simp [e]), eq_iff_coords H.2 h⟩

theorem case_good_even {P : C.Point} (h : P ≠ 0) {s t : C.F} (hg : k.good s) (ho : ¬odd s) :
    k.mapCore (s, t) = P ↔ k.x0 + k.eta * -s ^ 2 = xOf P ∧
      (if odd t then -root (g C (k.x0 + k.eta * -s ^ 2)) else root (g C (k.x0 + k.eta * -s ^ 2)))
        = yOf P := by
  have H := k.mapCore_isAff s t
  have hA := (k.good_iff s).1 hg
  simp only [hg, ho, hA, ite_true, and_true, and_false, not_true, or_false, ite_false] at H
  exact eq_iff_coords H h

theorem case_bad_nsq {P : C.Point} (h : P ≠ 0) {s t : C.F} (hg : ¬k.good s)
    (hA : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2))) :
    t ≠ 0 ∧ (k.mapCore (s, t) = P ↔ k.x1 - k.eta / t ^ 2 = xOf P ∧
      root (g C (k.x0 + k.eta * t ^ 2)) / (t ^ 2 * t) = yOf P) := by
  have H := k.mapCore_isAff s t
  simp only [hg, hA, ite_false, and_false, not_false_eq_true, true_or, ite_true] at H
  exact ⟨fun e => H.1 (by simp [e]), eq_iff_coords H.2 h⟩

theorem case_bad_sq {P : C.Point} (h : P ≠ 0) {s t : C.F} (hg : ¬k.good s)
    (hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))) :
    k.mapCore (s, t) = P ↔ k.x0 + k.eta * t ^ 2 = xOf P ∧
      (if odd t then -root (g C (k.x0 + k.eta * t ^ 2)) else root (g C (k.x0 + k.eta * t ^ 2)))
        = yOf P := by
  have H := k.mapCore_isAff s t
  simp only [hg, hA, ite_false, and_true, false_and, not_true, or_false] at H
  exact eq_iff_coords H h

/-- The coin that produces a given preimage. -/
noncomputable def coin (s t : C.F) : Bool × C.F :=
  if k.good s then (decide (odd s), t) else (decide (¬IsSquare (g C (k.x0 + k.eta * t ^ 2))), s)

theorem other_facts {P : C.Point} (h : P ≠ 0) :
    k.eta / (k.x1 - xOf P) ≠ 0 ∧ k.x1 - k.eta / (k.eta / (k.x1 - xOf P)) = xOf P ∧
      g C (k.x0 + k.eta * (k.eta / (k.x1 - xOf P))) = -(k.eta / (k.x1 - xOf P)) ^ 3 * yOf P ^ 2 := by
  have hd : k.x1 - xOf P ≠ 0 := sub_ne_zero.2 (k.x_ne_x1 h).symm
  have he := k.eta_ne_zero
  have hW : k.eta / (k.x1 - xOf P) ≠ 0 := div_ne_zero he hd
  have hx : k.x1 - k.eta / (k.eta / (k.x1 - xOf P)) = xOf P := by field_simp; ring
  refine ⟨hW, hx, ?_⟩
  have := k.moebius hW
  rw [hx, ← y_sq h] at this
  linear_combination this

theorem direct_fact (P : C.Point) : k.x0 + k.eta * ((xOf P - k.x0) / k.eta) = xOf P := by
  have he := k.eta_ne_zero
  field_simp; ring

theorem pick {Y W : C.F} (hY : Y ≠ 0) (hW : W ≠ 0) (hs : IsSquare W) :
    let t := if root (-(Y * root W ^ 3) ^ 2) = Y * root W ^ 3 then root W else -root W
    t ^ 2 = W ∧ root (-(Y * t ^ 3) ^ 2) = Y * t ^ 3 := by
  have h2 := (root_sq_iff W).2 hs
  intro t
  by_cases e : root (-(Y * root W ^ 3) ^ 2) = Y * root W ^ 3
  · simp only [t, e, ite_true]; exact ⟨h2, trivial⟩
  · simp only [t, e, ite_false]
    refine ⟨by rw [neg_sq, h2], ?_⟩
    have := (root_neg_sq_cases (mul_ne_zero hY (pow_ne_zero 3 (root_ne_zero hW)))).resolve_left e
    rw [show (Y * (-root W) ^ 3) ^ 2 = (Y * root W ^ 3) ^ 2 by ring, this]; ring

theorem sound_aux {P : C.Point} (h : P ≠ 0) {c : Bool × C.F} {s t : C.F}
    (e : k.sampleCore P c = some (s, t)) : k.mapCore (s, t) = P ∧ c = k.coin s t := by
  obtain ⟨side, w⟩ := c
  have hY := yOf_ne_zero h
  cases side with
  | true =>
    obtain ⟨hW, hx, hg⟩ := k.other_facts h
    simp only [sampleCore, ite_true] at e
    generalize k.eta / (k.x1 - xOf P) = W at *
    by_cases hs : IsSquare W
    · have hp := pick hY hW hs
      simp only [hs, ite_true] at e
      by_cases gw : k.good w
      · simp [gw] at e
      · simp only [gw, ite_false, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, e⟩ := e
        simp only [e] at hp
        obtain ⟨ht, hr⟩ := hp
        have ht0 : t ≠ 0 := by rintro rfl; exact hW (by simpa using ht.symm)
        have hA : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by
          rw [ht, hg, ← ht]; ring
        have hn : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2)) := by
          rw [hA]; exact not_isSquare_neg_sq (mul_ne_zero hY (pow_ne_zero 3 ht0))
        refine ⟨(k.case_bad_nsq h gw hn).2.2 ⟨by rw [ht, hx], ?_⟩, by simp [coin, gw, hn]⟩
        rw [hA, hr]; field_simp
    · simp only [hs, ite_false] at e
      have h2 : rootPar W True ^ 2 = -W := by simpa [hs] using rootPar_sq (a := W) True
      have ho : odd (rootPar W True) := (odd_rootPar hW True).2 trivial
      generalize rootPar W True = u at *
      by_cases hc : odd w ↔ root ((yOf P * u ^ 3) ^ 2) = yOf P * u ^ 3
      · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hu : -u ^ 2 = W := by rw [h2, neg_neg]
        have hu0 : u ≠ 0 := by rintro rfl; exact hW (by simpa using hu.symm)
        have hA : g C (k.x0 + k.eta * -u ^ 2) = (yOf P * u ^ 3) ^ 2 := by
          rw [hu, hg, ← hu]; ring
        have gu : k.good u := (k.good_iff u).2 (hA ▸ IsSquare.sq _)
        refine ⟨(k.case_good_odd h gu ho).2.2 ⟨by rw [hu, hx], ?_⟩, by simp [coin, gu, ho]⟩
        rw [hA]
        by_cases ow : odd w
        · rw [ite_eq_left ow, hc.1 ow]; field_simp
        · rw [ite_eq_right ow, (root_sq_eq_or _).resolve_left (fun e => ow (hc.2 e))]; field_simp
      · simp [hc] at e
  | false =>
    have hx := k.direct_fact P
    simp only [sampleCore, Bool.false_eq_true, ite_false] at e
    generalize (xOf P - k.x0) / k.eta = W at *
    have sign : ∀ o : Prop, (o ↔ root (yOf P ^ 2) ≠ yOf P) →
        (if o then -root (yOf P ^ 2) else root (yOf P ^ 2)) = yOf P := by
      intro o ho
      by_cases q : o
      · rw [ite_eq_left q, (root_sq_eq_or _).resolve_left (ho.1 q), neg_neg]
      · rw [ite_eq_right q]; by_contra q'; exact q (ho.2 q')
    by_cases hs : IsSquare W ∧ W ≠ 0
    · rw [ite_eq_left hs] at e
      obtain ⟨hs, hW⟩ := hs
      by_cases gw : k.good w
      · simp [gw] at e
      · simp only [gw, ite_false, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, e⟩ := e
        have ht : t ^ 2 = W := by rw [← e]; simpa [hs] using rootPar_sq (a := W) _
        have ho : odd t ↔ root (yOf P ^ 2) ≠ yOf P := by rw [← e]; exact odd_rootPar hW _
        have hA : g C (k.x0 + k.eta * t ^ 2) = yOf P ^ 2 := by rw [ht, hx, y_sq h]
        have hq : IsSquare (g C (k.x0 + k.eta * t ^ 2)) := hA ▸ IsSquare.sq _
        refine ⟨(k.case_bad_sq h gw hq).2 ⟨by rw [ht, hx], ?_⟩, by simp [coin, gw, hq]⟩
        rw [hA]; exact sign _ ho
    · rw [ite_eq_right hs] at e
      have h2 : rootPar W False ^ 2 = -W := by
        by_cases hW : W = 0
        · rw [hW, rootPar_zero]; ring
        · have : ¬IsSquare W := fun q => hs ⟨q, hW⟩
          simpa [this] using rootPar_sq (a := W) False
      have ho : ¬odd (rootPar W False) := by
        by_cases hW : W = 0
        · rw [hW, rootPar_zero]; exact not_odd_zero
        · exact (odd_rootPar hW False).1
      generalize rootPar W False = u at *
      by_cases hc : odd w ↔ root (yOf P ^ 2) ≠ yOf P
      · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have hu : -u ^ 2 = W := by rw [h2, neg_neg]
        have hA : g C (k.x0 + k.eta * -u ^ 2) = yOf P ^ 2 := by rw [hu, hx, y_sq h]
        have gu : k.good u := (k.good_iff u).2 (hA ▸ IsSquare.sq _)
        refine ⟨(k.case_good_even h gu ho).2 ⟨by rw [hu, hx], ?_⟩, by simp [coin, gu, ho]⟩
        rw [hA]; exact sign _ hc
      · rw [ite_eq_right hc] at e; simp at e

theorem complete_aux {P : C.Point} (h : P ≠ 0) {s t : C.F} (h0 : ¬k.good s → t ≠ 0)
    (e : k.mapCore (s, t) = P) : k.sampleCore P (k.coin s t) = some (s, t) := by
  have hY := yOf_ne_zero h
  have he := k.eta_ne_zero
  have hd : k.x1 - xOf P ≠ 0 := sub_ne_zero.2 (k.x_ne_x1 h).symm
  have sign : ∀ o : Prop, (if o then -root (yOf P ^ 2) else root (yOf P ^ 2)) = yOf P →
      (o ↔ root (yOf P ^ 2) ≠ yOf P) := by
    intro o ho
    by_cases q : o
    · rw [ite_eq_left q] at ho
      exact iff_of_true q fun e => ne_neg_self' hY (by rw [e] at ho; exact ho.symm)
    · rw [ite_eq_right q] at ho
      exact iff_of_false q (not_not.2 ho)
  by_cases gs : k.good s
  · by_cases ho : odd s
    · obtain ⟨s0, H⟩ := k.case_good_odd (t := t) h gs ho
      obtain ⟨e1, e2⟩ := H.1 e
      have hW : k.eta / (k.x1 - xOf P) = -s ^ 2 := by
        rw [← e1, sub_sub_cancel]; field_simp
      have hn := not_isSquare_neg_sq s0
      have hA := (k.other_facts h).2.2
      rw [hW] at hA
      have hA' : g C (k.x0 + k.eta * -s ^ 2) = (yOf P * s ^ 3) ^ 2 := by rw [hA]; ring
      have hr : rootPar (-s ^ 2) True = s :=
        rootPar_eq (neg_ne_zero.2 (pow_ne_zero 2 s0)) (by simp [hn]) (by simp [ho])
      have hc : odd t ↔ root ((yOf P * s ^ 3) ^ 2) = yOf P * s ^ 3 := by
        rw [hA', div_eq_iff (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 s0)) s0)] at e2
        by_cases q : odd t
        · rw [ite_eq_left q] at e2
          exact iff_of_true q (by linear_combination -e2)
        · rw [ite_eq_right q] at e2
          exact iff_of_false q fun e3 => ne_neg_self' (mul_ne_zero hY (pow_ne_zero 3 s0))
            (by linear_combination e2 - e3)
      simp only [coin, gs, ho, ite_true, decide_true, sampleCore, hW, hn, ite_false, hr, hc]
    · obtain ⟨e1, e2⟩ := (k.case_good_even h gs ho).1 e
      have hW : (xOf P - k.x0) / k.eta = -s ^ 2 := by rw [← e1]; field_simp; ring
      have hn : ¬(IsSquare (-s ^ 2) ∧ -s ^ 2 ≠ 0) := fun q =>
        not_isSquare_neg_sq (fun e => q.2 (by rw [e]; ring)) q.1
      have hr : rootPar (-s ^ 2) False = s := by
        by_cases s0 : s = 0
        · rw [s0, show -(0 : C.F) ^ 2 = 0 by ring, rootPar_zero]
        · exact rootPar_eq (neg_ne_zero.2 (pow_ne_zero 2 s0)) (by simp [not_isSquare_neg_sq s0]) (by simp [ho])
      rw [e1, ← y_sq h] at e2
      have hc := sign _ e2
      simp only [coin, gs, ho, ite_true, decide_false, sampleCore, Bool.false_eq_true, hW, hn, ite_false, hr, hc]
  · by_cases hq : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · obtain ⟨e1, e2⟩ := (k.case_bad_sq h gs hq).1 e
      have hW : (xOf P - k.x0) / k.eta = t ^ 2 := by rw [← e1]; field_simp; ring
      have t0 : t ≠ 0 := h0 gs
      have hn2 : IsSquare (t ^ 2) ∧ t ^ 2 ≠ 0 := ⟨IsSquare.sq t, pow_ne_zero 2 t0⟩
      have hn := IsSquare.sq t
      rw [e1, ← y_sq h] at e2
      have hr : rootPar (t ^ 2) (root (yOf P ^ 2) ≠ yOf P) = t :=
        rootPar_eq (pow_ne_zero 2 t0) (by simp [hn]) (sign _ e2)
      simp only [coin, gs, hq, ite_true, not_true, decide_false, sampleCore, Bool.false_eq_true, hW,
        ite_false, hr, eq_true hn2]
    · obtain ⟨t0, H⟩ := k.case_bad_nsq h gs hq
      obtain ⟨e1, e2⟩ := H.1 e
      have hW : k.eta / (k.x1 - xOf P) = t ^ 2 := by
        rw [← e1, sub_sub_cancel]; field_simp
      have hn := IsSquare.sq t
      have hA := (k.other_facts h).2.2
      rw [hW] at hA
      have hA' : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [hA]; ring
      rw [hA', div_eq_iff (mul_ne_zero (pow_ne_zero 2 t0) t0)] at e2
      obtain ⟨p1, p2⟩ := pick hY (pow_ne_zero 2 t0) hn
      have hr : (if root (-(yOf P * root (t ^ 2) ^ 3) ^ 2) = yOf P * root (t ^ 2) ^ 3
          then root (t ^ 2) else -root (t ^ 2)) = t := by
        rcases sq_cases p1 with q | q
        · exact q
        · rw [q, show (yOf P * (-t) ^ 3) ^ 2 = (yOf P * t ^ 3) ^ 2 by ring, e2] at p2
          exact absurd (by linear_combination p2) (ne_neg_self' (mul_ne_zero hY (pow_ne_zero 3 t0)))
      simp only [coin, gs, hq, ite_true, not_false_eq_true, decide_true, sampleCore, hW, hn, ite_false, hr]

theorem mapCore_t_zero_iff {P : C.Point} (h : P ≠ 0) {s : C.F} (hs : ¬k.good s) :
    k.mapCore (s, 0) = P ↔ k.IsP0 P := by
  have z : k.x0 + k.eta * (0 : C.F) ^ 2 = k.x0 := by ring
  rw [k.case_bad_sq h hs (by rw [z]; exact k.isSquare_g_x0), z, ite_eq_right not_odd_zero, IsP0]
  constructor
  · rintro ⟨e1, e2⟩
    exact ⟨e1.symm, by rw [y_sq h, ← e1, e2]⟩
  · rintro ⟨e1, e2⟩
    exact ⟨e1.symm, by rw [← e1, ← y_sq h, e2]⟩

/-- For every finite point but P0, successful coins correspond one to one to preimages. -/
theorem sampleCore_exact {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    ExactOn k.mapCore Set.univ P (k.sampleCore P) := by
  refine ⟨fun c ⟨s, t⟩ e => ⟨trivial, (k.sound_aux h e).1⟩, fun ⟨s, t⟩ _ e => ?_⟩
  refine ⟨k.coin s t, k.complete_aux h ?_ e, fun c hc => (k.sound_aux h hc).2⟩
  rintro hs rfl
  exact hB ((k.mapCore_t_zero_iff h hs).1 e)

/-- Also at P0 the sampler returns only preimages. -/
theorem sampleCore_sound {P : C.Point} (h : P ≠ 0) {c st} (e : k.sampleCore P c = some st) : k.mapCore st = P :=
  (k.sound_aux (s := st.1) (t := st.2) h e).1

theorem card_sampleCore {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    #{c | (k.sampleCore P c).isSome} = fibre k.mapCore P := by
  rw [(k.sampleCore_exact h hB).card_success]
  unfold fibre
  congr 1
  ext a
  simp

end Consts

end HashToGroup.Proof
