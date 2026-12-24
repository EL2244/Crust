import Proof.FourthRoot.Factors
import Proof.Statistics

/-! # The fourth-root map: sampler and factorisation -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem isSquare_mul_sq_iff {a v : C.F} (hv : v ≠ 0) : IsSquare (a * v ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r / v, by field_simp; linear_combination hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r * v, by rw [hr]; ring⟩

theorem rootPar_of_sq (u : C.F) {o : Prop} (h : odd u ↔ o) : Consts.rootPar (u ^ 2) o = u := by
  have h1 := rootPar_sq (a := u ^ 2) o
  rw [if_pos ⟨u, sq u⟩] at h1
  by_cases hu : u = 0
  · subst hu; simpa using h1
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with e | e
    · exact e
    · have h2 := odd_rootPar (pow_ne_zero 2 hu) o
      rw [e, odd_neg_iff hu, h] at h2
      tauto

namespace ConstsFourth
variable (k : ConstsFourth C)

/-- The coin that belongs to an input. -/
noncomputable def coin (uv : C.F × C.F) : C.F × Bool :=
  (g C (k.x0 + k.eta * uv.1 ^ 2) * uv.2 ^ 2, decide (odd uv.1))

theorem z_sq {s : C.F} (hs : s ≠ 0) :
    (nested s (k.q s)).1 ^ 2 = (if IsSquare s then s else -s) ∧
      ((nested s (k.q s)).1 ^ 2 = s ↔ IsSquare s) ∧ (nested s (k.q s)).1 ≠ 0 := by
  have h := (nested_spec k.p_mod hs (k.q_ne_zero s)).1
  refine ⟨h, ⟨fun e => ⟨_, by rw [← e]; ring⟩, fun e => by rw [h, if_pos e]⟩, fun e => ?_⟩
  rw [e] at h
  split_ifs at h
  · exact hs (by simpa using h.symm)
  · exact hs (by simpa using h.symm)

/-- The first point of an input with v not 0. -/
noncomputable def firstPt (uv : C.F × C.F) : C.Point :=
  toPt (k.first ((nested (k.coin uv).1 (k.q (k.coin uv).1)).1 ^ 2 = (k.coin uv).1) uv.1 uv.2
    (nested (k.coin uv).1 (k.q (k.coin uv).1)).1)

theorem mapFourth_eq {u v : C.F} (hv : v ≠ 0) :
    k.mapFourth (u, v) = k.firstPt (u, v) + k.secondPt (k.coin (u, v)).1 (k.coin (u, v)).2 := by
  simp only [mapFourth, parts, firstPt, secondPt, coin, if_neg hv, decide_eq_true_eq]

theorem coin_ne {u v : C.F} (hv : v ≠ 0) : (k.coin (u, v)).1 ≠ 0 :=
  mul_ne_zero (g_ne_zero _) (pow_ne_zero 2 hv)

theorem firstPt_isAff {u v s z : C.F} (hv : v ≠ 0) (hs : s = (k.coin (u, v)).1)
    (hz : z = (nested s (k.q s)).1) :
    (IsSquare s → IsAff (k.firstPt (u, v)) (k.x0 + k.eta * u ^ 2) (z / v)) ∧
    (¬IsSquare s → u ≠ 0 ∧
      IsAff (k.firstPt (u, v)) (k.toConsts.x1 - k.eta / u ^ 2) (z / (v * u ^ 3))) := by
  have hs0 : s ≠ 0 := hs ▸ k.coin_ne hv
  obtain ⟨h1, h2, -⟩ := k.z_sq hs0
  rw [← hz] at h1 h2
  have hs' : s = g C (k.x0 + k.eta * u ^ 2) * v ^ 2 := hs
  have hsq : (z ^ 2 = s) ↔ IsSquare (g C (k.x0 + k.eta * u ^ 2)) := by
    rw [h2, hs', isSquare_mul_sq_iff hv]
  have h := (k.first_isAff (sq := z ^ 2 = s) (z := z) hv hsq (by
    rw [← hs']
    by_cases e : IsSquare s
    · rw [if_pos (h2.2 e), h2.2 e, one_mul]
    · rw [if_neg (fun e' => e (h2.1 e')), h1, if_neg e]; ring)).2
  have hf : k.firstPt (u, v) = toPt (k.first (z ^ 2 = s) u v z) := by
    rw [firstPt, ← hs, ← hz]
  rw [hf]
  constructor
  · intro e; rwa [if_pos (h2.2 e)] at h
  · intro e; rwa [if_neg (fun e' => e (h2.1 e'))] at h

theorem sampleFourth_coin {u v : C.F} (hv : v ≠ 0) :
    k.sampleFourth (k.mapFourth (u, v)) (k.coin (u, v)) = some (u, v) := by
  obtain ⟨h1, h2, h3⟩ := k.z_sq (k.coin_ne (u := u) hv)
  obtain ⟨a1, a2⟩ := k.firstPt_isAff (u := u) hv rfl rfl
  have hQ : k.mapFourth (u, v) - k.secondPt (k.coin (u, v)).1 (k.coin (u, v)).2 = k.firstPt (u, v) := by
    rw [k.mapFourth_eq hv]; abel
  have hb : ((k.coin (u, v)).2 = true) ↔ odd u := by simp [coin]
  have hs := k.coin_ne (u := u) hv
  have he := k.toConsts.eta_ne_zero
  simp only [sampleFourth, hQ]
  generalize (nested (k.coin (u, v)).1 (k.q (k.coin (u, v)).1)).1 = z at *
  by_cases e : IsSquare (k.coin (u, v)).1
  · have a := a1 e
    obtain ⟨hx, hy⟩ := IsAff.xOf_eq a
    have hU : (k.x0 + k.eta * u ^ 2 - k.x0) / k.eta = u ^ 2 := by field_simp; ring
    simp only [if_pos (h2.2 e), hx, hy, hU]
    rw [rootPar_of_sq u hb.symm, if_neg]
    · congr 2; field_simp
    · rintro (h | h | h | ⟨h, h'⟩)
      · exact hs h
      · exact a.ne_zero h
      · exact h ⟨u, sq u⟩
      · have : u = 0 := by simpa using h
        exact not_odd_zero (this ▸ hb.1 h')
  · obtain ⟨hu, a⟩ := a2 e
    obtain ⟨hx, hy⟩ := IsAff.xOf_eq a
    have hU : k.eta / (k.toConsts.x1 - (k.toConsts.x1 - k.eta / u ^ 2)) = u ^ 2 := by
      rw [sub_sub_cancel]; field_simp
    simp only [if_neg (fun e' => e (h2.1 e')), hx, hy, hU]
    rw [rootPar_of_sq u hb.symm, if_neg]
    · congr 2; field_simp
    · rintro (h | h | h | ⟨h, h'⟩)
      · exact hs h
      · exact a.ne_zero h
      · exact h ⟨u, sq u⟩
      · exact hu (by simpa using h)

theorem sampleFourth_some {P : C.Point} {c : C.F × Bool} {u v : C.F} (h : k.sampleFourth P c = some (u, v)) :
    v ≠ 0 ∧ k.coin (u, v) = c ∧ k.mapFourth (u, v) = P := by
  obtain ⟨s, σ⟩ := c
  simp only [sampleFourth] at h
  generalize hz : (nested s (k.q s)).1 = z at h
  generalize hQ : P - k.secondPt s σ = Q at h
  generalize hU : (if z ^ 2 = s then (xOf Q - k.x0) / k.eta else k.eta / (k.toConsts.x1 - xOf Q)) = U at h
  by_cases hc : s = 0 ∨ Q = 0 ∨ ¬IsSquare U ∨ (U = 0 ∧ σ = true)
  · rw [if_pos hc] at h; cases h
  rw [if_neg hc] at h
  simp only [not_or, not_not] at hc
  obtain ⟨hs, hQ0, hUs, hU0⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hu, hv⟩ := h
  rw [hu] at hv
  have hu2 : u ^ 2 = U := by rw [← hu, rootPar_sq, if_pos hUs]
  have hpar : odd u ↔ σ = true := by
    by_cases e : U = 0
    · have : u = 0 := by simpa [e] using hu2
      rw [this]
      exact ⟨fun h => absurd h not_odd_zero, fun h => absurd ⟨e, h⟩ hU0⟩
    · rw [← hu]; exact odd_rootPar e _
  obtain ⟨h1, h2, h3⟩ := k.z_sq hs
  rw [hz] at h1 h2 h3
  have aQ := isAff_xOf_yOf hQ0
  have hY : yOf Q ≠ 0 := right_ne_zero_of_mul (Curve.two_mul_y_ne_zero aQ)
  have hg : yOf Q ^ 2 = g C (xOf Q) := aQ.eqn
  have he := k.toConsts.eta_ne_zero
  have fin (hv0 : v ≠ 0) (hcs : g C (k.x0 + k.eta * u ^ 2) * v ^ 2 = s)
      (hf : s = (k.coin (u, v)).1 → k.firstPt (u, v) = Q) :
      v ≠ 0 ∧ k.coin (u, v) = (s, σ) ∧ k.mapFourth (u, v) = P := by
    have hc : k.coin (u, v) = (s, σ) := by
      refine Prod.ext hcs ?_
      cases σ <;> simp_all [coin]
    refine ⟨hv0, hc, ?_⟩
    rw [k.mapFourth_eq hv0, hf (by rw [hc]), hc, ← hQ]; simp
  by_cases e : z ^ 2 = s
  · rw [if_pos e] at hU hv
    have hx : k.x0 + k.eta * u ^ 2 = xOf Q := by rw [hu2, ← hU]; field_simp; ring
    have hv0 : v ≠ 0 := hv ▸ div_ne_zero h3 hY
    refine fin hv0 (by rw [hx, ← hg, ← hv, ← e]; field_simp) fun hs' => ?_
    have a := (k.firstPt_isAff hv0 hs' hz.symm).1 (h2.1 e)
    have : z / v = yOf Q := by rw [← hv]; field_simp
    rw [hx, this] at a
    exact a.point_eq aQ
  · rw [if_neg e] at hU hv
    have hns : ¬IsSquare s := fun e' => e (h2.2 e')
    rw [if_neg hns] at h1
    have hd : k.toConsts.x1 - xOf Q ≠ 0 := sub_ne_zero.2 (k.toConsts.x_ne_x1 hQ0).symm
    have hUne : U ≠ 0 := hU ▸ div_ne_zero he hd
    have hu0 : u ≠ 0 := fun e => hUne (by rw [← hu2, e]; ring)
    have hx : k.toConsts.x1 - k.eta / u ^ 2 = xOf Q := by rw [hu2, ← hU]; field_simp; ring
    have hm := k.toConsts.moebius (pow_ne_zero 2 hu0)
    rw [hx, ← hg] at hm
    have hv0 : v ≠ 0 := hv ▸ div_ne_zero h3 (mul_ne_zero hY (pow_ne_zero 3 hu0))
    refine fin hv0 ?_ fun hs' => ?_
    · have : g C (k.x0 + k.eta * u ^ 2) = -((u ^ 2) ^ 3 * yOf Q ^ 2) := by rw [hm]; ring
      rw [this, ← hv]; field_simp; linear_combination -h1
    · have a := ((k.firstPt_isAff hv0 hs' hz.symm).2 hns).2
      have : z / (v * u ^ 3) = yOf Q := by rw [← hv]; field_simp
      rw [hx, this] at a
      exact a.point_eq aQ

/-- For every point, successful coins correspond one to one to the preimages with v not 0. -/
theorem sampleFourth_exact (P : C.Point) : ExactOn k.mapFourth {uv | uv.2 ≠ 0} P (k.sampleFourth P) := by
  refine ⟨fun c ⟨u, v⟩ h => ?_, fun ⟨u, v⟩ hv hP => ?_⟩
  · obtain ⟨h1, -, h3⟩ := k.sampleFourth_some h
    exact ⟨h1, h3⟩
  · refine ⟨k.coin (u, v), by rw [← hP]; exact k.sampleFourth_coin hv, fun c h => ?_⟩
    exact (k.sampleFourth_some h).2.1.symm

theorem isSquare_div_eta (a : C.F) : IsSquare (a / k.eta) ↔ IsSquare a := by
  obtain ⟨r, hr⟩ := k.eta_isSquare
  have hr0 : r ≠ 0 := fun e => k.toConsts.eta_ne_zero (by rw [hr, e, mul_zero])
  rw [← isSquare_mul_sq_iff (a := a / k.eta) hr0, hr]
  congr! 1; field_simp

theorem isSquare_eta_div {a : C.F} (ha : a ≠ 0) : IsSquare (k.eta / a) ↔ IsSquare a := by
  have he := k.toConsts.eta_ne_zero
  rw [← k.isSquare_div_eta a, ← isSquare_mul_sq_iff (a := k.eta / a) (div_ne_zero ha he)]
  congr! 1; field_simp

/-- The coins that give inputs with u not 0. -/
theorem card_good (P : C.Point) :
    #{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P}
      = #{c : C.F × Bool | c.1 ≠ 0 ∧ k.aCount (decide (IsSquare c.1)) (P - k.secondPt c.1 c.2) = 1} := by
  have he := k.toConsts.eta_ne_zero
  refine Finset.card_bij (fun uv _ => k.coin uv) ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨hu, hv, hP⟩ := h
    refine ⟨k.coin_ne hv, ?_⟩
    have hQ : P - k.secondPt (k.coin (u, v)).1 (k.coin (u, v)).2 = k.firstPt (u, v) := by
      rw [← hP, k.mapFourth_eq hv]; abel
    obtain ⟨a1, a2⟩ := k.firstPt_isAff (u := u) hv rfl rfl
    rw [hQ, aCount, if_pos]
    by_cases e : IsSquare (k.coin (u, v)).1
    · have a := a1 e
      refine ⟨a.ne_zero, ?_⟩
      rw [decide_eq_true e, if_pos rfl, (IsAff.xOf_eq a).1, add_sub_cancel_left,
        isSquare_mul_sq_iff hu]
      exact ⟨by simp [he, hu], k.eta_isSquare⟩
    · have a := (a2 e).2
      refine ⟨a.ne_zero, ?_⟩
      rw [decide_eq_false e, if_neg (by simp), (IsAff.xOf_eq a).1, sub_sub_cancel,
        k.isSquare_eta_div (pow_ne_zero 2 hu)]
      exact ⟨u, sq u⟩
  · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' e
    simp only [mem_filter, mem_univ, true_and] at h h'
    have a := k.sampleFourth_coin (u := u) h.2.1
    have a' := k.sampleFourth_coin (u := u') h'.2.1
    rw [h.2.2, e] at a
    rw [h'.2.2, a] at a'
    exact Option.some.inj a'
  · rintro ⟨s, σ⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨hs, ha⟩ := h
    obtain ⟨-, h2, -⟩ := k.z_sq hs
    rw [aCount] at ha
    have hc := by_contra fun hc => zero_ne_one ((if_neg hc).symm.trans ha)
    · have hsm : ∃ uv, k.sampleFourth P (s, σ) = some uv ∧ uv.1 ≠ 0 := by
        simp only [sampleFourth]
        generalize P - k.secondPt s σ = Q at *
        have hU : (if (nested s (k.q s)).1 ^ 2 = s then (xOf Q - k.x0) / k.eta
            else k.eta / (k.toConsts.x1 - xOf Q)) ≠ 0 ∧ IsSquare
            (if (nested s (k.q s)).1 ^ 2 = s then (xOf Q - k.x0) / k.eta
            else k.eta / (k.toConsts.x1 - xOf Q)) := by
          have hd : k.toConsts.x1 - xOf Q ≠ 0 := sub_ne_zero.2 (k.toConsts.x_ne_x1 hc.1).symm
          by_cases e : IsSquare s
          · have := hc.2
            rw [decide_eq_true e, if_pos rfl] at this
            rw [if_pos (h2.2 e), k.isSquare_div_eta]
            exact ⟨div_ne_zero (sub_ne_zero.2 this.1) he, this.2⟩
          · have := hc.2
            rw [decide_eq_false e, if_neg (by simp)] at this
            rw [if_neg (fun e' => e (h2.1 e')), k.isSquare_eta_div hd]
            exact ⟨div_ne_zero he hd, this⟩
        generalize (if (nested s (k.q s)).1 ^ 2 = s then (xOf Q - k.x0) / k.eta
            else k.eta / (k.toConsts.x1 - xOf Q)) = U at *
        rw [if_neg (by simp [hs, hc.1, hU.1, hU.2])]
        refine ⟨_, rfl, fun e => hU.1 ?_⟩
        have := rootPar_sq (a := U) (σ = true)
        rw [if_pos hU.2] at this
        simp only at e
        rw [← this, e]; ring
      obtain ⟨⟨u, v⟩, h1, hu⟩ := hsm
      obtain ⟨b1, b2, b3⟩ := k.sampleFourth_some h1
      exact ⟨(u, v), by simp only [mem_filter, mem_univ, true_and]; exact ⟨hu, b1, b3⟩, b2⟩

theorem aCount_le (e : Bool) (Q : C.Point) : k.aCount e Q = if k.aCount e Q = 1 then 1 else 0 := by
  rw [aCount]; split_ifs <;> simp_all

/-- On inputs with u, v not 0 the law of the map is a sum of two convolutions. -/
theorem fibre_good (P : C.Point) :
    #{uv : C.F × C.F | uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ k.mapFourth uv = P}
      = ∑ e : Bool, ∑ Q, k.aCount e Q * k.bCount e (P - Q) := by
  rw [k.card_good, card_filter]
  simp only [bCount, card_filter, mul_sum]
  symm
  calc ∑ e : Bool, ∑ Q, ∑ c : C.F × Bool, k.aCount e Q *
        (if c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧ k.secondPt c.1 c.2 = P - Q then 1 else 0)
      = ∑ c : C.F × Bool, ∑ e : Bool, ∑ Q, k.aCount e Q *
        (if c.1 ≠ 0 ∧ (IsSquare c.1 ↔ e = true) ∧ k.secondPt c.1 c.2 = P - Q then 1 else 0) := by
        rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (decide (IsSquare c.1)),
          Finset.sum_eq_single (P - k.secondPt c.1 c.2)]
        · rw [k.aCount_le]
          by_cases h : c.1 = 0 <;> simp [h]
        · intro Q _ hQ
          rw [if_neg, mul_zero]
          rintro ⟨-, -, h⟩
          exact hQ (by rw [h]; abel)
        · simp
        · intro e _ he
          refine Finset.sum_eq_zero fun Q _ => ?_
          rw [if_neg, mul_zero]
          rintro ⟨-, h, -⟩
          apply he
          cases e <;> simp_all
        · simp
end ConstsFourth

end HashToGroup.Proof
