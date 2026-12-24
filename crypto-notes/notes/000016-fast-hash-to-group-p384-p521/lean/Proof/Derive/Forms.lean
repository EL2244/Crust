import Proof.Basic

/-! # DERIVE: totality and equivalent forms -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem plain_pt {x y : C.F} (h : y ^ 2 = g C x) :
    Reps (toPt (x, y, 1)) (x, y, 1) ∧ IsAff (toPt (x, y, 1)) x y := by
  have := reps_of_eqn (C := C) (X := x) (Y := y) (Z := 1) one_ne_zero (by simpa using h)
  simpa using this

theorem root_mul_pow (a : C.F) : a * a ^ ((C.p - 3) / 4) = root a := by
  have := C.p_mod_four
  have e : (C.p + 1) / 4 = (C.p - 3) / 4 + 1 := by omega
  unfold root; rw [e, pow_succ]; ring

theorem pow_fermat {a : C.F} (h : a ≠ 0) : (a ^ ((C.p - 3) / 4)) ^ 4 * a ^ 2 = 1 := by
  have := C.p_mod_four
  have e : (C.p - 3) / 4 * 4 + 2 = C.p - 1 := by omega
  rw [← pow_mul, ← pow_add, e]; exact ZMod.pow_card_sub_one_eq_one h

namespace Consts
variable (k : Consts C) (s t : C.F)

theorem isSquare_g_x0 : IsSquare (g C k.x0) := by
  rw [k.g_x0]
  obtain ⟨e, he⟩ := k.eta_isSquare
  exact ⟨e ^ 3, by rw [he]; ring⟩

theorem other_pt {W r y : C.F} (hW : W ≠ 0) (hr : r ≠ 0)
    (h : y ^ 2 * W = -g C (k.x0 + k.eta * W) * r ^ 2) :
    Reps (toPt ((k.x1 * W - k.eta) * r, y, W * r)) ((k.x1 * W - k.eta) * r, y, W * r) ∧
      IsAff (toPt ((k.x1 * W - k.eta) * r, y, W * r)) (k.x1 - k.eta / W) (y / (W * r)) := by
  have e : (k.x1 * W - k.eta) * r / (W * r) = k.x1 - k.eta / W := by field_simp
  have hm := k.moebius hW
  have := reps_of_eqn (C := C) (X := (k.x1 * W - k.eta) * r) (Y := y) (Z := W * r) (mul_ne_zero hW hr) (by
    rw [e, div_pow, div_eq_iff (pow_ne_zero _ (mul_ne_zero hW hr))]
    apply mul_left_cancel₀ hW
    linear_combination h - r ^ 2 * hm)
  rwa [e] at this

theorem good_iff : k.good s ↔ IsSquare (g C (k.x0 + k.eta * -s ^ 2)) := by
  unfold good; rw [mul_neg, ← sub_eq_add_neg]

theorem ne_zero_of_not_isSquare (h : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2))) : t ≠ 0 := by
  rintro rfl; apply h; simpa using k.isSquare_g_x0

theorem ne_zero_of_odd {s : C.F} (h : odd s) : s ≠ 0 := by
  rintro rfl; exact not_odd_zero h

theorem sign_sq (c : Prop) [Decidable c] (y : C.F) : (if c then -y else y) ^ 2 = y ^ 2 := by
  split_ifs <;> ring

theorem codeCore_good_odd (hg : k.good s) (ho : odd s) : k.codeCore s t =
    ((k.x1 * -s ^ 2 - k.eta) * s,
      (if odd t then -root (g C (k.x0 + k.eta * -s ^ 2)) else root (g C (k.x0 + k.eta * -s ^ 2))), -s ^ 2 * s) := by
  have h := (root_sq_iff _).2 ((k.good_iff s).1 hg)
  simp only [codeCore, hg, ho, h, ite_true, and_true, true_and, or_true]

theorem codeCore_good_even (hg : k.good s) (ho : ¬odd s) : k.codeCore s t =
    (k.x0 + k.eta * -s ^ 2,
      (if odd t then -root (g C (k.x0 + k.eta * -s ^ 2)) else root (g C (k.x0 + k.eta * -s ^ 2))), 1) := by
  have h := (root_sq_iff _).2 ((k.good_iff s).1 hg)
  simp only [codeCore, hg, ho, h, ite_true, and_true, true_and, not_true, or_false, ite_false]

theorem codeCore_bad_sq (hg : ¬k.good s) (hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))) : k.codeCore s t =
    (k.x0 + k.eta * t ^ 2,
      (if odd t then -root (g C (k.x0 + k.eta * t ^ 2)) else root (g C (k.x0 + k.eta * t ^ 2))), 1) := by
  have h := (root_sq_iff _).2 hA
  simp only [codeCore, hg, h, ite_true, and_true, false_and, not_true, or_false, ite_false]

theorem codeCore_bad_nsq (hg : ¬k.good s) (hA : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2))) : k.codeCore s t =
    ((k.x1 * t ^ 2 - k.eta) * t, root (g C (k.x0 + k.eta * t ^ 2)), t ^ 2 * t) := by
  have h := mt (root_sq_iff _).1 hA
  simp only [codeCore, hg, h, ite_true, and_false, false_and, not_false_eq_true, or_false, ite_false]

theorem pt_good_odd (hg : k.good s) (ho : odd s) : Reps (k.mapCore (s, t)) (k.codeCore s t) ∧
    IsAff (k.mapCore (s, t)) (k.x1 - k.eta / -s ^ 2)
      ((if odd t then -root (g C (k.x0 + k.eta * -s ^ 2)) else root (g C (k.x0 + k.eta * -s ^ 2))) / (-s ^ 2 * s)) := by
  have h := (root_sq_iff _).2 ((k.good_iff s).1 hg)
  have hs := ne_zero_of_odd ho
  unfold mapCore; simp only; rw [k.codeCore_good_odd s t hg ho]
  exact k.other_pt (neg_ne_zero.2 (pow_ne_zero _ hs)) hs (by rw [sign_sq, h]; ring)

theorem pt_good_even (hg : k.good s) (ho : ¬odd s) : Reps (k.mapCore (s, t)) (k.codeCore s t) ∧
    IsAff (k.mapCore (s, t)) (k.x0 + k.eta * -s ^ 2)
      (if odd t then -root (g C (k.x0 + k.eta * -s ^ 2)) else root (g C (k.x0 + k.eta * -s ^ 2))) := by
  have h := (root_sq_iff _).2 ((k.good_iff s).1 hg)
  unfold mapCore; simp only; rw [k.codeCore_good_even s t hg ho]
  exact plain_pt (by rw [sign_sq, h])

theorem pt_bad_sq (hg : ¬k.good s) (hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))) :
    Reps (k.mapCore (s, t)) (k.codeCore s t) ∧ IsAff (k.mapCore (s, t)) (k.x0 + k.eta * t ^ 2)
      (if odd t then -root (g C (k.x0 + k.eta * t ^ 2)) else root (g C (k.x0 + k.eta * t ^ 2))) := by
  have h := (root_sq_iff _).2 hA
  unfold mapCore; simp only; rw [k.codeCore_bad_sq s t hg hA]
  exact plain_pt (by rw [sign_sq, h])

theorem pt_bad_nsq (hg : ¬k.good s) (hA : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2))) :
    Reps (k.mapCore (s, t)) (k.codeCore s t) ∧ IsAff (k.mapCore (s, t)) (k.x1 - k.eta / t ^ 2)
      (root (g C (k.x0 + k.eta * t ^ 2)) / (t ^ 2 * t)) := by
  have h := root_sq_of_not hA
  have ht := k.ne_zero_of_not_isSquare t hA
  unfold mapCore; simp only; rw [k.codeCore_bad_nsq s t hg hA]
  exact k.other_pt (pow_ne_zero _ ht) ht (by rw [h])

/-- On every input the code returns a valid triple of a point of the curve. -/
theorem codeCore_reps : Reps (k.mapCore (s, t)) (k.codeCore s t) := by
  by_cases hg : k.good s
  · by_cases ho : odd s
    · exact (k.pt_good_odd s t hg ho).1
    · exact (k.pt_good_even s t hg ho).1
  · by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · exact (k.pt_bad_sq s t hg hA).1
    · exact (k.pt_bad_nsq s t hg hA).1

theorem mapCore_ne_zero : k.mapCore (s, t) ≠ 0 := by
  by_cases hg : k.good s
  · by_cases ho : odd s
    · exact (k.pt_good_odd s t hg ho).2.ne_zero
    · exact (k.pt_good_even s t hg ho).2.ne_zero
  · by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · exact (k.pt_bad_sq s t hg hA).2.ne_zero
    · exact (k.pt_bad_nsq s t hg hA).2.ne_zero

/-- The mathematical description of lines 1 to 5. -/
theorem mapCore_isAff :
    let r := if k.good s then s else t
    let W := if k.good s then -s ^ 2 else t ^ 2
    let A := g C (k.x0 + k.eta * W)
    let y := if odd t ∧ IsSquare A then -root A else root A
    if ¬IsSquare A ∨ (k.good s ∧ odd s) then W ≠ 0 ∧ IsAff (k.mapCore (s, t)) (k.x1 - k.eta / W) (y / (W * r))
    else IsAff (k.mapCore (s, t)) (k.x0 + k.eta * W) y := by
  by_cases hg : k.good s
  · have hA := (k.good_iff s).1 hg
    by_cases ho : odd s
    · simp only [hg, ho, hA, ite_true, and_true, true_and, or_true]
      exact ⟨neg_ne_zero.2 (pow_ne_zero _ (ne_zero_of_odd ho)), (k.pt_good_odd s t hg ho).2⟩
    · simp only [hg, ho, hA, ite_true, and_true, true_and, not_true, or_false, ite_false]
      exact (k.pt_good_even s t hg ho).2
  · by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · simp only [hg, hA, ite_true, and_true, false_and, not_true, or_false, ite_false]
      exact (k.pt_bad_sq s t hg hA).2
    · simp only [hg, hA, ite_true, and_false, false_and, not_false_eq_true, or_false, ite_false]
      exact ⟨pow_ne_zero _ (k.ne_zero_of_not_isSquare t hA), (k.pt_bad_nsq s t hg hA).2⟩

/-- The merged power: for a nonzero square D, with G = (A D D)^((p-3)/4), the product A D G is the
root of A, and (A D G) G D is the square of that root divided by A. -/
theorem merged {A d : C.F} (hA : A ≠ 0) (hd : d ≠ 0) :
    A * d ^ 2 * (A * d ^ 2 * d ^ 2) ^ ((C.p - 3) / 4) = root A ∧
    root A * (A * d ^ 2 * d ^ 2) ^ ((C.p - 3) / 4) * d ^ 2 * A = root A ^ 2 := by
  have h1 := root_mul_pow A
  have h2 := pow_fermat hd
  have e : (A * d ^ 2 * d ^ 2) ^ ((C.p - 3) / 4) = A ^ ((C.p - 3) / 4) * (d ^ ((C.p - 3) / 4)) ^ 4 := by
    rw [show A * d ^ 2 * d ^ 2 = A * d ^ 4 by ring, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4]
  rw [e]
  generalize A ^ ((C.p - 3) / 4) = a at *
  generalize (d ^ ((C.p - 3) / 4)) ^ 4 = b at *
  constructor
  · linear_combination A * a * h2 + h1
  · linear_combination root A * A * a * h2 + root A * h1

theorem merged_sq {A d : C.F} (hA : A ≠ 0) (hd : d ≠ 0) (h : IsSquare A) :
    root A * (A * d ^ 2 * d ^ 2) ^ ((C.p - 3) / 4) * d ^ 2 = 1 := by
  apply mul_right_cancel₀ hA
  rw [(merged hA hd).2, (root_sq_iff _).2 h, one_mul]

theorem merged_nsq {A d : C.F} (hA : A ≠ 0) (hd : d ≠ 0) (h : ¬IsSquare A) :
    root A * (A * d ^ 2 * d ^ 2) ^ ((C.p - 3) / 4) * d ^ 2 = -1 := by
  apply mul_right_cancel₀ hA
  rw [(merged hA hd).2, root_sq_of_not h]; ring

theorem exists_D (r : C.F) : ∃ d : C.F, d ≠ 0 ∧ (if r ^ 2 = 0 then 1 else r ^ 2) = d ^ 2 ∧ (r ≠ 0 → d = r) := by
  by_cases h : r = 0
  · exact ⟨1, one_ne_zero, by simp [h], fun h' => absurd h h'⟩
  · exact ⟨r, h, by simp [h], fun _ => rfl⟩

theorem affineForm_isAff : IsAff (k.mapCore (s, t)) (k.affineForm s t).1 (k.affineForm s t).2 := by
  by_cases hg : k.good s
  · have hA := (k.good_iff s).1 hg
    obtain ⟨d, hd, e, hr⟩ := exists_D s
    have h1 := (merged (g_ne_zero (k.x0 + k.eta * -s ^ 2)) hd).1
    have h2 := merged_sq (g_ne_zero _) hd hA
    by_cases ho : odd s
    · have hs := ne_zero_of_odd ho
      obtain rfl := hr hs
      simp only [affineForm, hg, ho, ite_true, e, h1, h2, and_true, true_and, or_true]
      convert (k.pt_good_odd d t hg ho).2 using 1
      · generalize root _ * _ = i at h2
        have : i = (d ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h2
        rw [this]; field_simp
      · generalize root _ * _ = i at h2
        have : i = (d ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left h2
        rw [this]; field_simp
    · simp only [affineForm, hg, ho, ite_true, e, h1, h2, and_true, true_and, not_true, or_false, ite_false]
      exact (k.pt_good_even s t hg ho).2
  · obtain ⟨d, hd, e, hr⟩ := exists_D t
    have h1 := (merged (g_ne_zero (k.x0 + k.eta * t ^ 2)) hd).1
    by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · have h2 := merged_sq (g_ne_zero _) hd hA
      simp only [affineForm, hg, ite_true, e, h1, h2, and_true, false_and, not_true, or_false, ite_false]
      exact (k.pt_bad_sq s t hg hA).2
    · have h2 := merged_nsq (g_ne_zero _) hd hA
      have h3 : (-1 : C.F) ≠ 1 := fun h => C.two_ne_zero' (by linear_combination -h)
      obtain rfl := hr (k.ne_zero_of_not_isSquare t hA)
      simp only [affineForm, hg, ite_true, e, h1, h2, h3, and_false, false_and, not_false_eq_true, or_false, ite_false]
      convert (k.pt_bad_nsq s d hg hA).2 using 1
      · generalize root _ * _ = i at h2
        have : i = -(d ^ 2)⁻¹ := by field_simp; linear_combination h2
        rw [this]; field_simp
      · generalize root _ * _ ^ _ = i at h2
        have : i = -(d ^ 2)⁻¹ := by field_simp; linear_combination h2
        rw [this]; field_simp

theorem twoRootForm_eq : k.twoRootForm s t = k.codeCore s t := by
  have hgd : root (g C (k.x0 - k.eta * s ^ 2)) ^ 2 = g C (k.x0 - k.eta * s ^ 2) ↔ k.good s := root_sq_iff _
  have e : k.x0 + k.eta * -s ^ 2 = k.x0 - k.eta * s ^ 2 := by ring
  by_cases hg : k.good s
  · have h := hgd.2 hg
    simp only [twoRootForm, codeCore, hg, h, e, ite_true, true_or]
  · have h := mt hgd.1 hg
    simp only [twoRootForm, codeCore, hg, h, ite_false, false_or]

theorem xOnlyForm_eq : (k.xOnlyForm s t).2 ≠ 0 ∧ xOf (k.mapCore (s, t)) = (k.xOnlyForm s t).1 / (k.xOnlyForm s t).2 := by
  by_cases hg : k.good s
  · by_cases ho : odd s
    · have hs := ne_zero_of_odd ho
      simp only [xOnlyForm, hg, ho, ite_true, and_true, or_true]
      refine ⟨neg_ne_zero.2 (pow_ne_zero _ hs), ?_⟩
      rw [(IsAff.xOf_eq (k.pt_good_odd s t hg ho).2).1]; field_simp; ring
    · simp only [xOnlyForm, hg, ho, ite_true, and_false, true_or, not_true, or_false, ite_false]
      refine ⟨one_ne_zero, ?_⟩
      rw [(IsAff.xOf_eq (k.pt_good_even s t hg ho).2).1, div_one]
  · by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · simp only [xOnlyForm, hg, hA, ite_true, false_and, or_true, not_true, or_false, ite_false]
      refine ⟨one_ne_zero, ?_⟩
      rw [(IsAff.xOf_eq (k.pt_bad_sq s t hg hA).2).1, div_one]
    · have ht := k.ne_zero_of_not_isSquare t hA
      simp only [xOnlyForm, hg, hA, ite_true, false_and, not_false_eq_true, or_false, ite_false]
      refine ⟨pow_ne_zero _ ht, ?_⟩
      rw [(IsAff.xOf_eq (k.pt_bad_nsq s t hg hA).2).1]; field_simp

theorem mapTotal_sq (hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))) : IsAff (k.mapTotal t) (k.x0 + k.eta * t ^ 2)
    (if odd t then -root (g C (k.x0 + k.eta * t ^ 2)) else root (g C (k.x0 + k.eta * t ^ 2))) := by
  have h := (root_sq_iff _).2 hA
  simp only [mapTotal, h, ite_true]
  exact (plain_pt (by rw [sign_sq, h])).2

theorem mapTotal_nsq (hA : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2))) : IsAff (k.mapTotal t) (k.x1 - k.eta / t ^ 2)
    (root (g C (k.x0 + k.eta * t ^ 2)) / (t ^ 2 * t)) := by
  have h := mt (root_sq_iff _).1 hA
  have ht := k.ne_zero_of_not_isSquare t hA
  simp only [mapTotal, h, ite_false]
  exact (k.other_pt (pow_ne_zero _ ht) ht (by rw [root_sq_of_not hA])).2

theorem mapTotal_inj_sq {t t' : C.F} (h : IsSquare (g C (k.x0 + k.eta * t ^ 2)))
    (h' : IsSquare (g C (k.x0 + k.eta * t' ^ 2))) (e : k.mapTotal t = k.mapTotal t') : t = t' := by
  obtain ⟨ex, ey⟩ := (k.mapTotal_sq t h).unique (e ▸ k.mapTotal_sq t' h')
  have e2 : t ^ 2 = t' ^ 2 := mul_left_cancel₀ k.eta_ne_zero (add_left_cancel ex)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with e3 | e3
  · exact e3
  · by_cases h0 : t' = 0
    · rw [e3, h0, neg_zero]
    · exfalso
      rw [e2, e3] at ey
      have hr := root_ne_zero (g_ne_zero (k.x0 + k.eta * t' ^ 2))
      have ho := odd_neg_iff h0
      apply mul_ne_zero C.two_ne_zero' hr
      by_cases o : odd t'
      · simp only [ho, o, not_true, ite_true, ite_false] at ey; linear_combination ey
      · simp only [ho, o, not_false_eq_true, ite_true, ite_false] at ey; linear_combination -ey

theorem mapTotal_inj_nsq {t t' : C.F} (h : ¬IsSquare (g C (k.x0 + k.eta * t ^ 2)))
    (h' : ¬IsSquare (g C (k.x0 + k.eta * t' ^ 2))) (e : k.mapTotal t = k.mapTotal t') : t = t' := by
  obtain ⟨ex, ey⟩ := (k.mapTotal_nsq t h).unique (e ▸ k.mapTotal_nsq t' h')
  have ht := k.ne_zero_of_not_isSquare t h
  have ht' := k.ne_zero_of_not_isSquare t' h'
  have he := k.eta_ne_zero
  have e2 : t ^ 2 = t' ^ 2 := by
    have : k.eta / t ^ 2 = k.eta / t' ^ 2 := sub_right_injective ex
    rw [div_eq_div_iff (pow_ne_zero _ ht) (pow_ne_zero _ ht')] at this
    exact (mul_left_cancel₀ he this).symm
  rw [e2] at ey
  have hr := root_ne_zero (g_ne_zero (k.x0 + k.eta * t' ^ 2))
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ ht') ht) (mul_ne_zero (pow_ne_zero _ ht') ht')] at ey
  exact (mul_left_cancel₀ (pow_ne_zero 2 ht') (mul_left_cancel₀ hr ey)).symm

theorem fibre_mapTotal_le (P : C.Point) : fibre k.mapTotal P ≤ 2 := by
  unfold fibre
  rw [← card_filter_add_card_filter_not (fun t => IsSquare (g C (k.x0 + k.eta * t ^ 2)))]
  refine Nat.add_le_add (b := 1) (d := 1) (card_le_one.2 ?_) (card_le_one.2 ?_)
  · intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact k.mapTotal_inj_sq ha.2 hb.2 (ha.1.trans hb.1.symm)
  · intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact k.mapTotal_inj_nsq ha.2 hb.2 (ha.1.trans hb.1.symm)

/-- Negating t negates the point. -/
theorem mapCore_neg_t {t : C.F} (ht : t ≠ 0) : k.mapCore (s, -t) = -k.mapCore (s, t) := by
  have sg (y : C.F) : (if odd (-t) then -y else y) = -(if odd t then -y else y) := by
    rw [odd_neg_iff ht]; by_cases o : odd t <;> simp [o]
  by_cases hg : k.good s
  · by_cases ho : odd s
    · refine (k.pt_good_odd s (-t) hg ho).2.point_eq ?_
      rw [sg, neg_div]; exact (k.pt_good_odd s t hg ho).2.neg
    · refine (k.pt_good_even s (-t) hg ho).2.point_eq ?_
      rw [sg]; exact (k.pt_good_even s t hg ho).2.neg
  · by_cases hq : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · refine (k.pt_bad_sq s (-t) hg (by rwa [neg_sq])).2.point_eq ?_
      rw [sg, neg_sq]; exact (k.pt_bad_sq s t hg hq).2.neg
    · refine (k.pt_bad_nsq s (-t) hg (by rwa [neg_sq])).2.point_eq ?_
      rw [neg_sq, mul_neg, div_neg]; exact (k.pt_bad_nsq s t hg hq).2.neg

/-! ## Further forms -/

/-- The affine form in which one inversion of D also tells whether D is a square. -/
noncomputable def gcdForm : C.F × C.F :=
  let s1 := if s = 0 then 1 else s
  let t1 := if t = 0 then 1 else t
  let A1 := g C (k.x0 - k.eta * s ^ 2)
  let D := A1 * (s1 * t1) ^ 2
  let gd := IsSquare D
  let Di := D⁻¹
  let i := Di * A1 * s1 * t1 * (if gd then t1 else s1)
  let W := if gd then -s ^ 2 else t ^ 2
  let x := k.x0 + k.eta * W
  let y := root (g C x)
  let sq := y ^ 2 = g C x
  let y := if odd t ∧ sq then -y else y
  let iW := if gd then -i ^ 2 else i ^ 2
  if ¬sq ∨ (gd ∧ odd s) then (k.x1 - k.eta * iW, y * iW * i) else (x, y)

theorem gcdForm_isAff :
    IsAff (k.mapCore (s, t)) (k.gcdForm s t).1 (k.gcdForm s t).2 := by
  obtain ⟨s1, hs1, es, hs⟩ : ∃ s1 : C.F, s1 ≠ 0 ∧ (if s = 0 then 1 else s) = s1 ∧ (s ≠ 0 → s1 = s) := by
    by_cases h : s = 0
    · exact ⟨1, one_ne_zero, by simp [h], fun h' => absurd h h'⟩
    · exact ⟨s, h, by simp [h], fun _ => rfl⟩
  obtain ⟨t1, ht1, et, ht⟩ : ∃ t1 : C.F, t1 ≠ 0 ∧ (if t = 0 then 1 else t) = t1 ∧ (t ≠ 0 → t1 = t) := by
    by_cases h : t = 0
    · exact ⟨1, one_ne_zero, by simp [h], fun h' => absurd h h'⟩
    · exact ⟨t, h, by simp [h], fun _ => rfl⟩
  have hA := g_ne_zero (C := C) (k.x0 - k.eta * s ^ 2)
  have hgd : IsSquare (g C (k.x0 - k.eta * s ^ 2) * (s1 * t1) ^ 2) ↔ k.good s := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r / (s1 * t1), by field_simp; linear_combination hr⟩
    · intro h; exact IsSquare.mul h (IsSquare.sq _)
  simp only [gcdForm, es, et, hgd]
  by_cases hg : k.good s
  · have h := (root_sq_iff _).2 ((k.good_iff s).1 hg)
    by_cases ho : odd s
    · have s0 := ne_zero_of_odd ho
      rw [hs s0] at *
      simp only [hg, ho, h, ite_true, and_true, true_and, or_true]
      convert (k.pt_good_odd s t hg ho).2 using 1 <;> field_simp
    · simp only [hg, ho, h, ite_true, and_true, true_and, not_true, or_false, ite_false]
      exact (k.pt_good_even s t hg ho).2
  · by_cases hq : IsSquare (g C (k.x0 + k.eta * t ^ 2))
    · have h := (root_sq_iff _).2 hq
      simp only [hg, h, ite_true, and_true, false_and, not_true, or_false, ite_false]
      exact (k.pt_bad_sq s t hg hq).2
    · have h := mt (root_sq_iff _).1 hq
      have t0 := k.ne_zero_of_not_isSquare t hq
      rw [ht t0] at *
      simp only [hg, h, ite_true, and_false, false_and, not_false_eq_true, or_false, ite_false]
      convert (k.pt_bad_nsq s t hg hq).2 using 1 <;> field_simp

/-- The abscissa from two symbols, with the branch chosen as: odd s if s is good, else not sq. -/
noncomputable def xOnlyForm' : C.F × C.F :=
  let W := if k.good s then -s ^ 2 else t ^ 2
  let sq := IsSquare (g C (k.x0 + k.eta * t ^ 2))
  if (if k.good s then odd s else ¬sq) then (k.x1 * W - k.eta, W) else (k.x0 + k.eta * W, 1)

theorem xOnlyForm'_eq : k.xOnlyForm' s t = k.xOnlyForm s t := by
  by_cases hg : k.good s <;> simp [xOnlyForm', xOnlyForm, hg]

end Consts

end HashToGroup.Proof
