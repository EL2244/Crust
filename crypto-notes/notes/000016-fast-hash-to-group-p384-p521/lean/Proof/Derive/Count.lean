import Proof.Derive.Forms
import Proof.Statistics

/-! # DERIVE: exact counts and distance from uniform -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve}

theorem sum_sq_eq (f : C.F → ℤ) :
    ∑ s : C.F, f (s ^ 2) = ∑ a : C.F, (quadraticChar C.F a + 1) * f a := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun s : C.F => s ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => f a) (fun s hs => by rw [(Finset.mem_filter.1 hs).2]),
    Finset.sum_const, nsmul_eq_mul, ← quadraticChar_card_sqrts ringChar_ne_two a]
  congr 2
  congr 1
  ext x; simp

theorem card_sqrt_filter {a : C.F} (ha : a ≠ 0) (Q : C.F → Prop)
    (hQ : ∀ r, r ^ 2 = a → (Q (-r) ↔ ¬Q r)) {d : DecidablePred fun r : C.F => r ^ 2 = a ∧ Q r} :
    #{r : C.F | r ^ 2 = a ∧ Q r} = if IsSquare a then 1 else 0 := by
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have hr' : r ^ 2 = a := by rw [hr]; ring
    have main : ∀ r : C.F, r ^ 2 = a → Q r → #{r : C.F | r ^ 2 = a ∧ Q r} = 1 := by
      intro r hr hq
      rw [Finset.card_eq_one]
      refine ⟨r, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hqx⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans hr.symm) with e | e
        · exact e
        · subst e; exact absurd hq ((hQ r hr).1 hqx)
      · rintro rfl; exact ⟨hr, hq⟩
    by_cases hq : Q r
    · exact main r hr' hq
    · exact main (-r) (by rw [neg_sq, hr']) ((hQ r hr').2 hq)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro r - ⟨hr, -⟩
    exact h ⟨r, by rw [← hr]; ring⟩

theorem root_sq_eq_or (c : C.F) : root (c ^ 2) = c ∨ root (c ^ 2) = -c :=
  sq_eq_sq_iff_eq_or_eq_neg.1 ((root_sq_iff _).2 ⟨c, by ring⟩)

theorem ne_neg_self' {c : C.F} (hc : c ≠ 0) : c ≠ -c := fun e =>
  hc ((mul_eq_zero.1 (show (2 : C.F) * c = 0 by linear_combination e)).resolve_left C.two_ne_zero')

theorem sign_eq {c : C.F} (hc : c ≠ 0) (o : Prop) :
    (if o then -root (c ^ 2) else root (c ^ 2)) = c ↔ (o ↔ root (c ^ 2) ≠ c) := by
  have h := ne_neg_self' hc
  rcases root_sq_eq_or c with e | e <;> rw [e] <;> by_cases ho : o <;> simp [ho, h, h.symm]

theorem sign_eq_neg {c : C.F} (hc : c ≠ 0) (o : Prop) :
    (if o then -root (c ^ 2) else root (c ^ 2)) = -c ↔ (o ↔ root (c ^ 2) = c) := by
  have h := ne_neg_self' hc
  rcases root_sq_eq_or c with e | e <;> rw [e] <;> by_cases ho : o <;> simp [ho, h, h.symm]

theorem eq_iff_coords {P Q : C.Point} {x y : C.F} (hQ : IsAff Q x y) (hP : P ≠ 0) :
    Q = P ↔ x = xOf P ∧ y = yOf P := by
  constructor
  · rintro rfl; exact hQ.unique (isAff_xOf_yOf hP)
  · rintro ⟨rfl, rfl⟩; exact hQ.point_eq (isAff_xOf_yOf hP)

theorem yOf_sq {P : C.Point} (hP : P ≠ 0) : g C (xOf P) = yOf P ^ 2 := (isAff_xOf_yOf hP).eqn.symm

theorem yOf_ne_zero {P : C.Point} (hP : P ≠ 0) : yOf P ≠ 0 := fun e =>
  g_ne_zero (xOf P) (by rw [yOf_sq hP, e]; ring)

theorem card_parity (o : Prop) {d : DecidablePred fun t : C.F => odd t ↔ o} {d' : Decidable o} :
    #{t : C.F | odd t ↔ o} = if o then (C.p - 1) / 2 else (C.p + 1) / 2 := by
  split_ifs with h
  · rw [← card_odd]; congr 1; ext t; simp [h]
  · rw [← card_even]; congr 1; ext t; simp [h]

namespace Consts
variable (k : Consts C)

theorem bad_eq : 2 * (k.bad : ℤ) = C.p - 1 + 2 * trace C := by
  have he := k.eta_ne_zero
  have hS := sum_chi_g (C := C)
  have h1 : ∑ s : C.F, quadraticChar C.F (g C (k.x0 - k.eta * s ^ 2)) = C.p - 2 * (k.bad : ℤ) := by
    have : ∀ s : C.F, quadraticChar C.F (g C (k.x0 - k.eta * s ^ 2))
        = 1 - 2 * (if ¬k.good s then 1 else 0) := by
      intro s
      by_cases hg : k.good s
      · rw [(quadraticChar_one_iff_isSquare (g_ne_zero _)).2 hg]; simp [hg]
      · rw [quadraticChar_neg_one_iff_not_isSquare.2 hg]; simp [hg]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp [card_F, bad]
  have h2 : ∑ a : C.F, quadraticChar C.F (g C (k.x0 - k.eta * a)) = -trace C := by
    rw [← hS]
    exact Fintype.sum_bijective (fun a => k.x0 - k.eta * a)
      ((Finite.injective_iff_bijective).1 fun a b h => mul_left_cancel₀ he (by linear_combination -h))
      _ _ fun _ => rfl
  have h3 : ∑ a : C.F, quadraticChar C.F (g C (k.x1 + k.eta / a)) = -trace C := by
    rw [← hS]
    refine Fintype.sum_bijective (fun a => k.x1 + k.eta / a)
      ((Finite.injective_iff_bijective).1 fun a b h => ?_) _ _ fun _ => rfl
    have : k.eta * a⁻¹ = k.eta * b⁻¹ := by simpa [div_eq_mul_inv] using h
    exact inv_injective (mul_left_cancel₀ he this)
  have h4 : ∀ a : C.F, quadraticChar C.F a * quadraticChar C.F (g C (k.x0 - k.eta * a))
      = quadraticChar C.F (g C (k.x1 + k.eta / a)) + if a = 0 then 1 else 0 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have : ¬IsSquare (g C k.x1) := by
        rw [k.g_x1, isSquare_neg_iff (pow_ne_zero _ he), not_not]
        exact k.eta_isSquare.pow 3
      simp [quadraticChar_neg_one_iff_not_isSquare.2 this]
    · have m := k.moebius (neg_ne_zero.2 ha)
      have e : g C (k.x0 - k.eta * a) = a ^ 3 * g C (k.x1 + k.eta / a) := by
        have e1 : k.x1 - k.eta / -a = k.x1 + k.eta / a := by rw [div_neg, sub_neg_eq_add]
        have e2 : k.x0 + k.eta * -a = k.x0 - k.eta * a := by ring
        rw [e1, e2] at m; linear_combination m
      have hq := quadraticChar_sq_one ha
      rw [e, map_mul, map_pow, if_neg ha]
      linear_combination (quadraticChar C.F a ^ 2 + 1) * quadraticChar C.F (g C (k.x1 + k.eta / a)) * hq
  have h5 := sum_sq_eq (C := C) fun a => quadraticChar C.F (g C (k.x0 - k.eta * a))
  simp only [add_mul, one_mul, Finset.sum_add_distrib, h4, h1, h2, h3] at h5
  simp at h5
  omega

/-- Preimages that reach P directly. -/
noncomputable def direct (P : C.Point) : ℕ :=
  let W := (xOf P - k.x0) / k.eta
  let h := if root (yOf P ^ 2) = yOf P then (C.p + 1) / 2 else (C.p - 1) / 2
  if W = 0 then h + (if root (yOf P ^ 2) = yOf P then k.bad else 0)
  else if IsSquare W then k.bad else h

/-- Preimages that reach P through the Moebius map. -/
noncomputable def other (P : C.Point) : ℕ :=
  let W := k.eta / (k.x1 - xOf P)
  let s := rootPar W True
  if IsSquare W then k.bad
  else if root ((yOf P * s ^ 3) ^ 2) = yOf P * s ^ 3 then (C.p - 1) / 2 else (C.p + 1) / 2


section
variable {P : C.Point}

theorem direct_iff (W : C.F) : k.x0 + k.eta * W = xOf P ↔ W = (xOf P - k.x0) / k.eta := by
  rw [eq_div_iff k.eta_ne_zero]
  constructor <;> intro h <;> linear_combination h

theorem otherW_ne_zero (hP : P ≠ 0) : k.eta / (k.x1 - xOf P) ≠ 0 :=
  div_ne_zero k.eta_ne_zero (sub_ne_zero.2 (k.x_ne_x1 hP).symm)

theorem other_iff (hP : P ≠ 0) {W : C.F} (hW : W ≠ 0) :
    k.x1 - k.eta / W = xOf P ↔ W = k.eta / (k.x1 - xOf P) := by
  have h1 : k.x1 - xOf P ≠ 0 := sub_ne_zero.2 (k.x_ne_x1 hP).symm
  rw [eq_div_iff h1]
  constructor
  · intro h; rw [← h]; field_simp; ring
  · intro h; rw [← h]; field_simp; ring

theorem g_other (hP : P ≠ 0) {W : C.F} (hW : W = k.eta / (k.x1 - xOf P)) :
    g C (k.x0 + k.eta * W) = -W ^ 3 * yOf P ^ 2 := by
  have h0 : W ≠ 0 := hW ▸ k.otherW_ne_zero hP
  have m := k.moebius h0
  rw [(k.other_iff hP h0).2 hW, yOf_sq hP] at m
  linear_combination m

theorem key_good_even (hP : P ≠ 0) {s t : C.F} (hg : k.good s) (ho : ¬odd s) :
    k.mapCore (s, t) = P ↔
      -s ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P) := by
  have hA : IsSquare (g C (k.x0 + k.eta * -s ^ 2)) := by
    have : k.x0 + k.eta * -s ^ 2 = k.x0 - k.eta * s ^ 2 := by ring
    rw [this]; exact hg
  have h := k.mapCore_isAff s t
  simp only [hg, ho, hA, if_true, not_true, and_false, or_false, if_false, and_true] at h
  rw [eq_iff_coords h hP, ← k.direct_iff]
  refine and_congr_right fun e => ?_
  rw [e, yOf_sq hP, sign_eq (yOf_ne_zero hP)]

theorem key_good_odd (hP : P ≠ 0) {s t : C.F} (hg : k.good s) (ho : odd s) :
    k.mapCore (s, t) = P ↔
      -s ^ 2 = k.eta / (k.x1 - xOf P) ∧ (odd t ↔ root ((yOf P * s ^ 3) ^ 2) = yOf P * s ^ 3) := by
  have hA : IsSquare (g C (k.x0 + k.eta * -s ^ 2)) := by
    have : k.x0 + k.eta * -s ^ 2 = k.x0 - k.eta * s ^ 2 := by ring
    rw [this]; exact hg
  have h := k.mapCore_isAff s t
  simp only [hg, ho, hA, if_true, not_true, and_true, or_true] at h
  obtain ⟨hW, h⟩ := h
  have hs : s ≠ 0 := by rintro rfl; exact hW (by ring)
  rw [eq_iff_coords h hP, k.other_iff hP hW]
  refine and_congr_right fun e => ?_
  have e2 : g C (k.x0 + k.eta * -s ^ 2) = (yOf P * s ^ 3) ^ 2 := by rw [k.g_other hP e]; ring
  rw [e2, ← sign_eq_neg (mul_ne_zero (yOf_ne_zero hP) (pow_ne_zero _ hs)),
    div_eq_iff (mul_ne_zero hW hs)]
  constructor <;> intro h <;> rw [h] <;> ring

theorem key_bad (hP : P ≠ 0) {s t : C.F} (hg : ¬k.good s) :
    k.mapCore (s, t) = P ↔
      (t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P)) ∨
      (t ^ 2 = k.eta / (k.x1 - xOf P) ∧ root (-(yOf P * t ^ 3) ^ 2) = yOf P * t ^ 3) := by
  have h := k.mapCore_isAff s t
  by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
  · simp only [hg, hA, if_false, not_true, false_and, or_false, and_true] at h
    have n2 : ¬t ^ 2 = k.eta / (k.x1 - xOf P) := fun e => by
      have ht : t ≠ 0 := by rintro rfl; exact k.otherW_ne_zero hP (by rw [← e]; ring)
      have e2 : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [k.g_other hP e]; ring
      rw [e2, isSquare_neg_iff (pow_ne_zero _ (mul_ne_zero (yOf_ne_zero hP) (pow_ne_zero _ ht)))] at hA
      exact hA ⟨_, sq _⟩
    rw [eq_iff_coords h hP, ← k.direct_iff, or_iff_left fun h => n2 h.1]
    refine and_congr_right fun e => ?_
    rw [e, yOf_sq hP, sign_eq (yOf_ne_zero hP)]
  · simp only [hg, hA, if_false, not_false_eq_true, true_or, if_true, and_false] at h
    obtain ⟨hW, h⟩ := h
    have ht : t ≠ 0 := by rintro rfl; exact hW (by ring)
    have n1 : ¬t ^ 2 = (xOf P - k.x0) / k.eta := fun e => by
      rw [(k.direct_iff _).2 e, yOf_sq hP] at hA
      exact hA ⟨_, sq _⟩
    rw [eq_iff_coords h hP, k.other_iff hP hW, or_iff_right fun h => n1 h.1]
    refine and_congr_right fun e => ?_
    have e2 : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [k.g_other hP e]; ring
    rw [e2, div_eq_iff (mul_ne_zero hW ht)]
    constructor <;> intro h <;> rw [h] <;> ring

theorem bad_disjoint (hP : P ≠ 0) {t : C.F} (e1 : t ^ 2 = (xOf P - k.x0) / k.eta)
    (e : t ^ 2 = k.eta / (k.x1 - xOf P)) : False := by
  have ht : t ≠ 0 := by rintro rfl; exact k.otherW_ne_zero hP (by rw [← e]; ring)
  have e2 : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [k.g_other hP e]; ring
  have hA : IsSquare (g C (k.x0 + k.eta * t ^ 2)) := by
    rw [(k.direct_iff _).2 e1, yOf_sq hP]; exact ⟨_, sq _⟩
  rw [e2, isSquare_neg_iff (pow_ne_zero _ (mul_ne_zero (yOf_ne_zero hP) (pow_ne_zero _ ht)))] at hA
  exact hA ⟨_, sq _⟩

theorem good_of_direct (hP : P ≠ 0) {s : C.F} (e : -s ^ 2 = (xOf P - k.x0) / k.eta) : k.good s := by
  have : k.x0 - k.eta * s ^ 2 = xOf P := by rw [← (k.direct_iff _).2 e]; ring
  unfold good; rw [this, yOf_sq hP]; exact ⟨_, sq _⟩

theorem good_of_other (hP : P ≠ 0) {s : C.F} (e : -s ^ 2 = k.eta / (k.x1 - xOf P)) : k.good s := by
  have : k.x0 - k.eta * s ^ 2 = k.x0 + k.eta * -s ^ 2 := by ring
  unfold good; rw [this, k.g_other hP e]; exact ⟨yOf P * s ^ 3, by ring⟩

theorem eq_rootPar {W s : C.F} (hW : W ≠ 0) (e : -s ^ 2 = W) (ho : odd s) : s = rootPar W True := by
  have hs : s ≠ 0 := by rintro rfl; exact hW (by rw [← e]; ring)
  have hn : ¬IsSquare W := by
    rw [← e, isSquare_neg_iff (pow_ne_zero _ hs), not_not]; exact ⟨_, sq _⟩
  have h1 := rootPar_sq (a := W) True
  rw [if_neg hn] at h1
  have h2 : odd (rootPar W True) := (odd_rootPar hW True).2 trivial
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show rootPar W True ^ 2 = s ^ 2 by rw [h1, ← e]; ring) with h | h
  · exact h.symm
  · rw [h] at h2; exact absurd ho ((odd_neg_iff hs).1 h2)

theorem indicator (hP : P ≠ 0) (s t : C.F) {d : Decidable (k.mapCore (s, t) = P)} :
    (if k.mapCore (s, t) = P then 1 else 0 : ℕ) =
      (if s ^ 2 = -((xOf P - k.x0) / k.eta) ∧ ¬odd s then 1 else 0) *
          (if (odd t ↔ root (yOf P ^ 2) ≠ yOf P) then 1 else 0) +
        (if ¬k.good s then 1 else 0) *
          (if t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P) then 1 else 0) +
      ((if s ^ 2 = -(k.eta / (k.x1 - xOf P)) ∧ odd s then 1 else 0) *
          (if (odd t ↔ root ((yOf P * rootPar (k.eta / (k.x1 - xOf P)) True ^ 3) ^ 2)
            = yOf P * rootPar (k.eta / (k.x1 - xOf P)) True ^ 3) then 1 else 0) +
        (if ¬k.good s then 1 else 0) *
          (if t ^ 2 = k.eta / (k.x1 - xOf P) ∧ root (-(yOf P * t ^ 3) ^ 2) = yOf P * t ^ 3
            then 1 else 0)) := by
  have hn : ∀ a : C.F, (s ^ 2 = -a) = (-s ^ 2 = a) := fun a => propext neg_eq_iff_eq_neg.symm
  simp only [hn]
  by_cases hg : k.good s
  · by_cases ho : odd s
    · rw [if_congr (k.key_good_odd hP hg ho) rfl rfl]
      by_cases e : -s ^ 2 = k.eta / (k.x1 - xOf P)
      · rw [← eq_rootPar (k.otherW_ne_zero hP) e ho]
        simp only [hg, ho, e, not_true, and_false, if_false, zero_mul, and_true, true_and, if_true,
          one_mul, zero_add, add_zero]
      · simp only [hg, ho, e, not_true, and_false, if_false, zero_mul, false_and, add_zero]
    · rw [if_congr (k.key_good_even hP hg ho) rfl rfl]
      by_cases e : -s ^ 2 = (xOf P - k.x0) / k.eta
      · simp only [hg, ho, e, not_true, not_false_eq_true, and_false, if_false, zero_mul, and_true,
          true_and, if_true, one_mul, add_zero]
      · simp only [hg, ho, e, not_true, and_false, if_false, zero_mul, false_and, add_zero]
  · rw [if_congr (k.key_bad hP hg) rfl rfl]
    have n1 : ¬-s ^ 2 = (xOf P - k.x0) / k.eta := fun e => hg (k.good_of_direct hP e)
    have n2 : ¬-s ^ 2 = k.eta / (k.x1 - xOf P) := fun e => hg (k.good_of_other hP e)
    simp only [hg, n1, n2, false_and, if_false, zero_mul, not_false_eq_true, if_true, one_mul, zero_add]
    by_cases a : t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P)
    · rw [if_pos (Or.inl a), if_pos a, if_neg fun b => k.bad_disjoint hP a.1 b.1]
    · rw [if_neg a, zero_add]; exact if_congr (or_iff_right a) rfl rfl

end

/-- The exact number of preimages of every finite point. -/
theorem fibre_mapCore {P : C.Point} (h : P ≠ 0) : fibre k.mapCore P = k.direct P + k.other P := by
  have hY := yOf_ne_zero h
  have hW' := k.otherW_ne_zero h
  unfold fibre
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [k.indicator h, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.card_filter]
  congr 1
  · unfold direct
    generalize (xOf P - k.x0) / k.eta = W
    by_cases hW : W = 0
    · subst hW
      have c1 : #{s : C.F | s ^ 2 = -0 ∧ ¬odd s} = 1 := by
        rw [Finset.card_eq_one]; refine ⟨0, ?_⟩; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, neg_zero,
          pow_eq_zero_iff (two_ne_zero)]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ not_odd_zero⟩⟩
      have c2 : #{t : C.F | t ^ 2 = 0 ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P)}
          = if root (yOf P ^ 2) = yOf P then 1 else 0 := by
        split_ifs with e
        · rw [Finset.card_eq_one]; refine ⟨0, ?_⟩; ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            pow_eq_zero_iff (two_ne_zero)]
          exact ⟨fun h => h.1, fun h => ⟨h, by simp [h, e, not_odd_zero]⟩⟩
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro t - ⟨h1, h2⟩
          rw [pow_eq_zero_iff two_ne_zero] at h1
          exact not_odd_zero (h1 ▸ h2.2 e)
      rw [c1, c2, card_parity (d' := inferInstance)]
      by_cases e : root (yOf P ^ 2) = yOf P <;> simp [e, bad]
    · rw [card_sqrt_filter (neg_ne_zero.2 hW) (fun s => ¬odd s),
        card_sqrt_filter hW (fun i => odd i ↔ root (yOf P ^ 2) ≠ yOf P), card_parity (d' := inferInstance)]
      · by_cases e : root (yOf P ^ 2) = yOf P <;> by_cases q : IsSquare W <;> 
          simp [e, q, hW, bad, isSquare_neg_iff hW]
      · intro r hr
        have : r ≠ 0 := by rintro rfl; exact hW (by rw [← hr]; ring)
        rw [odd_neg_iff this]; tauto
      · intro r hr
        have : r ≠ 0 := by rintro rfl; exact hW (by linear_combination hr)
        rw [odd_neg_iff this]
  · unfold other
    generalize k.eta / (k.x1 - xOf P) = W at hW' ⊢
    rw [card_sqrt_filter (neg_ne_zero.2 hW') odd,
      card_sqrt_filter hW' (fun i => root (-(yOf P * i ^ 3) ^ 2) = yOf P * i ^ 3),
      card_parity (d' := inferInstance)]
    · by_cases q : IsSquare W <;> simp [q, bad, isSquare_neg_iff hW']
    · intro r hr
      have hr0 : r ≠ 0 := by rintro rfl; exact hW' (by rw [← hr]; ring)
      have hc : yOf P * r ^ 3 ≠ 0 := mul_ne_zero hY (pow_ne_zero _ hr0)
      have e1 : yOf P * (-r) ^ 3 = -(yOf P * r ^ 3) := by ring
      have hn : ¬IsSquare (-(yOf P * r ^ 3) ^ 2) := by
        rw [isSquare_neg_iff (pow_ne_zero _ hc), not_not]; exact ⟨_, sq _⟩
      have h2 := root_sq_of_not hn
      rw [neg_neg] at h2
      have h3 := ne_neg_self' hc
      rw [e1, neg_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e <;> rw [e] <;> simp [h3, h3.symm]
    · intro r hr
      have : r ≠ 0 := by rintro rfl; exact hW' (by linear_combination hr)
      exact odd_neg_iff this

theorem fibre_mapCore_zero : fibre k.mapCore 0 = 0 := by
  unfold fibre
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨s, t⟩ -
  exact k.mapCore_ne_zero s t

theorem bad_lt : k.bad < C.p := by
  rw [← card_F]
  refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨0, mem_univ _, not_not.2 ?_⟩)
  unfold good
  rw [zero_pow two_ne_zero, mul_zero, sub_zero, k.g_x0]
  exact k.isSquare_eta_cube

include k in
/-- The count bounds the trace: |τ| ≤ (p - 1) / 2. -/
theorem two_mul_abs_trace_lt : 2 * |trace C| < C.p := by
  have := k.bad_eq; have := k.bad_lt
  rcases abs_cases (trace C) with h | h <;> omega

theorem other_bounds (P : C.Point) :
    C.p - 1 + 2 * min (trace C) 0 ≤ 2 * k.other P ∧ 2 * (k.other P : ℤ) ≤ C.p - 1 + 2 * max (trace C) 1 := by
  have := k.bad_eq; have := C.p_mod_four
  simp only [other]; split_ifs <;> omega

theorem direct_bounds (P : C.Point) :
    C.p - 1 + 2 * min (trace C) 0 ≤ 2 * k.direct P ∧
      2 * (k.direct P : ℤ) ≤ C.p - 1 + 2 * max (trace C) 1 + (C.p + 1) ∧
      (¬k.IsP0 P → 2 * (k.direct P : ℤ) ≤ C.p - 1 + 2 * max (trace C) 1) := by
  have := k.bad_eq; have := C.p_mod_four
  have hx : (xOf P - k.x0) / k.eta = 0 → xOf P = k.x0 := fun h =>
    sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right k.eta_ne_zero)
  simp only [direct]
  split_ifs with h h' <;> refine ⟨by omega, by omega, fun e => ?_⟩ <;>
    first | omega | exact absurd ⟨hx h, h'⟩ e

/-- At least p - 1 preimages if τ > 0, at least p - 1 + 2τ if τ < 0. -/
theorem fibre_mapCore_ge {P : C.Point} (h : P ≠ 0) : C.p - 1 + 2 * min (trace C) 0 ≤ fibre k.mapCore P := by
  have := k.other_bounds P; have := k.direct_bounds P
  rw [k.fibre_mapCore h]; omega

/-- Except at P0, at most p - 1 + 2τ preimages if τ > 0, at most p + 1 if τ < 0. -/
theorem fibre_mapCore_le_of_not_isP0 {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    (fibre k.mapCore P : ℤ) ≤ C.p - 1 + 2 * max (trace C) 1 := by
  have := k.other_bounds P; have := (k.direct_bounds P).2.2 hB
  rw [k.fibre_mapCore h]; omega

/-- At P0, at most (p + 1) / 2 more. -/
theorem fibre_mapCore_le {P : C.Point} (h : P ≠ 0) :
    2 * (fibre k.mapCore P : ℤ) ≤ 2 * (C.p - 1 + 2 * max (trace C) 1) + (C.p + 1) := by
  have := k.other_bounds P; have := k.direct_bounds P
  rw [k.fibre_mapCore h]; omega

/-- The map is onto the finite points. A point without preimage has W and W' = 1 / (1 - W) both square and
needs every s good; but -s^2 = 1 / (1 - W') is then not good. -/
theorem mapCore_surj {P : C.Point} (h : P ≠ 0) : ∃ st, k.mapCore st = P := by
  have := C.three_lt_p
  suffices 0 < fibre k.mapCore P by
    obtain ⟨st, hst⟩ := Finset.card_pos.1 this
    exact ⟨st, by simpa using hst⟩
  by_contra hf
  rw [k.fibre_mapCore h] at hf
  have hW' := k.otherW_ne_zero h
  have hg := k.g_other h rfl
  have he := k.eta_ne_zero
  have hd := sub_ne_zero.2 (k.x_ne_x1 h).symm
  simp only [direct, other] at hf
  obtain ⟨hW, ⟨a, ha⟩, ⟨c, hc⟩, hb⟩ : (xOf P - k.x0) / k.eta ≠ 0 ∧ IsSquare ((xOf P - k.x0) / k.eta) ∧
      IsSquare (k.eta / (k.x1 - xOf P)) ∧ k.bad = 0 := by
    split_ifs at hf with h1 h2 h3 h4 <;> first | omega | exact ⟨‹_›, ‹_›, ‹_›, by omega⟩
  have ha0 : a ≠ 0 := fun e => hW (by rw [ha, e, mul_zero])
  have hc0 : c ≠ 0 := fun e => hW' (by rw [hc, e, mul_zero])
  have hac : (1 - a * a) * (c * c) = 1 := by
    rw [← ha, ← hc, x1] at *; field_simp; ring
  obtain ⟨r, hr⟩ : k.good (a * c)⁻¹ :=
    not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hb) (mem_univ _))
  have m := k.moebius (W := -(a * c)⁻¹ ^ 2) (by simp [ha0, hc0])
  have e : k.x1 - k.eta / -(a * c)⁻¹ ^ 2 = k.x0 + k.eta * (c * c) := by
    rw [x1]; field_simp; linear_combination -k.eta * hac
  rw [hc] at hg
  rw [e, hg, mul_neg, ← sub_eq_add_neg, hr] at m
  have hy := yOf_ne_zero h
  refine neg_one_not_isSquare (C := C) ⟨r * a ^ 3 / yOf P, ?_⟩
  field_simp at m ⊢
  linear_combination -m

theorem trace_cast : (trace C : ℝ) = C.p + 1 - C.n := by unfold trace; push_cast; rfl

/-- The average number of preimages. -/
theorem mean_eq : (C.p : ℝ) ^ 2 / C.n = C.p - 1 + trace C + (trace C - 1) ^ 2 / C.n := by
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  rw [trace_cast]; field_simp; ring

theorem sub_le_fibre {P : C.Point} (h : P ≠ 0) :
    (C.p : ℝ) - 1 + trace C - (|(trace C : ℝ) - 1| + 1) ≤ fibre k.mapCore P := by
  have : C.p - 1 + trace C - (|trace C - 1| + 1) ≤ fibre k.mapCore P := by
    have := k.fibre_mapCore_ge h
    rcases abs_cases (trace C - 1) with e | e <;> omega
  exact_mod_cast this

/-- Pointwise: except at O and P0, the number of preimages is within |τ - 1| + 1 + (τ - 1)^2 / n of the
average p^2 / n. -/
theorem abs_fibre_sub_le {P : C.Point} (h : P ≠ 0) (hB : ¬k.IsP0 P) :
    |(fibre k.mapCore P : ℝ) - C.p ^ 2 / C.n| ≤ |(trace C : ℝ) - 1| + 1 + (trace C - 1) ^ 2 / C.n := by
  have h1 := k.sub_le_fibre h
  have h2 : (fibre k.mapCore P : ℝ) ≤ C.p - 1 + trace C + (|(trace C : ℝ) - 1| + 1) := by
    have : (fibre k.mapCore P : ℤ) ≤ C.p - 1 + trace C + (|trace C - 1| + 1) := by
      have := k.fibre_mapCore_le_of_not_isP0 h hB
      rcases abs_cases (trace C - 1) with e | e <;> omega
    exact_mod_cast this
  have : 0 ≤ ((trace C : ℝ) - 1) ^ 2 / C.n := by positivity
  rw [mean_eq, abs_le]; constructor <;> linarith

theorem card_isP0 : #{P : C.Point | P ≠ 0 ∧ k.IsP0 P} ≤ 1 := by
  refine Finset.card_le_one.2 fun P hP Q hQ => ?_
  simp only [mem_filter, mem_univ, true_and] at hP hQ
  rw [eq_iff_coords (isAff_xOf_yOf hP.1) hQ.1, ← hP.2.2, ← hQ.2.2, ← yOf_sq hP.1, ← yOf_sq hQ.1,
    hP.2.1, hQ.2.1]
  exact ⟨rfl, rfl⟩

theorem card_above_x0 : #{P : C.Point | P ≠ 0 ∧ xOf P = k.x0} ≤ 2 := by
  by_cases h : ∃ Q : C.Point, Q ≠ 0 ∧ xOf Q = k.x0
  · obtain ⟨Q, hQ, hx⟩ := h
    refine (Finset.card_le_card (t := {Q, -Q}) fun P hP => ?_).trans Finset.card_le_two
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hP).2
    simpa using ((isAff_xOf_yOf h1).x_eq_iff (isAff_xOf_yOf hQ)).1 (h2.trans hx.symm)
  · rw [Finset.filter_eq_empty_iff.2 fun P _ hP => h ⟨P, hP⟩]; simp

include k in
theorem n_mul_le : (C.n : ℝ) * ((|(trace C : ℝ) - 1| + 1 + (trace C - 1) ^ 2 / C.n) / C.p ^ 2)
    ≤ |(trace C : ℝ)| / C.p + 2 * (trace C / C.p) ^ 2 + 5 / C.p := by
  have hp : (3 : ℝ) < C.p := by exact_mod_cast C.three_lt_p
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have hT : 2 * |(trace C : ℝ)| + 1 ≤ C.p := by exact_mod_cast k.two_mul_abs_trace_lt
  have hn' : (C.n : ℝ) = C.p + 1 - trace C := by rw [trace_cast]; ring
  have e1 : (C.n : ℝ) * ((|(trace C : ℝ) - 1| + 1 + (trace C - 1) ^ 2 / C.n) / C.p ^ 2)
      = (C.n * (|(trace C : ℝ) - 1| + 1) + (trace C - 1) ^ 2) / C.p ^ 2 := by
    field_simp
  have e2 : |(trace C : ℝ)| / C.p + 2 * (trace C / C.p) ^ 2 + 5 / C.p
      = (C.p * |(trace C : ℝ)| + 2 * trace C ^ 2 + 5 * C.p) / C.p ^ 2 := by
    field_simp
  rw [e1, e2, hn']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases abs_cases (trace C : ℝ) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases abs_cases ((trace C : ℝ) - 1) with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rw [e] at hT ⊢ <;> rw [e'] <;> nlinarith

/-- The distance from uniform is at most |τ| / (2p) + (τ / p)^2 + 4 / p. -/
theorem tv_mapCore_le : tv k.mapCore ≤ |(trace C : ℝ)| / (2 * C.p) + (trace C / C.p) ^ 2 + 4 / C.p := by
  have hp : (3 : ℝ) < C.p := by exact_mod_cast C.three_lt_p
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have hT : 2 * |(trace C : ℝ)| + 1 ≤ C.p := by exact_mod_cast k.two_mul_abs_trace_lt
  set M : ℝ := |(trace C : ℝ) - 1| + 1 + (trace C - 1) ^ 2 / C.n with hM
  have hb : ∀ P : C.Point,
      |(fibre k.mapCore P : ℝ) / ((C.p * C.p : ℕ) : ℝ) - 1 / (C.n : ℝ)| ≤ M / C.p ^ 2 +
        ((if P = 0 then 1 / (C.n : ℝ) else 0) +
          if P ≠ 0 ∧ k.IsP0 P then ((C.p : ℝ) + 1) / 2 / C.p ^ 2 else 0) := by
    intro P
    have hM0 : 0 ≤ M := by positivity
    have e : (fibre k.mapCore P : ℝ) / ((C.p * C.p : ℕ) : ℝ) - 1 / (C.n : ℝ)
        = (fibre k.mapCore P - C.p ^ 2 / C.n) / C.p ^ 2 := by push_cast; field_simp
    by_cases h : P = 0
    · subst h
      have : 0 ≤ M / (C.p : ℝ) ^ 2 := by positivity
      simp only [fibre_mapCore_zero, Nat.cast_zero, zero_div, zero_sub, abs_neg, if_true, ne_eq,
        not_true, false_and, if_false, add_zero]
      rw [abs_of_nonneg (by positivity)]; linarith
    · rw [e, abs_div, abs_of_pos (a := (C.p : ℝ) ^ 2) (by positivity), if_neg h, zero_add]
      by_cases hx : k.IsP0 P
      · rw [if_pos ⟨h, hx⟩, ← add_div]
        gcongr
        have h1 := k.sub_le_fibre h
        have h2 : 2 * (fibre k.mapCore P : ℝ)
            ≤ 2 * (C.p - 1 + trace C + (|(trace C : ℝ) - 1| + 1)) + (C.p + 1) := by
          have : 2 * (fibre k.mapCore P : ℤ) ≤ 2 * (C.p - 1 + trace C + (|trace C - 1| + 1)) + (C.p + 1) := by
            have := k.fibre_mapCore_le h
            rcases abs_cases (trace C - 1) with e | e <;> omega
          exact_mod_cast this
        have : 0 ≤ ((trace C : ℝ) - 1) ^ 2 / C.n := by positivity
        rw [mean_eq, abs_le]; constructor <;> linarith
      · rw [if_neg fun h => hx h.2, add_zero]
        gcongr
        exact k.abs_fibre_sub_le h hx
  unfold tv
  rw [Fintype.card_prod, card_F, card_point]
  have hs := Finset.sum_le_sum fun P (_ : P ∈ (univ : Finset C.Point)) => hb P
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_point,
    Finset.sum_ite_eq', if_pos (mem_univ _), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have hc : (#{P : C.Point | P ≠ 0 ∧ k.IsP0 P} : ℝ) ≤ 1 := by exact_mod_cast k.card_isP0
  have a1 : (#{P : C.Point | P ≠ 0 ∧ k.IsP0 P} : ℝ) * (((C.p : ℝ) + 1) / 2 / C.p ^ 2) ≤ 1 / C.p := by
    calc _ ≤ 1 * (((C.p : ℝ) + 1) / 2 / C.p ^ 2) := by gcongr
      _ ≤ 1 / C.p := by rw [one_mul, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hn' : (C.n : ℝ) = C.p + 1 - trace C := by rw [trace_cast]; ring
  have a2 : (C.n : ℝ) * (M / C.p ^ 2) ≤ _ := k.n_mul_le
  have a3 : 1 / (C.n : ℝ) ≤ 2 / C.p := by
    rw [div_le_div_iff₀ hn (by positivity)]; linarith [le_abs_self (trace C : ℝ)]
  have e3 : |(trace C : ℝ)| / (2 * C.p) + (trace C / C.p) ^ 2 + 4 / C.p
      = 1 / 2 * (|(trace C : ℝ)| / C.p + 2 * (trace C / C.p) ^ 2 + 5 / C.p + (2 / C.p + 1 / C.p)) := by ring
  rw [e3]; linarith
end Consts

end HashToGroup.Proof
