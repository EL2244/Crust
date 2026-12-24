import Proof.Derive.Count
import Proof.Bytes
import Proof.FourthRoot.CharBound
import Proof.Weil.Main

/-! # Sums of two maps

The sum of two independent points is close to uniform if the character sums of one summand are small
and the other has few collisions. The total branch has small character sums by Weil's bound. -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

section General
variable {α β Γ : Type*} [Fintype α] [Fintype β] [Fintype Γ]

/-- The number of pairs (a, a') with f a = f a'. -/
noncomputable def collisions {δ : Type*} (f : α → δ) : ℕ := #{c : α × α | f c.1 = f c.2}

theorem fibre_eq_card [DecidableEq Γ] (f : α → Γ) (y : Γ) : fibre f y = #{a | f a = y} := by
  unfold fibre; congr

theorem sum_comp_eq {R : Type*} [Semiring R] (f : α → Γ) (w : Γ → R) :
    ∑ a, w (f a) = ∑ y, (fibre f y : R) * w y := by
  rw [← sum_fiberwise (s := univ) (g := f)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl (g := fun _ => w y) fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul]
  rfl

theorem collisions_eq_sum (f : α → Γ) : collisions f = ∑ a, fibre f (f a) := by
  unfold collisions fibre
  rw [card_filter, Fintype.sum_prod_type_right]
  exact sum_congr rfl fun a _ => by rw [card_filter]

theorem collisions_eq (f : α → Γ) : collisions f = ∑ y, fibre f y ^ 2 := by
  rw [collisions_eq_sum, sum_comp_eq f (fibre f)]
  exact sum_congr rfl fun y _ => (sq _).symm

theorem collisions_le {f : α → Γ} {m : ℕ} (h : ∀ y, fibre f y ≤ m) :
    collisions f ≤ m * Fintype.card α := by
  rw [collisions_eq_sum, mul_comm, ← smul_eq_mul, ← card_univ]
  exact sum_le_card_nsmul _ _ _ fun a _ => h _

/-- The same if the inputs in a set X are not counted in the fibres. -/
theorem collisions_le_of_exception {δ : Type*} {f : α → δ} {m : ℕ} (X : Finset α)
    (h : ∀ y (S : Finset α), (∀ a ∈ S, a ∉ X ∧ f a = y) → #S ≤ m) :
    collisions f ≤ m * Fintype.card α + #X * (m + #X) := by
  have split (y : δ) : #{a | f a = y} ≤ m + #{a ∈ X | f a = y} := by
    rw [← card_filter_add_card_filter_not (s := ({a | f a = y} : Finset α)) (· ∉ X), filter_filter, filter_filter]
    exact add_le_add (h y _ fun a ha => (mem_filter.1 ha).2.symm) (le_of_eq (by congr 1; ext a; simp [and_comm]))
  have e : collisions f = ∑ a, #{a' | f a' = f a} := by
    unfold collisions
    rw [card_filter, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun a _ => by rw [card_filter]
  rw [e]
  refine (sum_le_sum fun a _ => split (f a)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_comm]
  refine Nat.add_le_add_left ?_ _
  simp only [card_filter]
  rw [sum_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => ?_
  rw [← card_filter]
  simp only [eq_comm (a := f x)]
  exact (split _).trans (Nat.add_le_add_left (card_filter_le _ _) _)

theorem sum_fibre_cast (f : α → Γ) : ∑ y, (fibre f y : ℝ) = Fintype.card α := by
  simpa using (sum_comp_eq (R := ℝ) f fun _ => 1).symm

/-- If parts c i of the fibres of f are nearly flat and cover most inputs, f is nearly uniform. -/
theorem tv_le_of_parts {ι : Type*} [Fintype ι] [Nonempty α] [Nonempty Γ] (f : α → Γ) (c : ι → Γ → ℝ)
    (hc : ∀ y, ∑ i, c i y ≤ fibre f y) :
    tv f ≤ (∑ i, ∑ y, |c i y - (∑ z, c i z) / Fintype.card Γ|) / (2 * Fintype.card α)
      + (1 - (∑ i, ∑ z, c i z) / Fintype.card α) := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ i, ∑ z, c i z := ⟨_, rfl⟩
  have hM' : ∑ y, ∑ i, c i y = M := by rw [hM, sum_comm]
  have hle : M ≤ Fintype.card α := by
    rw [← hM', ← sum_fibre_cast f]; exact sum_le_sum fun y _ => hc y
  have pt (y : Γ) : |(fibre f y : ℝ) / Fintype.card α - 1 / Fintype.card Γ|
      ≤ (∑ i, |c i y - (∑ z, c i z) / Fintype.card Γ| + (fibre f y - ∑ i, c i y)
        + (Fintype.card α - M) / Fintype.card Γ) / Fintype.card α := by
    have e : (fibre f y : ℝ) / Fintype.card α - 1 / Fintype.card Γ
        = (∑ i, (c i y - (∑ z, c i z) / Fintype.card Γ) + (fibre f y - ∑ i, c i y)
          - (Fintype.card α - M) / Fintype.card Γ) / Fintype.card α := by
      rw [sum_sub_distrib, ← sum_div, ← hM]; field_simp; ring
    rw [e, abs_div, abs_of_pos hα]
    gcongr
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) ?_)) ?_)
    · exact (abs_of_nonneg (sub_nonneg.2 (hc y))).le
    · exact (abs_of_nonneg (div_nonneg (sub_nonneg.2 hle) hΓ.le)).le
  have := sum_le_sum fun y (_ : y ∈ univ) => pt y
  rw [← sum_div, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_fibre_cast, hM', sum_comm, sum_const,
    card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hΓ.ne'] at this
  rw [tv, ← hM]
  refine (mul_le_mul_of_nonneg_left this (by norm_num)).trans (le_of_eq ?_)
  generalize ∑ i, ∑ y, |c i y - (∑ z, c i z) / Fintype.card Γ| = S
  field_simp; ring

variable [AddCommGroup Γ]

/-- Small character sums of f and few collisions of h make the fibres of f + h nearly flat. -/
theorem sum_abs_fibre_add_le (f : α → Γ) (h : β → Γ) {σ : ℝ}
    (hσ : ∀ ψ : AddChar Γ ℂ, ψ ≠ 1 → ‖∑ a, ψ (f a)‖ ≤ σ) :
    ∑ x, |(fibre (fun c : α × β => f c.1 + h c.2) x : ℝ) - Fintype.card α * Fintype.card β / Fintype.card Γ|
      ≤ σ * √(Fintype.card Γ * collisions h - Fintype.card β ^ 2) := by
  have conv (x : Γ) : (fibre (fun c : α × β => f c.1 + h c.2) x : ℝ)
      = ∑ y, (fibre f y : ℝ) * fibre h (x - y) := by
    rw [← sum_comp_eq f fun y => (fibre h (x - y) : ℝ)]
    unfold fibre
    rw [card_filter, Fintype.sum_prod_type]
    push_cast
    refine sum_congr rfl fun a _ => ?_
    rw [card_filter]
    push_cast
    exact sum_congr rfl fun b _ => if_congr eq_sub_iff_add_eq'.symm rfl rfl
  have key := conv_l1_le (fun y => (fibre f y : ℝ)) (fun y => (fibre h y : ℝ)) σ fun ψ hψ => by
    have := hσ ψ hψ
    rw [sum_comp_eq f fun y => ψ y] at this
    simpa using this
  have sc : ∑ y, (fibre h y : ℝ) ^ 2 = collisions h := by exact_mod_cast (collisions_eq h).symm
  simpa only [sum_fibre_cast, sc, ← conv] using key

/-- The same as a distance from uniform. -/
theorem tv_add_le [Nonempty α] [Nonempty β] (f : α → Γ) (h : β → Γ) {σ : ℝ}
    (hσ : ∀ ψ : AddChar Γ ℂ, ψ ≠ 1 → ‖∑ a, ψ (f a)‖ ≤ σ) :
    tv (fun c : α × β => f c.1 + h c.2)
      ≤ σ * √(Fintype.card Γ * collisions h - Fintype.card β ^ 2)
        / (2 * Fintype.card α * Fintype.card β) := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have key := sum_abs_fibre_add_le f h hσ
  unfold tv
  have e (x : Γ) : |(fibre (fun c : α × β => f c.1 + h c.2) x : ℝ) / Fintype.card (α × β) - 1 / Fintype.card Γ|
      = |(fibre (fun c : α × β => f c.1 + h c.2) x : ℝ) - Fintype.card α * Fintype.card β / Fintype.card Γ|
        / (Fintype.card α * Fintype.card β) := by
    rw [← abs_of_pos (mul_pos hα hβ), ← abs_div, abs_of_pos (mul_pos hα hβ), Fintype.card_prod]
    congr 1; push_cast; field_simp
  simp only [e, ← sum_div]
  calc _ ≤ 1 / 2 * (σ * √(Fintype.card Γ * collisions h - Fintype.card β ^ 2)
        / (Fintype.card α * Fintype.card β)) := by gcongr
    _ = _ := by field_simp

end General

variable {C : Curve}

namespace Consts
variable (k : Consts C)

/-- The two ways in which the total branch reaches a point. -/
theorem mapTotal_eq_iff {P : C.Point} (hP : P ≠ 0) (t : C.F) :
    k.mapTotal t = P ↔
      (t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P)) ∨
      (t ^ 2 = k.eta / (k.x1 - xOf P) ∧ root (-(yOf P * t ^ 3) ^ 2) = yOf P * t ^ 3) := by
  by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
  · have h := k.mapTotal_sq t hA
    have n2 : ¬t ^ 2 = k.eta / (k.x1 - xOf P) := fun e => by
      have ht : t ≠ 0 := by rintro rfl; exact k.otherW_ne_zero hP (by rw [← e]; ring)
      have e2 : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [k.g_other hP e]; ring
      rw [e2, isSquare_neg_iff (pow_ne_zero _ (mul_ne_zero (yOf_ne_zero hP) (pow_ne_zero _ ht)))] at hA
      exact hA ⟨_, sq _⟩
    rw [eq_iff_coords h hP, ← k.direct_iff, or_iff_left fun h => n2 h.1]
    refine and_congr_right fun e => ?_
    rw [e, yOf_sq hP, sign_eq (yOf_ne_zero hP)]
  · have h := k.mapTotal_nsq t hA
    have ht := k.ne_zero_of_not_isSquare t hA
    have hW := pow_ne_zero 2 ht
    have n1 : ¬t ^ 2 = (xOf P - k.x0) / k.eta := fun e => by
      rw [(k.direct_iff _).2 e, yOf_sq hP] at hA
      exact hA ⟨_, sq _⟩
    rw [eq_iff_coords h hP, k.other_iff hP hW, or_iff_right fun h => n1 h.1]
    refine and_congr_right fun e => ?_
    have e2 : g C (k.x0 + k.eta * t ^ 2) = -(yOf P * t ^ 3) ^ 2 := by rw [k.g_other hP e]; ring
    rw [e2, div_eq_iff (mul_ne_zero hW ht)]
    constructor <;> intro h <;> rw [h] <;> ring

theorem mapTotal_ne_zero (t : C.F) : k.mapTotal t ≠ 0 := by
  by_cases hA : IsSquare (g C (k.x0 + k.eta * t ^ 2))
  exacts [(k.mapTotal_sq t hA).ne_zero, (k.mapTotal_nsq t hA).ne_zero]

theorem fibre_mapTotal_zero : fibre k.mapTotal 0 = 0 := by
  unfold fibre
  simp only [card_eq_zero, filter_eq_empty_iff]
  exact fun t _ => k.mapTotal_ne_zero t

theorem card_direct_root {P : C.Point} (hP : P ≠ 0) (hx : xOf P ≠ k.x0) :
    #{t : C.F | t ^ 2 = (xOf P - k.x0) / k.eta ∧ (odd t ↔ root (yOf P ^ 2) ≠ yOf P)}
      = if IsSquare ((xOf P - k.x0) / k.eta) then 1 else 0 := by
  have hW := div_ne_zero (sub_ne_zero.2 hx) k.eta_ne_zero
  refine card_sqrt_filter hW (fun i => odd i ↔ root (yOf P ^ 2) ≠ yOf P) fun r hr => ?_
  have : r ≠ 0 := by rintro rfl; exact hW (by rw [← hr]; ring)
  rw [odd_neg_iff this]; tauto

theorem card_other_root {P : C.Point} (hP : P ≠ 0) :
    #{t : C.F | t ^ 2 = k.eta / (k.x1 - xOf P) ∧ root (-(yOf P * t ^ 3) ^ 2) = yOf P * t ^ 3}
      = if IsSquare (k.eta / (k.x1 - xOf P)) then 1 else 0 := by
  have hW := k.otherW_ne_zero hP
  refine card_sqrt_filter hW (fun i => root (-(yOf P * i ^ 3) ^ 2) = yOf P * i ^ 3) fun r hr => ?_
  have hr0 : r ≠ 0 := by rintro rfl; exact hW (by rw [← hr]; ring)
  have hc : yOf P * r ^ 3 ≠ 0 := mul_ne_zero (yOf_ne_zero hP) (pow_ne_zero _ hr0)
  have e1 : yOf P * (-r) ^ 3 = -(yOf P * r ^ 3) := by ring
  have hn : ¬IsSquare (-(yOf P * r ^ 3) ^ 2) := by
    rw [isSquare_neg_iff (pow_ne_zero _ hc), not_not]; exact ⟨_, sq _⟩
  have h2 := root_sq_of_not hn
  rw [neg_neg] at h2
  have h3 := ne_neg_self' hc
  rw [e1, neg_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e <;> rw [e] <;> simp [h3, h3.symm]

/-- The number of preimages of a finite point under the total branch: one for each of the two values
of W that is a square, where W = 0 serves P0 and not -P0. -/
theorem fibre_mapTotal {P : C.Point} (hP : P ≠ 0) :
    fibre k.mapTotal P
      = (if xOf P = k.x0 then (if k.IsP0 P then 1 else 0) else if IsSquare ((xOf P - k.x0) / k.eta) then 1 else 0)
        + if IsSquare (k.eta / (k.x1 - xOf P)) then 1 else 0 := by
  rw [fibre_eq]
  simp only [k.mapTotal_eq_iff hP]
  rw [filter_or, card_union_of_disjoint (disjoint_filter.2 fun t _ a b => k.bad_disjoint hP a.1 b.1),
    k.card_other_root hP]
  congr 1
  by_cases hx : xOf P = k.x0
  · rw [if_pos hx, hx, sub_self, zero_div]
    simp only [pow_eq_zero_iff two_ne_zero, IsP0, hx, true_and]
    split_ifs with e
    · exact card_eq_one.2 ⟨0, by ext t; simpa using fun h => by simp [h, e, not_odd_zero]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro t - ⟨rfl, h⟩
      exact not_odd_zero (h.2 e)
  · rw [if_neg hx, k.card_direct_root hP hx]

private theorem two_mul_fibre {P : C.Point} (hP : P ≠ 0) :
    2 * (fibre k.mapTotal P : ℤ) = xchi k.x0 P - xchi k.x1 P + 2
      + if P ≠ 0 ∧ xOf P = k.x0 then (if k.IsP0 P then 1 else -1) else 0 := by
  have hx (c : C.F) : xchi c P = quadraticChar C.F (xOf P - c) := by
    cases P with
    | zero => exact absurd rfl hP
    | some x y h => simp only [xchi, xOf]
  have he := k.eta_ne_zero
  have h1 := sub_ne_zero.2 (k.x_ne_x1 hP)
  have a : IsSquare ((xOf P - k.x0) / k.eta) ↔ IsSquare (xOf P - k.x0) :=
    ⟨fun h => by simpa [he] using h.mul k.eta_isSquare, fun h => h.div k.eta_isSquare⟩
  have b : IsSquare (k.eta / (k.x1 - xOf P)) ↔ ¬IsSquare (xOf P - k.x1) := by
    rw [← isSquare_neg_iff h1, neg_sub]
    exact ⟨fun h => by simpa [he] using k.eta_isSquare.div h, fun h => k.eta_isSquare.div h⟩
  rw [k.fibre_mapTotal hP, hx, hx]
  simp only [a, b, hP, ne_eq, not_false_eq_true, true_and]
  have c1 : quadraticChar C.F (xOf P - k.x1) = if IsSquare (xOf P - k.x1) then 1 else -1 := by
    split_ifs with h
    exacts [(quadraticChar_one_iff_isSquare h1).2 h, quadraticChar_neg_one_iff_not_isSquare.2 h]
  by_cases h0 : xOf P = k.x0
  · rw [c1, h0]; simp only [sub_self, MulChar.map_zero, if_true]; split_ifs <;> simp_all
  · have c0 : quadraticChar C.F (xOf P - k.x0) = if IsSquare (xOf P - k.x0) then 1 else -1 := by
      split_ifs with h
      exacts [(quadraticChar_one_iff_isSquare (sub_ne_zero.2 h0)).2 h,
        quadraticChar_neg_one_iff_not_isSquare.2 h]
    rw [c0, c1]; simp only [h0, if_false]; split_ifs <;> simp_all

/-- The character sums of the total branch. -/
theorem norm_sum_mapTotal_le (ψ : AddChar C.Point ℂ) (hψ : ψ ≠ 1) :
    ‖∑ t, ψ (k.mapTotal t)‖ ≤ 2 * √(C.p : ℝ) + 3 := by
  let ε : C.Point → ℤ := fun P => if P ≠ 0 ∧ xOf P = k.x0 then (if k.IsP0 P then 1 else -1) else 0
  have pt (P : C.Point) : 2 * ((fibre k.mapTotal P : ℂ) * ψ P)
      = xchi k.x0 P * ψ P - xchi k.x1 P * ψ P + 2 * ψ P - (if P = 0 then 2 else 0) + ε P * ψ P := by
    by_cases hP : P = 0
    · subst hP
      have (c : C.F) : xchi c (0 : C.Point) = 0 := rfl
      simp [fibre_mapTotal_zero, this, ε]
    · have := congrArg (Int.cast : ℤ → ℂ) (k.two_mul_fibre hP)
      rw [if_neg hP]
      simp only [ε]
      push_cast at this ⊢
      linear_combination ψ P * this
  have e : 2 * ∑ t, ψ (k.mapTotal t)
      = ∑ P, xchi k.x0 P * ψ P - ∑ P, xchi k.x1 P * ψ P - 2 + ∑ P, ε P * ψ P := by
    rw [sum_comp_eq k.mapTotal fun P => ψ P, mul_sum]
    simp only [pt, sum_add_distrib, sum_sub_distrib, ← mul_sum, AddChar.sum_eq_zero_of_ne_one hψ,
      sum_ite_eq', mem_univ, if_true, mul_zero, add_zero]
  have hε : ‖∑ P, (ε P : ℂ) * ψ P‖ ≤ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have (P : C.Point) : ‖(ε P : ℂ) * ψ P‖ = if P ≠ 0 ∧ xOf P = k.x0 then 1 else 0 := by
      simp only [ε]; split_ifs <;> simp
    simp only [this, sum_boole]
    exact_mod_cast k.card_above_x0
  have h0 := weil C k.x0 ψ
  have h1 := weil C k.x1 ψ
  have t := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ (2 : ℂ)).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add h0 h1)) le_rfl)) hε)
  rw [← e, norm_mul] at t
  simp only [Complex.norm_ofNat] at t
  linarith

/-- The total branch plus any map f: the distance from uniform by the collisions of f. -/
theorem tv_mapTotal_add_le {α : Type*} [Fintype α] [Nonempty α] (f : α → C.Point) :
    tv (fun c : C.F × α => k.mapTotal c.1 + f c.2)
      ≤ (2 * √(C.p : ℝ) + 3) * √(C.n * collisions f - Fintype.card α ^ 2) / (2 * C.p * Fintype.card α) := by
  simpa only [card_F, card_point] using tv_add_le k.mapTotal f k.norm_sum_mapTotal_le

/-- The total branch plus any map f on the field with fibres of at most m points. -/
theorem tv_mapTotal_add_le_of_fibre_le (f : C.F → C.Point) {m : ℕ} (h : ∀ P, fibre f P ≤ m) :
    tv (fun c : C.F × C.F => k.mapTotal c.1 + f c.2)
      ≤ (2 * √(C.p : ℝ) + 3) / (2 * C.p) * √(m * C.n / C.p - 1) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hc : (collisions f : ℝ) ≤ m * C.p := by
    have := collisions_le h; rw [card_F] at this; exact_mod_cast this
  refine (k.tv_mapTotal_add_le f).trans ?_
  rw [card_F]
  have : √((C.n : ℝ) * collisions f - C.p ^ 2) ≤ C.p * √(m * C.n / C.p - 1) := by
    rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le]
    refine Real.sqrt_le_sqrt ?_
    have e : (C.p : ℝ) ^ 2 * (m * C.n / C.p - 1) = C.n * (m * C.p) - C.p ^ 2 := by field_simp
    rw [e]; gcongr
  calc _ ≤ (2 * √(C.p : ℝ) + 3) * (C.p * √(m * C.n / C.p - 1)) / (2 * C.p * C.p) := by gcongr
    _ = _ := by field_simp

end Consts
end HashToGroup.Proof
