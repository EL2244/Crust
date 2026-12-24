import Proof.Stepanov.Order
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # Adjoining a square root w of a function h with a pole of odd order -/
namespace HashToGroup.Proof.Stepanov
open Finset QuadraticAlgebra

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]

/-- The ring of functions a + b w with w^2 = h. -/
abbrev Ext (h : R) := QuadraticAlgebra R h 0

variable {h : R}

theorem norm_eq (x : Ext h) : x.norm = x.re ^ 2 - h * x.im ^ 2 := by rw [norm_def]; ring

/-- The value at a point above ev. -/
noncomputable def extEval (ev : R →ₐ[ZMod p] ZMod p) {w : ZMod p} (hw : w ^ 2 = ev h) :
    Ext h →ₐ[ZMod p] ZMod p where
  toFun x := ev x.re + ev x.im * w
  map_one' := by simp
  map_mul' x y := by simp only [re_mul, im_mul, map_add, map_mul, ← hw, zero_mul, map_zero]; ring
  map_zero' := by simp
  map_add' x y := by simp; ring
  commutes' a := by simp [Algebra.algebraMap_eq_smul_one]

theorem extEval_apply (ev : R →ₐ[ZMod p] ZMod p) {w : ZMod p} (hw : w ^ 2 = ev h) (x : Ext h) :
    extEval ev hw x = ev x.re + ev x.im * w := rfl

theorem ev_norm (ev : R →ₐ[ZMod p] ZMod p) {w : ZMod p} (hw : w ^ 2 = ev h) (x : Ext h) :
    ev x.norm = extEval ev hw x * extEval ev hw (star x) := by
  simp only [norm_eq, extEval_apply, map_sub, map_mul, map_pow, ← hw, re_star, im_star, zero_mul, add_zero,
    map_neg]
  ring

/-- The derivation 2 w δ. -/
noncomputable def extDeriv (δ : Derivation (ZMod p) R R) (h : R) : Derivation (ZMod p) (Ext h) (Ext h) :=
  .mk' { toFun x := ⟨2 * h * δ x.im + δ h * x.im, 2 * δ x.re⟩
         map_add' x y := by ext1 <;> simp <;> ring
         map_smul' c x := by ext1 <;> simp }
    fun x y => by ext1 <;> simp <;> ring

variable {δ : Derivation (ZMod p) R R}

theorem extDeriv_apply (x : Ext h) : extDeriv δ h x = ⟨2 * h * δ x.im + δ h * x.im, 2 * δ x.re⟩ := rfl

theorem extDeriv_star (x : Ext h) : extDeriv δ h (star x) = -star (extDeriv δ h x) := by
  ext1 <;> simp [extDeriv_apply] <;> ring

theorem extDeriv_algebraMap (n : R) :
    extDeriv δ h (algebraMap _ (Ext h) n) = (⟨0, 2⟩ : Ext h) * algebraMap _ (Ext h) (δ n) := by
  ext1 <;> simp [extDeriv_apply, algebraMap_eq]

theorem two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])

variable {ev : R →ₐ[ZMod p] ZMod p} {w : ZMod p} {K : ℕ}

theorem Vanishes.star {hw : w ^ 2 = ev h} {hw' : (-w) ^ 2 = ev h} {x : Ext h}
    (hx : Vanishes (extDeriv δ h) (extEval ev hw') K x) : Vanishes (extDeriv δ h) (extEval ev hw) K (star x) := by
  induction K generalizing x with
  | zero => exact .zero_order
  | succ K ih =>
    rw [vanishes_succ] at *
    exact ⟨by simpa [extEval_apply] using hx.1, by rw [extDeriv_star]; exact (ih hx.2).neg⟩

theorem Vanishes.of_algebraMap (hp : p ≠ 2) {hw : w ^ 2 = ev h} (h0 : w ≠ 0) {n : R}
    (hn : Vanishes (extDeriv δ h) (extEval ev hw) K (algebraMap _ (Ext h) n)) : Vanishes δ ev K n := by
  induction K generalizing n with
  | zero => exact .zero_order
  | succ K ih =>
    rw [vanishes_succ] at *
    rw [extDeriv_algebraMap] at hn
    exact ⟨by simpa [extEval_apply, algebraMap_eq] using hn.1,
      ih (hn.2.cancel (by simpa [extEval_apply, map_ofNat, two_ne hp] using h0))⟩

/-- The points above those of a family ev, with w ≠ 0. -/
abbrev ExtPt {ι : Type*} (ev : ι → R →ₐ[ZMod p] ZMod p) (h : R) :=
  {c : ι × ZMod p // c.2 ≠ 0 ∧ c.2 ^ 2 = ev c.1 h}

namespace ExtPt
variable {ι : Type*} {ev : ι → R →ₐ[ZMod p] ZMod p}

noncomputable def eval (c : ExtPt ev h) : Ext h →ₐ[ZMod p] ZMod p := extEval (ev c.1.1) c.2.2

/-- The other point above the same point. -/
def conj (c : ExtPt ev h) : ExtPt ev h := ⟨(c.1.1, -c.1.2), by simpa using c.2⟩

theorem eq_or_eq_conj {c d : ExtPt ev h} (e : d.1.1 = c.1.1) : d = c ∨ d = c.conj :=
  (sq_eq_sq_iff_eq_or_eq_neg.1 (d.2.2.trans (by rw [e, c.2.2]))).imp
    (fun h => Subtype.ext (Prod.ext e h)) fun h => Subtype.ext (Prod.ext e h)

theorem ne_conj (hp : p ≠ 2) (c : ExtPt ev h) : c ≠ c.conj := fun e =>
  mul_ne_zero (two_ne hp) c.2.1 (by linear_combination (congrArg (·.1.2) e : c.1.2 = -c.1.2))

variable [Fintype ι] [DecidableEq ι]

theorem card_eq (hp : p ≠ 2) : (Fintype.card (ExtPt ev h) : ℤ)
    = Fintype.card ι + ∑ i, quadraticChar (ZMod p) (ev i h) - #{i | ev i h = 0} := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [Fintype.card_subtype, card_filter, card_filter, Fintype.sum_prod_type, ← card_univ, card_eq_sum_ones]
  push_cast
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h0
  · simp [h0]
  · rw [add_comm, ← quadraticChar_card_sqrts hF, sub_zero, sum_boole]
    congr 2
    ext w
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact and_iff_right_of_imp fun hw e => h0 (by rw [← hw, e]; simp)

theorem card_le (hp : p ≠ 2) : Fintype.card (ExtPt ev h) ≤ 2 * Fintype.card ι := by
  have h1 := card_eq (ev := ev) (h := h) hp
  have h2 := (abs_le.1 (abs_sum_le_card univ fun i => ev i h)).2
  rw [card_univ] at h2
  have h3 : ∑ i, quadraticChar (ZMod p) (ev i h) ≤ Fintype.card ι := by exact_mod_cast h2
  omega

end ExtPt

variable [IsDomain R]

namespace Frame
variable (A : Frame p R)

theorem ν_add_eq {x y : R} (l : A.ν y < A.ν x) : A.ν (x + y) = A.ν x := by
  have h1 := A.ν_add x y
  have h2 := A.ν_add (x + y) (-y)
  have h3 := A.ν_neg_le y
  rw [add_neg_cancel_right] at h2
  omega

theorem ν_sq (x : R) : A.ν (x ^ 2) = 2 * A.ν x := by
  by_cases hx : x = 0
  · simp [hx, A.ν_zero]
  · exact A.ν_pow hx 2

theorem ν_two_mul (x : R) : A.ν (2 * x) ≤ A.ν x := by rw [two_mul]; exact A.ν_add_le le_rfl le_rfl

variable {A} (hh : Odd (A.ν h))
include hh

theorem norm_cases (x : Ext h) :
    x.im = 0 ∧ A.ν x.norm = 2 * A.ν x.re ∨
    x.im ≠ 0 ∧ A.ν h + 2 * A.ν x.im < 2 * A.ν x.re ∧ A.ν x.norm = 2 * A.ν x.re ∨
    x.im ≠ 0 ∧ 2 * A.ν x.re < A.ν h + 2 * A.ν x.im ∧ A.ν x.norm = A.ν h + 2 * A.ν x.im := by
  have h0 : h ≠ 0 := by rintro rfl; simp [A.ν_zero] at hh
  rw [norm_eq]
  by_cases hx : x.im = 0
  · left; simp [hx, A.ν_sq]
  right
  have e : A.ν (-(h * x.im ^ 2)) = A.ν h + 2 * A.ν x.im := by
    rw [← neg_one_smul (ZMod p), A.ν_smul_eq (by simp), A.ν_mul h0 (pow_ne_zero _ hx), A.ν_sq]
  obtain ⟨k, hk⟩ := hh
  rw [sub_eq_add_neg]
  rcases lt_or_gt_of_ne (show A.ν h + 2 * A.ν x.im ≠ 2 * A.ν x.re by omega) with l | l
  · exact .inl ⟨hx, l, by rw [A.ν_add_eq (by rwa [e, A.ν_sq]), A.ν_sq]⟩
  · exact .inr ⟨hx, l, by rw [add_comm, A.ν_add_eq (by rwa [e, A.ν_sq]), e]⟩

theorem norm_le_iff {x : Ext h} {n : ℕ} :
    A.ν x.norm ≤ n ↔ 2 * A.ν x.re ≤ n ∧ (x.im = 0 ∨ A.ν h + 2 * A.ν x.im ≤ n) := by
  rcases norm_cases hh x with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp only [a, true_or, false_or, and_true] <;> omega

theorem norm_ne_zero {x : Ext h} (hx : x ≠ 0) : x.norm ≠ 0 := fun e => by
  obtain ⟨k, hk⟩ := id hh
  have := (norm_le_iff hh (x := x) (n := 0)).1 (by simp [e, A.ν_zero])
  have h : x.im = 0 := this.2.resolve_right (by omega)
  rw [norm_eq, h] at e
  exact hx (QuadraticAlgebra.ext (by simpa using e) h)

theorem isDomain : IsDomain (Ext h) :=
  haveI : NoZeroDivisors (Ext h) := ⟨fun {x y} e => by
    by_contra h
    push Not at h
    exact mul_ne_zero (norm_ne_zero hh h.1) (norm_ne_zero hh h.2)
      (by rw [← map_mul, e, QuadraticAlgebra.norm_zero])⟩
  NoZeroDivisors.to_isDomain _

/-- The frame of the extension: the order of the pole is that of the norm. -/
noncomputable def ext : Frame p (Ext h) where
  ν x := A.ν x.norm
  ν_zero := by simp [A.ν_zero]
  ν_mul hx hy := by rw [map_mul, A.ν_mul (norm_ne_zero hh hx) (norm_ne_zero hh hy)]
  ν_add x y := by
    have hx := (norm_le_iff hh).1 (le_max_left (A.ν x.norm) (A.ν y.norm))
    have hy := (norm_le_iff hh).1 (le_max_right (A.ν x.norm) (A.ν y.norm))
    have h1 := A.ν_add x.re y.re
    have h2 := A.ν_add x.im y.im
    rw [norm_le_iff hh, re_add, im_add]
    refine ⟨by omega, ?_⟩
    rcases hx.2 with a | a <;> rcases hy.2 with b | b
    · simp [a, b]
    · simp [a, b]
    · simp [a, b]
    · right; omega
  ν_smul c x := by
    have hx := (norm_le_iff hh).1 (le_refl (A.ν x.norm))
    have h1 := A.ν_smul c x.re
    have h2 := A.ν_smul c x.im
    rw [norm_le_iff hh, re_smul, im_smul]
    exact ⟨by omega, hx.2.imp (fun a => by simp [a]) (by omega)⟩
  coord n :=
    { toFun x := if n % 2 = 0 then A.coord (n / 2) x.re
        else if A.ν h ≤ n then A.coord ((n - A.ν h) / 2) x.im else 0
      map_add' x y := by split_ifs <;> simp
      map_smul' c x := by split_ifs <;> simp }
  coord_ne {x} hx := by
    obtain ⟨k, hk⟩ := id hh
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have even (h : x.re ≠ 0) (e : A.ν x.norm = 2 * A.ν x.re) :
        A.ν x.norm % 2 = 0 ∧ A.coord (A.ν x.norm / 2) x.re ≠ 0 :=
      ⟨by omega, by rw [show A.ν x.norm / 2 = A.ν x.re by omega]; exact A.coord_ne h⟩
    rcases norm_cases hh x with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have := even (fun e => hx (QuadraticAlgebra.ext e a)) b
      rw [if_pos this.1]; exact this.2
    · have := even (fun e => by simp [e, A.ν_zero] at b) c
      rw [if_pos this.1]; exact this.2
    · rw [if_neg (by omega), if_pos (by omega), show (A.ν x.norm - A.ν h) / 2 = A.ν x.im by omega]
      exact A.coord_ne a
  coord_eq {x n} h := by
    obtain ⟨k, hk⟩ := id hh
    have hx := (norm_le_iff hh).1 (le_refl (A.ν x.norm))
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact A.coord_eq (by omega)
    · rcases hx.2 with a | a
      · simp [a]
      · exact A.coord_eq (by omega)
    · rfl
  g := 2 * A.g + A.ν h
  φ j := if j % 2 = 0 then ⟨0, A.φ (j / 2)⟩ else ⟨A.φ ((j + A.ν h) / 2), 0⟩
  φ_ne j := by
    split_ifs
    · exact fun e => A.φ_ne _ (congrArg im e)
    · exact fun e => A.φ_ne _ (congrArg re e)
  ν_φ j := by
    obtain ⟨k, hk⟩ := id hh
    split_ifs
    · rcases norm_cases hh ⟨0, A.φ (j / 2)⟩ with ⟨a, -⟩ | ⟨-, b, -⟩ | ⟨-, -, c⟩
      · exact absurd a (A.φ_ne _)
      · simp [A.ν_zero] at b
      · rw [c, A.ν_φ]; omega
    · rcases norm_cases hh ⟨A.φ ((j + A.ν h) / 2), 0⟩ with ⟨-, c⟩ | ⟨a, -⟩ | ⟨a, -⟩
      · rw [c, A.ν_φ]; omega
      · exact absurd rfl a
      · exact absurd rfl a
  δ := extDeriv A.δ h
  s := 2 * A.s + A.ν h
  ν_δ x := by
    have hx := (norm_le_iff hh).1 (le_refl (A.ν x.norm))
    rw [norm_le_iff hh, extDeriv_apply]
    have := A.ν_two_mul (A.δ x.re)
    have := A.ν_δ x.re
    refine ⟨?_, .inr (by simp only; omega)⟩
    rcases hx.2 with a | a
    · simp [a, A.ν_zero]
    · have := A.ν_add (2 * h * A.δ x.im) (A.δ h * x.im)
      have := A.ν_mul_le (2 * h) (A.δ x.im)
      have := A.ν_mul_le (A.δ h) x.im
      have := A.ν_two_mul h
      have := A.ν_δ x.im
      have := A.ν_δ h
      simp only; omega

theorem Zeros.ext (hp : p ≠ 2) {ι : Type*} {ev : ι → R →ₐ[ZMod p] ZMod p} {B : ℕ} (hz : A.Zeros ev (2 * B)) :
    (ext hh).Zeros (ExtPt.eval (ev := ev)) B := fun S m x hx hv => by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun c : ExtPt ev h => c.1.1) (t := S.image _) fun c => mem_image_of_mem _]
  refine hz _ _ _ (norm_ne_zero hh hx) fun i hi => ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hi
  have key {K} (hv : Vanishes (extDeriv A.δ h) c.eval K (x * star x)) : Vanishes A.δ (ev c.1.1) K x.norm :=
    Vanishes.of_algebraMap hp c.2.1 (by rwa [algebraMap_norm_eq_mul_star])
  by_cases hc' : c.conj ∈ S
  · have : {d ∈ S | d.1.1 = c.1.1} = {c, c.conj} := by
      ext d
      simp only [mem_filter, mem_insert, mem_singleton]
      exact ⟨fun h => ExtPt.eq_or_eq_conj h.2, by rintro (rfl | rfl) <;> exact ⟨‹_›, rfl⟩⟩
    rw [this, sum_pair (c.ne_conj hp)]
    exact ⟨by have := (hv c hc).1; have := (hv _ hc').1; omega, key ((hv c hc).2.mul (hv _ hc').2.star)⟩
  · have : {d ∈ S | d.1.1 = c.1.1} = {c} := by
      ext d
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => (ExtPt.eq_or_eq_conj h.2).resolve_right fun e => hc' (e ▸ h.1),
        by rintro rfl; exact ⟨hc, rfl⟩⟩
    rw [this, sum_singleton]
    exact ⟨by have := (hv c hc).1; omega, key (K := m c + 0) ((hv c hc).2.mul .zero_order)⟩

theorem NotSq.ext (hp : p ≠ 2) {x : Ext h} (hN : A.NotSq x.norm) : (ext hh).NotSq x := fun a b ha hb h1 h2 E => by
  haveI := isDomain hh
  refine hN _ _ (norm_ne_zero hh ha) (norm_ne_zero hh hb) h1 h2 ?_
  have hθ : (⟨0, 2⟩ : Ext h) ≠ 0 := fun e => two_ne hp ((algebraMap (ZMod p) R).injective (by
    rw [map_ofNat, map_zero]; exact congrArg im e))
  have d (y : Ext h) : (⟨0, 2⟩ : Ext h) * algebraMap _ (Ext h) (A.δ y.norm)
      = extDeriv A.δ h y * star y - y * star (extDeriv A.δ h y) := by
    rw [← extDeriv_algebraMap, algebraMap_norm_eq_mul_star, Derivation.leibniz, extDeriv_star]
    simp only [smul_eq_mul]; ring
  change extDeriv A.δ h x * a * b + 2 * x * (extDeriv A.δ h a * b - a * extDeriv A.δ h b) = 0 at E
  have E' := congrArg star E
  simp only [star_add, star_mul', star_sub, star_zero, star_ofNat] at E'
  refine algebraMap_injective (a := h) (b := 0) (mul_left_cancel₀ hθ ?_)
  simp only [map_add, map_mul, map_sub, map_ofNat, map_zero, algebraMap_norm_eq_mul_star]
  linear_combination (a * star a * (b * star b)) * d x + 2 * (x * star x) * (b * star b) * d a
    - 2 * (x * star x) * (a * star a) * d b + star x * star a * star b * E - x * a * b * E'

end Frame
end HashToGroup.Proof.Stepanov
