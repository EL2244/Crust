import AESIndependence.Angles.TwoProjections

/-!
# Translates along a root subgroup are nearly orthogonal

Let the scalings `D` permute the elements `x t ≠ 1` of a root subgroup transitively. Then all of them have the same
matrix coefficient between two `D`-fixed vectors, so it can be read off from the average over the subgroup. If that
average is zero, the translates of such vectors by different `x t` are nearly orthogonal, and a sum of `q` of them has
length about `√q`.
-/

noncomputable section
namespace AESIndependence.AnySBox
open Subgroup (normalizer)
open scoped RealInnerProductSpace
open Finset

variable {G F E κ : Type} [Group G] [Field F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `X` is the group of the `x t`, and conjugation by `D` is transitive on those with `t ≠ 0`. -/
structure IsRootGroup (D X : Subgroup G) (x : F → G) : Prop where
  mem : ∀ g, g ∈ X ↔ ∃ t, x t = g
  add : ∀ t t', x (t + t') = x t * x t'
  normal : D ≤ normalizer X
  transitive : ∀ t, t ≠ 0 → ∃ d ∈ D, x t * d = d * x 1

namespace IsRootGroup

variable [Finite G] [Fintype F] [DecidableEq F] {D X Y : Subgroup G} {x y : F → G} (hx : IsRootGroup D X x)
  (ρ : OrthRep G E) {f g : E}
include hx

local notation "q" => (Fintype.card F : ℝ)

omit [Finite G] [Fintype F] [DecidableEq F] in
theorem zero : x 0 = 1 := mul_left_cancel (a := x 0) (by rw [← hx.add, add_zero, mul_one])

theorem inner_map (hf : ρ.Fixed D f) (hg : ρ.Fixed D g) {t : F} (ht : t ≠ 0) :
    (q - 1) * ⟪f, ρ (x t) g⟫ = q * ⟪f, ρ.avg X g⟫ - ⟪f, g⟫ := by
  have same (t : F) (ht : t ≠ 0) : ⟪f, ρ (x t) g⟫ = ⟪f, ρ (x 1) g⟫ := by
    obtain ⟨d, hd, conj⟩ := hx.transitive t ht
    rw [← ρ.inner_map_map d f (ρ (x 1) g), ← ρ.mul_apply, ← conj, ρ.mul_apply, hf d hd, hg d hd]
  have mean := ρ.avg_eq_mean (X := X) (f := g) x (fun t => (hx.mem _).2 ⟨t, rfl⟩) fun _ h => by
    obtain ⟨s, rfl⟩ := (hx.mem _).1 h
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => by rw [← ρ.mul_apply, ← hx.add]; rfl
  have total := Fintype.sum_eq_single (f := fun t => ⟪f, ρ (x t) g⟫ - ⟪f, ρ (x 1) g⟫) 0
    fun t h => sub_eq_zero.2 (same t h)
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hx.zero, ρ.one_apply] at total
  rw [mean, real_inner_smul_right, inner_sum, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), same t ht]
  linarith

variable {s : Finset κ} {t : κ → F} (few : (#s : ℝ) ≤ Fintype.card F - 1)
  (twice : ∀ c ∈ s, #{c' ∈ s | t c' = t c} ≤ 2)
include few twice

/-- A sum of fewer than `q` translates, with no `x t` used more than twice. -/
theorem sq_norm_sum_le {g : κ → E} {N : ℝ} (fixed : ∀ c ∈ s, ρ.Fixed D (g c)) (zero : ∀ c ∈ s, ρ.avg X (g c) = 0)
    (norm : ∀ c, ‖g c‖ = N) : ‖∑ c ∈ s, ρ (x (t c)) (g c)‖ ^ 2 ≤ 2 * q * N ^ 2 := by
  have q1 : 0 < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
  have pair (c) (hc : c ∈ s) (c') (hc' : c' ∈ s) :
      (q - 1) * ⟪ρ (x (t c)) (g c), ρ (x (t c')) (g c')⟫ + ⟪g c, g c'⟫ ≤ if t c' = t c then q * N ^ 2 else 0 := by
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left (real_inner_le_norm (g c) (g c')) (Nat.cast_nonneg (α := ℝ) (Fintype.card F))
      rw [norm, norm] at this
      rw [h, ρ.inner_map_map]
      linarith
    · rw [← add_sub_cancel (t c) (t c'), hx.add, ρ.mul_apply, ρ.inner_map_map,
        hx.inner_map ρ (fixed c hc) (fixed c' hc') (sub_ne_zero.2 h), zero c' hc']
      simp
  have row (c) (hc : c ∈ s) : (q - 1) * ⟪ρ (x (t c)) (g c), ∑ c' ∈ s, ρ (x (t c')) (g c')⟫ + ⟪g c, ∑ c' ∈ s, g c'⟫ ≤
      2 * (q * N ^ 2) := by
    rw [inner_sum, inner_sum, mul_sum, ← sum_add_distrib]
    refine (sum_le_sum (pair c hc)).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast twice c hc) (by positivity)
  have total := sum_le_sum row
  rw [sum_add_distrib, ← mul_sum, ← sum_inner, ← sum_inner, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    sum_const, nsmul_eq_mul] at total
  refine le_of_mul_le_mul_left ?_ q1
  linarith [sq_nonneg ‖∑ c ∈ s, g c‖, mul_le_mul_of_nonneg_right few (by positivity : 0 ≤ q * N ^ 2)]

/-- Let each `k c` be `y 1 * x (t c)`, up to scalings on both sides and a factor that normalises `X` and `D`. Then the
matrix coefficients of the `k c` add up to at most about `√(3q)`. The part of `f` that `X` averages to zero has nearly
orthogonal translates, and the part that `X` fixes is far from being fixed by `y 1`. -/
theorem sum_inner_le (hy : IsRootGroup D Y y) (angle : CosLE (X ⊔ Y) X Y (√q)⁻¹) {k : κ → G}
    (shape : ∀ c ∈ s, ∃ m ∈ normalizer X, m ∈ normalizer D ∧ ∃ d ∈ D, ∃ d' ∈ D, d * k c = y 1 * x (t c) * m * d')
    (hf : ρ.Fixed D f) (h0 : ρ.avg (X ⊔ Y) f = 0) : ∑ c ∈ s, ⟪f, ρ (k c) f⟫ ≤ (√(3 * q) + 1) * ‖f‖ ^ 2 := by
  choose! m mX mD shape using shape
  have q1 : 0 < q - 1 := sub_pos.2 (Nat.one_lt_cast.2 Fintype.one_lt_card)
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  have keeps {Z : Subgroup G} {m : G} (hm : m ∈ normalizer Z) {g : E} (hg : ρ.Fixed Z g) : ρ.Fixed Z (ρ m g) :=
    ρ.avg_eq_self_iff.1 (by rw [ρ.avg_map_comm hm, hg.avg_eq])
  have split (c) (hc : c ∈ s) : ⟪f, ρ (k c) f⟫ =
      ⟪f, ρ (y 1) (ρ (x (t c)) (ρ (m c) (f - ρ.avg X f)))⟫ + ⟪f, ρ (y 1) (ρ (m c) (ρ.avg X f))⟫ := by
    obtain ⟨d, hd, d', hd', e⟩ := shape c hc
    rw [← ρ.inner_map_map d, ← ρ.mul_apply, e, hf d hd]
    simp only [ρ.mul_apply, hf d' hd', map_sub, keeps (mX c hc) (ρ.fixed_avg X f) _ ((hx.mem _).2 ⟨t c, rfl⟩),
      inner_sub_right, sub_add_cancel]
  have moving := hx.sq_norm_sum_le ρ few twice (g := fun c => ρ (m c) (f - ρ.avg X f))
    (fun c hc => keeps (mD c hc) (hf.sub (hf.avg hx.normal)))
    (fun c hc => by rw [ρ.avg_map_comm (mX c hc), ρ.avg_sub_avg, map_zero]) fun _ => ρ.norm_map _ _
  have still (c) (hc : c ∈ s) : (q - 1) * ⟪f, ρ (y 1) (ρ (m c) (ρ.avg X f))⟫ ≤ √q * (‖ρ.avg X f‖ * ‖f‖) + ‖f‖ ^ 2 := by
    have wide := angle.symm.inner_le ρ (ρ.fixed_avg Y f) (keeps (mX c hc) (ρ.fixed_avg X f))
      (by rwa [ρ.avg_avg_of_ge le_sup_right])
    have cauchy := (abs_le.1 (abs_real_inner_le_norm f (ρ (m c) (ρ.avg X f)))).1
    rw [ρ.norm_map] at wide cauchy
    have wide := mul_le_mul_of_nonneg_left wide q0
    rw [← mul_assoc q, ← div_eq_mul_inv, Real.div_sqrt, (ρ.isProjection Y).isSymmetric] at wide
    rw [hy.inner_map ρ hf (keeps (mD c hc) (hf.avg hx.normal)) one_ne_zero]
    linarith [mul_le_mul_of_nonneg_left ((ρ.isProjection X).norm_le f) (norm_nonneg f),
      mul_le_mul_of_nonneg_left ((ρ.isProjection Y).norm_le f) (by positivity : 0 ≤ √q * ‖ρ.avg X f‖)]
  have stills : ∑ c ∈ s, ⟪f, ρ (y 1) (ρ (m c) (ρ.avg X f))⟫ ≤ √q * (‖ρ.avg X f‖ * ‖f‖) + ‖f‖ ^ 2 := by
    refine le_of_mul_le_mul_left ((mul_sum ..).trans_le ((sum_le_sum still).trans ?_)) q1
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right few (by positivity)
  rw [sum_congr rfl split, sum_add_distrib, ← inner_sum, ← map_sum]
  generalize ∑ c ∈ s, ρ (x (t c)) (ρ (m c) (f - ρ.avg X f)) = w at moving ⊢
  have both : ‖w‖ + √q * ‖ρ.avg X f‖ ≤ √(3 * q) * ‖f‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [(ρ.isProjection X).sq_norm_sub] at moving
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (‖w‖ - 2 * (√q * ‖ρ.avg X f‖)), congrArg (· * ‖ρ.avg X f‖ ^ 2) (Real.sq_sqrt q0)]
  have cauchy := real_inner_le_norm f (ρ (y 1) w)
  rw [ρ.norm_map] at cauchy
  linarith [mul_le_mul_of_nonneg_left both (norm_nonneg f)]

end IsRootGroup
end AESIndependence.AnySBox
