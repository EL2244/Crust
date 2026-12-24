import Proof.Stepanov.Tower
import Proof.Sharp.SquareCount

/-! # Counting the points of a tower at which three functions take square values -/
namespace HashToGroup.Proof.Stepanov
open Polynomial Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

/-- A sum over the points above, of a function of the point below. -/
theorem ExtPt.sum_eq {R ι : Type*} [CommRing R] [Algebra (ZMod p) R] [Fintype ι]
    {ev : ι → R →ₐ[ZMod p] ZMod p} {h : R} (hp : p ≠ 2) (g : ι → ℤ) :
    ∑ c : ExtPt ev h, g c.1.1 = ∑ i, χ (ev i h) * g i + ∑ i, χ (ev i (h ^ 2)) * g i := by
  have hF : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  rw [← sum_subtype (p := fun c : ι × ZMod p => c.2 ≠ 0 ∧ c.2 ^ 2 = ev c.1 h)
    {c | c.2 ≠ 0 ∧ c.2 ^ 2 = ev c.1 h} (by simp) fun c => g c.1, sum_filter, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← add_mul, map_pow]
  congr 1
  by_cases h0 : ev i h = 0
  · simp [h0]
  · rw [quadraticChar_sq_one' h0, ← quadraticChar_card_sqrts hF]
    congr 2
    ext w
    simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact and_iff_right_of_imp fun hw e => h0 (by rw [← hw, e]; simp)

variable {f : (ZMod p)[X]}

private theorem sum_coverPt_le (hp : p ≠ 2) (hf : Odd f.natDegree) {x : Fn f} {d : ℝ}
    (hN : ¬IsConstSq x.norm) (hd : x.norm.natDegree ≤ d) :
    ((∑ c : CoverPt f, χ (c.eval x) : ℤ) : ℝ) ≤ 8 * (d + 3 * f.natDegree + 2) * √(p : ℝ) := by
  refine (le_abs_self _).trans ((abs_sum_coverPt_le hp hf hN).trans ?_)
  gcongr

private theorem card_coverPt_le' (hp : p ≠ 2) (hf : Odd f.natDegree) :
    (Fintype.card (CoverPt f) : ℝ) ≤ p + 6 * (f.natDegree + 1) * √(p : ℝ) := by
  have h1 : (Fintype.card (CoverPt f) : ℤ) = Fintype.card (ZMod p) + ∑ z, χ (f.eval z)
    - #{z | f.eval z = 0} := ExtPt.card_eq hp
  have h2 := sum_chi_le hp (not_isConstSq_of_odd hf) le_rfl
  have h3 := congrArg (Int.cast (R := ℝ)) h1
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.card] at h3
  linarith [Nat.cast_nonneg (α := ℝ) #{z | f.eval z = 0}]

variable (hp : p ≠ 2) (hf : Odd f.natDegree) {h : Fn f} (hh : Odd h.norm.natDegree)
include hp hf hh

private theorem card_towerPt_le : (Fintype.card (TowerPt h) : ℝ)
    ≤ p + (8 * h.norm.natDegree + 30 * f.natDegree + 22) * √(p : ℝ) := by
  have h1 := congrArg (Int.cast (R := ℝ))
    (ExtPt.card_eq (ev := (ExtPt.eval : CoverPt f → _)) (h := h) hp)
  have h2 := sum_coverPt_le hp hf (not_isConstSq_of_odd hh) le_rfl
  have h3 := card_coverPt_le' hp hf
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at h1
  linarith [Nat.cast_nonneg (α := ℝ) #{c : CoverPt f | c.eval h = 0}]

/-- A function of the lower curve, summed over the upper curve. -/
private theorem sum_lower_le {φ : Fn f} {d : ℕ} (h1 : ¬IsConstSq φ.norm) (h2 : ¬IsConstSq (h * φ).norm)
    (hd : φ.norm.natDegree ≤ d) : ((∑ c : TowerPt h, χ (c.1.1.eval φ) : ℤ) : ℝ)
      ≤ 8 * (3 * h.norm.natDegree + 2 * d + 6 * f.natDegree + 4) * √(p : ℝ) := by
  have h0 : h.norm ≠ 0 := fun e => by simp [e] at hh
  have hd' : (φ.norm.natDegree : ℝ) ≤ d := by exact_mod_cast hd
  have a := sum_coverPt_le hp hf h2 (d := h.norm.natDegree + d) (by
    rw [map_mul]
    exact_mod_cast natDegree_mul_le.trans (Nat.add_le_add_left hd _))
  have b := sum_coverPt_le hp hf (x := h ^ 2 * φ) (d := 2 * h.norm.natDegree + d)
    (fun e => h1 (IsConstSq.of_mul_sq h0 (by rwa [map_mul, map_pow, mul_comm] at e))) (by
    rw [map_mul, map_pow]
    exact_mod_cast natDegree_mul_le.trans (add_le_add natDegree_pow_le hd))
  rw [ExtPt.sum_eq hp fun c : CoverPt f => χ (c.eval φ)]
  simp only [map_mul] at a b
  push_cast at a b ⊢
  linarith

private theorem sum_upper_le {u : Ext h} {φ : Fn f} {e d : ℕ} (h1 : ¬IsConstSq u.norm.norm)
    (h0 : φ.norm ≠ 0) (he : u.norm.norm.natDegree ≤ e) (hd : φ.norm.natDegree ≤ d) :
    ((∑ c : TowerPt h, χ (c.eval u) * χ (c.1.1.eval φ) : ℤ) : ℝ)
      ≤ 16 * (e + 2 * d + 6 * f.natDegree + 3 * h.norm.natDegree + 2) * √(p : ℝ) := by
  have n : (u * algebraMap _ (Ext h) φ).norm.norm = u.norm.norm * φ.norm ^ 2 := by
    rw [map_mul, QuadraticAlgebra.norm_algebraMap, map_mul, map_pow]
  have a := abs_sum_towerPt_le hp hf hh (x := u * algebraMap _ (Ext h) φ)
    fun e => h1 (IsConstSq.of_mul_sq h0 (n ▸ e))
  have ev (c : TowerPt h) : c.eval (algebraMap _ (Ext h) φ) = c.1.1.eval φ := by
    simp [ExtPt.eval, extEval_apply, QuadraticAlgebra.algebraMap_eq]
  have b : ((u.norm.norm * φ.norm ^ 2).natDegree : ℝ) ≤ e + 2 * d := by
    exact_mod_cast natDegree_mul_le.trans (add_le_add he (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hd)))
  simp only [map_mul (ExtPt.eval _), map_mul χ, ev, n] at a
  refine (le_abs_self _).trans (a.trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

/-- A function u of the upper curve and two functions φ, ψ of the lower curve take nonzero square values
together at no more than about an eighth of the points. -/
theorem card_tower_sq_le {u : Ext h} {φ ψ : Fn f} {e d d' : ℕ} (hu : ¬IsConstSq u.norm.norm)
    (n1 : ¬IsConstSq φ.norm) (n2 : ¬IsConstSq ψ.norm) (n3 : ¬IsConstSq (φ * ψ).norm)
    (m1 : ¬IsConstSq (h * φ).norm) (m2 : ¬IsConstSq (h * ψ).norm) (m3 : ¬IsConstSq (h * (φ * ψ)).norm)
    (he : u.norm.norm.natDegree ≤ e) (hd : φ.norm.natDegree ≤ d) (hd' : ψ.norm.natDegree ≤ d') :
    8 * (#{c : TowerPt h | χ (c.eval u) = 1 ∧ χ (c.1.1.eval φ) = 1 ∧ χ (c.1.1.eval ψ) = 1} : ℝ)
      ≤ p + (64 * e + 96 * (d + d') + 272 * h.norm.natDegree + 558 * f.natDegree + 246) * √(p : ℝ) := by
  have key : (8 * #{c : TowerPt h | χ (c.eval u) = 1 ∧ χ (c.1.1.eval φ) = 1 ∧ χ (c.1.1.eval ψ) = 1} : ℤ)
      ≤ Fintype.card (TowerPt h) + ∑ c : TowerPt h, χ (c.1.1.eval φ) + ∑ c : TowerPt h, χ (c.1.1.eval ψ)
        + ∑ c : TowerPt h, χ (c.1.1.eval (φ * ψ)) + ∑ c : TowerPt h, χ (c.eval u) * χ (c.1.1.eval 1)
        + ∑ c : TowerPt h, χ (c.eval u) * χ (c.1.1.eval φ)
        + ∑ c : TowerPt h, χ (c.eval u) * χ (c.1.1.eval ψ)
        + ∑ c : TowerPt h, χ (c.eval u) * χ (c.1.1.eval (φ * ψ)) := by
    rw [← card_univ, card_eq_sum_ones univ, card_filter]
    push_cast
    simp only [← sum_add_distrib, mul_sum, map_mul, map_one]
    refine sum_le_sum fun c _ => ?_
    split_ifs with hc
    · rw [hc.1, hc.2.1, hc.2.2]; norm_num
    · linarith [mul_nonneg (mul_nonneg (one_add_chi_nonneg (c.eval u)) (one_add_chi_nonneg (c.1.1.eval φ)))
        (one_add_chi_nonneg (c.1.1.eval ψ))]
  have h0 := (Int.cast_le (R := ℝ)).2 key
  have hdd : (φ * ψ).norm.natDegree ≤ d + d' := by
    rw [map_mul]; exact natDegree_mul_le.trans (add_le_add hd hd')
  have h1 := card_towerPt_le hp hf hh
  have h2 := sum_lower_le hp hf hh n1 m1 hd
  have h3 := sum_lower_le hp hf hh n2 m2 hd'
  have h4 := sum_lower_le hp hf hh n3 m3 hdd
  have h5 := sum_upper_le hp hf hh (φ := 1) (d := 0) hu (by simp) he (by simp)
  have h6 := sum_upper_le hp hf hh hu (ne_zero_of_not_isConstSq n1) he hd
  have h7 := sum_upper_le hp hf hh hu (ne_zero_of_not_isConstSq n2) he hd'
  have h8 := sum_upper_le hp hf hh hu (ne_zero_of_not_isConstSq n3) he hdd
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add, Nat.cast_zero]
    at h0 h4 h5 h8
  linarith

end HashToGroup.Proof.Stepanov
