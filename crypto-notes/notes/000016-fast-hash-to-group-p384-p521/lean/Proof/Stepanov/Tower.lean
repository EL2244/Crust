import Proof.Stepanov.Cover

/-! # The sum of χ(a + b v) over the points of a tower w^2 = f(z), v^2 = h(z, w) -/
namespace HashToGroup.Proof.Stepanov
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}

/-- The points with w ≠ 0 and v ≠ 0. -/
abbrev TowerPt (h : Fn f) := ExtPt (ExtPt.eval : CoverPt f → _) h

theorem card_towerPt (hp : p ≠ 2) (hf : Odd f.natDegree) {h : Fn f} (hh : Odd h.norm.natDegree) :
    p - (30 * f.natDegree + 8 * h.norm.natDegree + 22 : ℝ) * √p - (f.natDegree + h.norm.natDegree)
      ≤ Fintype.card (TowerPt h) := by
  have h0 : h ≠ 0 := by rintro rfl; simp at hh
  have h1 := ExtPt.card_eq (ev := (ExtPt.eval : CoverPt f → _)) (h := h) hp
  have h2 := (cover_zeros hp hf) {c | c.eval h = 0} (fun _ => 1) h h0 fun c hc =>
    ⟨by have := (Fact.out : p.Prime).two_le; omega, vanishes_succ.2 ⟨(mem_filter.1 hc).2, .zero_order⟩⟩
  rw [← card_eq_sum_ones] at h2
  have h3 := (abs_le.1 (abs_sum_coverPt_le hp hf (not_isConstSq_of_odd hh))).1
  have h4 := congrArg (Int.cast (R := ℝ)) h1
  have h5 : (#{c : CoverPt f | c.eval h = 0} : ℝ) ≤ h.norm.natDegree := Nat.cast_le.2 h2
  have h6 := card_coverPt hp hf
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at h4
  linarith

/-- Stepanov's bound on a tower of two double covers, each ramified at infinity. -/
theorem abs_sum_towerPt_le (hp : p ≠ 2) (hf : Odd f.natDegree) {h : Fn f} (hh : Odd h.norm.natDegree)
    {x : Ext h} (hN : ¬IsConstSq x.norm.norm) :
    |((∑ c : TowerPt h, quadraticChar (ZMod p) (c.eval x) : ℤ) : ℝ)|
      ≤ 16 * ((x.norm.norm.natDegree : ℝ) + 6 * f.natDegree + 3 * h.norm.natDegree + 2) * √(p : ℝ) := by
  haveI := isDomain hf
  have hh' : Odd ((coverFrame hf).ν h) := hh
  haveI := Frame.isDomain hh'
  set d := x.norm.norm.natDegree
  set e := h.norm.natDegree
  have s0 := Real.sqrt_nonneg (p : ℝ)
  have d0 : 0 ≤ (d : ℝ) * √p := mul_nonneg (Nat.cast_nonneg _) s0
  have e0 : 0 ≤ (e : ℝ) * √p := mul_nonneg (Nat.cast_nonneg _) s0
  have f0 : 0 ≤ (f.natDegree : ℝ) * √p := mul_nonneg (Nat.cast_nonneg _) s0
  by_cases hl : 16 * (d + 2 * (2 * (2 * 0 + f.natDegree) + e) + (2 * (2 * 0 + f.natDegree) + e) + 1) ^ 2 ≤ p
  · have h1 := (Frame.ext hh').abs_sum_le (h := x)
      (fun e => ne_zero_of_not_isConstSq hN (by simp [e]))
      (Frame.NotSq.ext _ hp (Frame.NotSq.ext _ hp (line_notSq hN))) univ _
      (Frame.Zeros.ext _ hp ((cover_zeros hp hf).mono (by omega))) hl
      ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
    have h2 := card_towerPt hp hf hh
    have h3 : ((f.natDegree + e : ℕ) : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (by
      have : (f.natDegree + e) ^ 2 ≤ p := (Nat.pow_le_pow_left (show _ ≤
        d + 2 * (2 * (2 * 0 + f.natDegree) + e) + (2 * (2 * 0 + f.natDegree) + e) + 1 by omega) 2).trans (by omega)
      exact_mod_cast this)
    refine le_trans h1 ?_
    change (p : ℝ) + 6 * (d + 2 * (2 * (2 * 0 + f.natDegree) + e : ℕ) + (2 * (2 * 0 + f.natDegree) + e : ℕ) + 1) * √p
      - Fintype.card (TowerPt h) ≤ _
    push_cast at h3 ⊢
    linarith
  · refine (abs_sum_le_card _ _).trans ?_
    have h1 := le_mul_sqrt hl
    have h2 := (Nat.cast_le (α := ℝ)).2 ((ExtPt.card_le (ev := (ExtPt.eval : CoverPt f → _)) (h := h) hp).trans
      (Nat.mul_le_mul_left 2 (card_coverPt_le hp)))
    push_cast at h1 h2
    rw [card_univ]
    linarith

end HashToGroup.Proof.Stepanov
