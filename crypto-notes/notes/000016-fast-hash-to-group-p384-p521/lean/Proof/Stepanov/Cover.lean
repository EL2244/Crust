import Proof.Stepanov.Poly
import Proof.Stepanov.Ext

/-! # The sum of χ(a(z) + b(z) w) over the points of a curve w^2 = f(z) of odd degree -/
namespace HashToGroup.Proof.Stepanov
open Finset Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- The ring of functions a(z) + b(z) w on w^2 = f(z). -/
abbrev Fn (f : (ZMod p)[X]) := Ext f

variable {f : (ZMod p)[X]}

theorem isDomain (hf : Odd f.natDegree) : IsDomain (Fn f) := Frame.isDomain (A := lineFrame p) hf

theorem norm_ne_zero (hf : Odd f.natDegree) {x : Fn f} (hx : x ≠ 0) : x.norm ≠ 0 :=
  Frame.norm_ne_zero (A := lineFrame p) hf hx

/-- The ring of the curve. -/
noncomputable def coverFrame (hf : Odd f.natDegree) : Frame p (Fn f) := Frame.ext (A := lineFrame p) hf

/-- The value at a point. -/
noncomputable def evalAt {z w : ZMod p} (h : w ^ 2 = f.eval z) : Fn f →ₐ[ZMod p] ZMod p := extEval (aeval z) h

theorem evalAt_apply {z w : ZMod p} (h : w ^ 2 = f.eval z) (x : Fn f) :
    evalAt h x = x.re.eval z + x.im.eval z * w := rfl

theorem eval_norm {z w : ZMod p} (h : w ^ 2 = f.eval z) (x : Fn f) :
    x.norm.eval z = evalAt h x * evalAt h (star x) := ev_norm (aeval z) h x

/-- The points with w ≠ 0. -/
abbrev CoverPt (f : (ZMod p)[X]) := ExtPt (fun z : ZMod p => aeval z) f

theorem cover_zeros (hp : p ≠ 2) (hf : Odd f.natDegree) :
    (coverFrame hf).Zeros (ExtPt.eval : CoverPt f → _) (p / 2) :=
  Frame.Zeros.ext _ hp (line_zeros.mono (Nat.mul_div_le _ _))

theorem card_coverPt (hp : p ≠ 2) (hf : Odd f.natDegree) :
    p - 6 * ((f.natDegree : ℝ) + 1) * √p - f.natDegree ≤ Fintype.card (CoverPt f) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have h1 : (Fintype.card (CoverPt f) : ℤ) = Fintype.card (ZMod p) + ∑ z, quadraticChar (ZMod p) (f.eval z)
    - #{z | f.eval z = 0} := ExtPt.card_eq hp
  have h2 : #{z | f.eval z = 0} ≤ f.natDegree := card_eval_eq_zero_le le_rfl hf0
  have h3 := (abs_le.1 (abs_sum_chi_le hp (not_isConstSq_of_odd hf))).1
  have h4 := congrArg (Int.cast (R := ℝ)) h1
  have h5 := (Nat.cast_le (α := ℝ)).2 h2
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.card] at h4
  linarith

theorem card_coverPt_le (hp : p ≠ 2) : Fintype.card (CoverPt f) ≤ 2 * p :=
  (ExtPt.card_le hp).trans_eq (by rw [ZMod.card])

theorem abs_sum_coverPt_le (hp : p ≠ 2) (hf : Odd f.natDegree) {x : Fn f} (hN : ¬IsConstSq x.norm) :
    |((∑ c : CoverPt f, quadraticChar (ZMod p) (c.eval x) : ℤ) : ℝ)|
      ≤ 8 * ((x.norm.natDegree : ℝ) + 3 * f.natDegree + 2) * √(p : ℝ) := by
  haveI := isDomain hf
  set d := x.norm.natDegree
  have s0 := Real.sqrt_nonneg (p : ℝ)
  have d0 : 0 ≤ (d : ℝ) * √p := mul_nonneg (Nat.cast_nonneg _) s0
  have f0 : 0 ≤ (f.natDegree : ℝ) * √p := mul_nonneg (Nat.cast_nonneg _) s0
  by_cases hl : 16 * (d + 2 * (2 * 0 + f.natDegree) + (2 * 0 + f.natDegree) + 1) ^ 2 ≤ p
  · have h1 := (coverFrame hf).abs_sum_le (h := x)
      (fun e => ne_zero_of_not_isConstSq hN (by rw [e, QuadraticAlgebra.norm_zero]))
      (Frame.NotSq.ext _ hp (line_notSq hN)) univ _ ((cover_zeros hp hf).mono (by omega)) hl
      ((Fact.out : p.Prime).eq_two_or_odd.resolve_left hp)
    have h2 := card_coverPt hp hf
    have h3 : (f.natDegree : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (by
      have : f.natDegree ^ 2 ≤ p := (Nat.pow_le_pow_left
        (show _ ≤ d + 2 * (2 * 0 + f.natDegree) + (2 * 0 + f.natDegree) + 1 by omega) 2).trans (by omega)
      exact_mod_cast this)
    refine le_trans h1 ?_
    change (p : ℝ) + 6 * (d + 2 * (2 * 0 + f.natDegree : ℕ) + (2 * 0 + f.natDegree : ℕ) + 1) * √p
      - Fintype.card (CoverPt f) ≤ _
    push_cast
    linarith
  · refine (abs_sum_le_card _ _).trans ?_
    have h1 := le_mul_sqrt hl
    have h2 := (Nat.cast_le (α := ℝ)).2 (card_coverPt_le (f := f) hp)
    push_cast at h1 h2
    rw [card_univ]
    linarith

/-- Stepanov's bound on a curve w^2 = f(z) of odd degree: if the norm a^2 - f b^2 is not a constant times
a square, the sum of χ(a(z) + b(z) w) over the points with w ≠ 0 is O(√p). -/
theorem abs_sum_chi_cover_le (hp : p ≠ 2) (hf : Odd f.natDegree) {a b : (ZMod p)[X]}
    (hN : ¬IsConstSq (a ^ 2 - f * b ^ 2)) :
    |((∑ c : ZMod p × ZMod p with c.2 ≠ 0 ∧ c.2 ^ 2 = f.eval c.1,
        quadraticChar (ZMod p) (a.eval c.1 + b.eval c.1 * c.2) : ℤ) : ℝ)|
      ≤ 8 * (((a ^ 2 - f * b ^ 2).natDegree : ℝ) + 3 * f.natDegree + 2) * √(p : ℝ) := by
  have e : (⟨a, b⟩ : Fn f).norm = a ^ 2 - f * b ^ 2 := norm_eq _
  rw [← e] at hN ⊢
  refine le_of_eq_of_le (congrArg _ (congrArg _ (Eq.symm ?_))) (abs_sum_coverPt_le hp hf hN)
  exact sum_bij (fun c _ => c.1) (fun c _ => mem_filter.2 ⟨mem_univ _, c.2⟩) (fun _ _ _ _ => Subtype.ext)
    (fun c hc => ⟨⟨c, (mem_filter.1 hc).2⟩, mem_univ _, rfl⟩) fun _ _ => rfl

end HashToGroup.Proof.Stepanov
