import EKEX.Ends.Augmenting

/-! # A commitment whose opening is an unknown parity check

After the random steps, add one last vector and guess its dot product with the parity check `z`. If all went well, the result is
a commitment to `z` on a random code. A listener that is good on average is then good from nearly every starting code. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Classical
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {a b d t : ℕ} {z : I → ZMod p} {W : Code p I} {g : Code p I → ℝ}

/-- One more isotropic vector, and a random syndrome that vanishes on `W`. -/
def crown (W : Code p I) : Law (Code p I × (I → ZMod p)) := (up W).prod (uniformOn (· ∈ W.dual))

/-- A code, and a vector that stands for its syndrome. -/
def pose (d t : ℕ) (X : Code p I) : Law (Code p I × (I → ZMod p)) := (wander d t X).bind crown

/-- The syndrome is that of `z`, and is not zero. -/
def Posed (z : I → ZMod p) (x : Code p I × (I → ZMod p)) : Prop := x.2 - z ∈ x.1.dual ∧ z ∉ x.1.dual

/-- The probability of that, less a margin. -/
def luck (p d t : ℕ) : ℝ := 0.97 * (0.999 ^ d * (0.999 / p) ^ t) / p

theorem le_ex_crown (n : z ≠ 0) (check : z ∈ W.dual) (g0 : ∀ C, 0 ≤ g C) :
    ((up W).ex fun C => if Unchecked z a C then g C else 0) / p ≤ (crown W).ex fun x => if Posed z x then g x.1 else 0 := by
  have q := p_pos (p := p)
  rw [crown, Law.ex_prod, ← Law.ex_div_const]
  refine Law.ex_mono_support _ fun C m => ?_
  rw [Law.ex_ite _ (fun y => Posed z (C, y)) (g C) 0, mul_zero, add_zero]
  split
  case isFalse => rw [zero_div]; exact mul_nonneg (Law.pr_nonneg ..) (g0 C)
  next k =>
  obtain ⟨x, -, rfl⟩ := Law.mem_support_map.1 m
  rw [← one_div_mul_eq_div, pr_uniformOn ⟨z, check⟩]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (div_le_div_of_nonneg_right (num_mono (P := fun y => y - z ∈ dual (W ⊔ line x))
    fun y l => ⟨(W.dual.sub_mem_iff_left check).1 (dual_le_dual le_sup_left l), l, fun c => n (detects_iff.1 k.2 z (self_mem_line z) c)⟩)
      (num_nonneg _))) (g0 _)
  rw [num_coset, num_mem, div_le_div_iff₀ q (by positivity), one_mul, ← pow_succ]
  exact p_pow_le (by have := dim_add_dim_dual W; have := dim_add_dim_dual (W ⊔ line x); have := dim_sup_line_le W x; omega)

/-- By how much `x` falls short of `u`, as a share of `u`, squared. -/
def shortfall (u x : ℝ) : ℝ := max (1 - x / u) 0 ^ 2

theorem shortfall_ex_le {α : Type} (μ : Law α) (u : ℝ) (f : α → ℝ) : shortfall u (μ.ex f) ≤ μ.ex fun a => shortfall u (f a) := by
  refine (pow_le_pow_left₀ (le_max_right ..) (max_le ?_ (μ.ex_nonneg _ fun a => le_max_right (1 - f a / u) 0)) 2).trans (Law.ex_sq_le ..)
  exact le_of_eq_of_le (by rw [Law.ex_sub, Law.ex_const, Law.ex_div_const]) (μ.ex_mono fun a => le_max_left (1 - f a / u) 0)

/-- **Nearly every starting code does as well as the average.** -/
theorem ex_shortfall_le {top q u : ℝ} {f : Code p I → ℝ} (n : z ≠ 0) (large : 65 ≤ b) (long : 2 * (b + d + t) + 140 ≤ Fintype.card I)
    (q0 : 1 / 2 ^ 100 ≤ q) (u0 : 0 < u) (bound : ∀ C, 0 ≤ g C ∧ g C ≤ top) (common : q * top ≤ (randomCode p I (b + t + 1)).ex g)
    (good : u ≤ (randomCode p I (b + t + 1)).ex g) (le : ∀ X, ((pose d t X).ex fun x => if Posed z x then g x.1 else 0) ≤ f X) :
    ((uniformOn (Checked z (b + d))).ex fun X => shortfall (luck p d t * u) (f X)) ≤ 1.002 * forgetting p 10 1 ^ (d + t) / q := by
  have p0 := p_pos (p := p); have qpos : 0 < q := lt_of_lt_of_le (by positivity) q0
  have top0 := (bound ⊥).1.trans (bound ⊥).2
  obtain ⟨ψ, ψ0, last, mean', var'⟩ := (smooths_last (a := b + t) n (by omega)).mean g fun C => (bound C).1
  obtain ⟨φ, φ0, first, mean, var⟩ := (smooths_wander n (by omega) long).mean ψ ψ0
  have near : 0.999 * (randomCode p I (b + t + 1)).ex g ≤ (uniformOn (Unchecked z (b + t + 1))).ex g := by
    have c : Close tiny _ (uniformOn (Unchecked z (b + t + 1))) := close_detects (by omega) (by rw [dim_line n]; omega)
    have small : tiny ≤ q / 1000 := le_trans (by unfold tiny negligible; norm_num) (div_le_div_of_nonneg_right q0 (by norm_num))
    linarith [(abs_le.1 (c.abs_ex_sub_le_mul (fun C => (bound C).1) fun C => (bound C).2)).2, mul_le_mul_of_nonneg_left small top0]
  have spread : (uniformOn (Unchecked z (b + t + 1))).variance g ≤ top * (uniformOn (Unchecked z (b + t + 1))).ex g :=
    (Law.variance_le_ex_sq ..).trans ((Law.ex_mono _ fun C => (sq _).trans_le
      (mul_le_mul_of_nonneg_right (bound C).2 (bound C).1)).trans_eq (Law.ex_const_mul ..))
  generalize (uniformOn (Unchecked z (b + t + 1))).ex g = m at *
  have m0 : 0 < m := by linarith
  have c0 := pow_pos (forgetting_pos (p := p) 10 1) (d + t)
  have each (X) (x : Checked z (b + d) X) : φ X / m ≤ f X / (luck p d t * u) := by
    have Q0 : (0 : ℝ) < 0.999 ^ d * (0.999 / p) ^ t := by positivity
    rw [luck]; generalize (0.999 : ℝ) ^ d * (0.999 / p) ^ t = Q at *
    have : 0.972 * (Q * φ X) / p ≤ f X := by
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (first X x) (by norm_num)) p0.le) (le_trans ?_ (le X))
      rw [← Law.ex_const_mul, ← Law.ex_div_const, pose, Law.ex_bind]
      refine Law.ex_mono _ fun W => ?_
      split
      · next w => exact (div_le_div_of_nonneg_right (last W w) p0.le).trans (le_ex_crown n w.2.1 fun C => (bound C).1)
      · rw [mul_zero, zero_div]; exact Law.ex_nonneg _ _ fun x => ite_nonneg (bound _).1 le_rfl
    refine (div_le_div_of_nonneg_left (φ0 X) (by positivity) (show 0.97 / 0.972 * u ≤ m by linarith)).trans
      (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this (by positivity)))
    field_simp
  calc _ ≤ (uniformOn (Checked z (b + d))).variance φ / m ^ 2 := by
        rw [Law.variance, mean, mean', ← Law.ex_div_const]
        refine Law.ex_mono_support _ fun X k => ?_
        rw [← div_pow, sub_div, div_self m0.ne', ← sq_abs]
        refine pow_le_pow_left₀ (le_max_right ..) (max_le (le_trans ?_ (neg_le_abs _)) (abs_nonneg _)) 2
        linarith [each X ((mem_support_uniformOn (exists_checked n (by omega))).1 k)]
    _ ≤ forgetting p 10 1 ^ (d + t) * (1.002 * m / q * m) / m ^ 2 :=
        div_le_div_of_nonneg_right (var.trans (mul_le_mul_of_nonneg_left ((var'.trans_eq (one_mul _)).trans (spread.trans
          (mul_le_mul_of_nonneg_right ((le_div_iff₀ qpos).2 (by linarith)) m0.le))) c0.le)) (sq_nonneg m)
    _ = _ := by field_simp

end EKEX.Ends
