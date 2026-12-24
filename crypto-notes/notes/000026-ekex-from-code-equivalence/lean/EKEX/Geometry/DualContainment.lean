import EKEX.Geometry.Containment
import Shared.LinearAlgebra.Estimates

/-! # The dual of a random code contains a given space as if it were any subspace

Self-orthogonality matters only if the space meets the code itself, and that is far less likely still. -/

noncomputable section
namespace EKEX.Geometry
open Finset LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {h : ℕ} {W X : Code p I} {x z : I → ZMod p}

open Classical in
theorem dim_sup_line_inf (n : z ∉ W) (X : Code p I) :
    dim ((W ⊔ line z) ⊓ X) = dim (W ⊓ X) + if z ∈ W ⊔ X then 1 else 0 := by
  have a := dim_sup (W ⊔ line z) X
  have b := dim_sup W X
  rw [dim_sup_line n, sup_right_comm] at a
  split
  · next m => rw [sup_eq_left.2 (line_le.2 m)] at a; omega
  · next m => rw [dim_sup_line m] at a; omega

theorem abs_num_like_dual_le (long : 2 * (W.dim + X.dim) + 130 ≤ Fintype.card I) (a : z - x ∈ W.dual) (b : z ∈ X.dual) :
    |(num fun y => Like W x y ∧ y ∈ X.dual) - p ^ dim (W ⊓ X) / p ^ X.dim * (p ^ W.dual.dim / p)| ≤
      2 * tiny * (p ^ dim (W ⊓ X) / p ^ X.dim * (p ^ W.dual.dim / p)) := by
  have q := p_pos (p := p)
  have := dim_sup W X; have := dim_add_dim_dual W; have := dim_add_dim_dual (W ⊔ X)
  have e : (p : ℝ) ^ dim (W ⊓ X) / p ^ X.dim * (p ^ W.dual.dim / p) = p ^ (dual (W ⊔ X)).dim / p := by
    rw [div_mul_div_comm, ← pow_add, show dim (W ⊓ X) + W.dual.dim = X.dim + (dual (W ⊔ X)).dim by omega, pow_add,
      mul_div_mul_left _ _ (by positivity)]
  rw [e, num_congr (Q := fun y => y - z ∈ dual (W ⊔ X) ∧ y ⬝ᵥ y = x ⬝ᵥ x ∧ y ∉ W) fun y => ?_]
  · exact abs_num_norm_outside_le le_sup_left (by omega) z _
  rw [dual_sup, Submodule.mem_inf, X.dual.sub_mem_iff_left b, ← W.dual.add_mem_iff_left (x := y - z) a,
    sub_add_sub_cancel, Like]
  exact and_right_comm

theorem pr_smul_mem_dual_le (n : x ∉ W) (long : 2 * (W.dim + X.dim) + 130 ≤ Fintype.card I) :
    ((fixing W).pr fun g => g • x ∈ X.dual) ≤ (1 + 5 * tiny) * (p ^ dim (W ⊓ X) / p ^ X.dim) := by
  have q := p_pos (p := p); have t0 := tiny_pos; have t1 := tiny_le
  rw [pr_smul_vector n (· ∈ X.dual)]
  by_cases ex : ∃ z, Like W x z ∧ z ∈ X.dual
  case neg => rw [num_false (not_exists.1 ex), zero_div]; positivity
  obtain ⟨z, l, m⟩ := ex
  have a := (abs_le.1 (abs_num_like_dual_le long l.1 m)).2
  have b := (abs_le.1 (abs_num_like_le (W := W) (by omega) x)).1
  have M0 : (0 : ℝ) < p ^ W.dual.dim / p := by positivity
  have r0 : (0 : ℝ) < p ^ dim (W ⊓ X) / p ^ X.dim := by positivity
  rw [div_le_iff₀ (num_pos ⟨z, l⟩)]
  generalize (p : ℝ) ^ W.dual.dim / p = M at *; generalize (p : ℝ) ^ dim (W ⊓ X) / p ^ X.dim = r at *
  calc _ ≤ (1 + 2 * tiny) * (r * M) := by linarith
    _ ≤ (1 + 5 * tiny) * (1 - 2 * tiny) * (r * M) := mul_le_mul_of_nonneg_right (by nlinarith only [t0, t1]) (by positivity)
    _ = (1 + 5 * tiny) * r * ((1 - 2 * tiny) * M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem le_pr_smul_mem_dual (n : x ∉ W) (long : 2 * (W.dim + X.dim) + 130 ≤ Fintype.card I) (apart : dim (W ⊓ X) = 0) :
    (1 - 4 * tiny) / p ^ X.dim ≤ (fixing W).pr fun g => g • x ∈ X.dual := by
  have q := p_pos (p := p); have t0 := tiny_pos; have t1 := tiny_le
  obtain ⟨w, mw, z, m, e⟩ := Submodule.mem_sup.1 (show x ∈ W.dual ⊔ X.dual by
    rw [← dual_inf, eq_bot_of_dim apart, dual_bot]; trivial)
  have a := (abs_le.1 (abs_num_like_dual_le (x := x) long (by rw [← e, sub_add_cancel_right]; exact neg_mem mw) m)).1
  have b := (abs_le.1 (abs_num_like_le (W := W) (by omega) x)).2
  rw [apart, pow_zero] at a
  have M0 : (0 : ℝ) < p ^ W.dual.dim / p := by positivity
  have r0 : (0 : ℝ) < 1 / p ^ X.dim := by positivity
  rw [pr_smul_vector n (· ∈ X.dual), le_div_iff₀ (num_pos ⟨x, by simp, rfl, n⟩), div_eq_mul_one_div]
  generalize (p : ℝ) ^ W.dual.dim / p = M at *; generalize 1 / (p : ℝ) ^ X.dim = r at *
  calc _ ≤ (1 - 4 * tiny) * r * ((1 + 2 * tiny) * M) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) r0.le)
    _ = (1 - 4 * tiny) * (1 + 2 * tiny) * (r * M) := by ring
    _ ≤ (1 - 2 * tiny) * (r * M) := mul_le_mul_of_nonneg_right (by nlinarith only [t0]) (by positivity)
    _ ≤ _ := by linarith

theorem pr_smul_mem_sup_le {k : ℕ} (n : x ∉ W) (long : 2 * (W.dim + X.dim) + k + 130 ≤ Fintype.card I) :
    p ^ k * ((fixing W).pr fun g => g • x ∈ W ⊔ X) ≤ 2 * tiny / p ^ X.dim := by
  have q := p_pos (p := p); have := dim_sup W X
  have a := p_pow_le_tiny (p := p) (a := dim (W ⊔ X) + W.dim + 1 + k + X.dim) (b := Fintype.card I) (by omega)
  rw [← div_le_iff₀ (by positivity)] at a
  refine (mul_le_mul_of_nonneg_left (pr_smul_mem_le n (by omega) _) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul (show (1.01 : ℝ) ≤ 2 by norm_num) a (by positivity) (by norm_num))
  simp only [pow_add]; ring

open Classical in
/-- The upper bound, with a weight on the codes that meet `W`, since they make the later vectors more likely. -/
theorem ex_le_dual_le (W : Code p I) (k : ℕ) (long : 2 * (W.dim + k + h) + 130 ≤ Fintype.card I) :
    ((randomCode p I h).ex fun X => if W ≤ X.dual then ((p : ℝ) ^ k) ^ dim (W ⊓ X) else 0) ≤
      ((1 + 7 * tiny) / p ^ h) ^ W.dim := by
  have q := p_pos (p := p); have t0 := tiny_pos
  induction W using induction_on_lines generalizing k with
  | bot => exact Law.ex_le_const _ fun X => by rw [ite_eq_left bot_le, bot_inf_eq, dim_bot, pow_zero, pow_zero]
  | step W x n ih =>
    rw [dim_sup_line n] at long ⊢
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (ih (k + 1) (by omega)) (by positivity)).trans_eq (pow_succ ..).symm)
    rw [← Law.ex_mul_const, ex_sup_line (fun W X => if W ≤ X.dual then ((p : ℝ) ^ k) ^ dim (W ⊓ X) else 0)
      fun g W X => by rw [← smul_inf, dim_smul, ← smul_dual]; exact if_congr smul_le_smul_code rfl rfl]
    refine Law.ex_mono_support _ fun X m => ?_
    obtain rfl := ((mem_support_randomCode (by omega)).1 m).2
    by_cases le : W ≤ X.dual
    case neg => exact Law.ex_le_const _ fun g => by rw [ite_eq_right le, ite_eq_right fun t => le (le_sup_left.trans t), zero_mul]
    have a := pr_smul_mem_dual_le (X := X) n (by omega)
    have b := (pr_smul_mem_sup_le (X := X) (k := k) n (by omega)).trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by simpa using p_pow_le (p := p) (Nat.zero_le (dim (W ⊓ X))) :
        (1 : ℝ) ≤ p ^ dim (W ⊓ X))) (by positivity))
    calc _ ≤ (fixing W).ex fun g => ((p : ℝ) ^ k) ^ dim (W ⊓ X) *
          ((if g • x ∈ X.dual then 1 else 0) + p ^ k * if g • x ∈ W ⊔ X then 1 else 0) := by
          refine Law.ex_mono_support _ fun g m => ?_
          by_cases t : W ⊔ line (g • x) ≤ X.dual
          case neg => rw [ite_eq_right t]; split_ifs <;> positivity
          rw [ite_eq_left t, ite_eq_left (t (self_mem_sup_line W (g • x))), dim_sup_line_inf (mt (mem_support_fixing.1 m).smul_mem_iff.1 n),
            pow_add]
          exact mul_le_mul_of_nonneg_left (by split <;> simp) (by positivity)
      _ ≤ ((p : ℝ) ^ k) ^ dim (W ⊓ X) *
          ((1 + 5 * tiny) * (p ^ dim (W ⊓ X) / p ^ X.dim) + 2 * tiny * p ^ dim (W ⊓ X) / p ^ X.dim) := by
          rw [Law.ex_const_mul, Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq]
          exact mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)
      _ = _ := by rw [ite_eq_left le, pow_succ, mul_pow]; ring

theorem le_pr_le_dual (W : Code p I) (long : 2 * (W.dim + h) + 130 ≤ Fintype.card I) :
    ((1 - 6 * tiny) / p ^ h) ^ W.dim ≤ (randomCode p I h).pr fun X => W ≤ X.dual ∧ dim (W ⊓ X) = 0 := by
  classical
  have q := p_pos (p := p); have t1 := tiny_le
  induction W using induction_on_lines with
  | bot => rw [dim_bot, pow_zero, Law.pr_eq_one _ fun X => ⟨bot_le, by rw [bot_inf_eq, dim_bot]⟩]
  | step W x n ih =>
    rw [dim_sup_line n] at long ⊢
    refine ((pow_succ ..).trans_le (mul_le_mul_of_nonneg_right (ih (by omega))
      (div_nonneg (by linarith) (by positivity)))).trans ?_
    rw [Law.pr_eq, Law.pr_eq, ← Law.ex_mul_const, ex_sup_line (fun W X => if W ≤ X.dual ∧ dim (W ⊓ X) = 0 then 1 else 0)
      fun g W X => if_congr (by rw [← smul_inf, dim_smul, ← smul_dual, smul_le_smul_code]) rfl rfl]
    refine Law.ex_mono_support _ fun X m => ?_
    obtain rfl := ((mem_support_randomCode (by omega)).1 m).2
    rw [← Law.pr_eq]
    split
    case isFalse => rw [zero_mul]; exact Law.pr_nonneg ..
    next t =>
    have a := le_pr_smul_mem_dual (X := X) n (by omega) t.2
    have b := pr_smul_mem_sup_le (X := X) (k := 0) n (by omega)
    have c := ((fixing W).pr_mono_support (E := fun g => g • x ∈ X.dual)
      (F := fun g => g • x ∈ W ⊔ X ∨ W ⊔ line (g • x) ≤ X.dual ∧ dim ((W ⊔ line (g • x)) ⊓ X) = 0) fun g m k =>
        or_iff_not_imp_left.2 fun o => ⟨sup_le t.1 (line_le.2 k), by
          rw [dim_sup_line_inf (mt Submodule.mem_sup_left o), t.2, ite_eq_right o]⟩).trans (Law.pr_or_le ..)
    rw [pow_zero, one_mul] at b
    rw [show (1 - 6 * tiny) / p ^ X.dim = (1 - 4 * tiny) / p ^ X.dim - 2 * tiny / p ^ X.dim by ring]
    linarith

/-- **A space of dimension `j` lies in the dual of a random code with probability `p ^ (-h j)`,** up to a negligible factor. -/
theorem abs_pr_le_dual (W : Code p I) (long : 2 * (W.dim + h) + 130 ≤ Fintype.card I) (small : W.dim ≤ 2 ^ 20) :
    |((randomCode p I h).pr fun X => W ≤ X.dual) * p ^ (h * W.dim) - 1| ≤ negligible := by
  have q := p_pos (p := p); have t0 := tiny_pos; have t1 := tiny_le
  have lo := (le_pr_le_dual W long).trans (Law.pr_mono _ fun _ k => k.1)
  have hi := le_trans (Law.pr_le_ex (E := fun X : Code p I => W ≤ X.dual) _ (fun _ => by split <;> positivity)
    fun X k => by simp [k]) (ex_le_dual_le W 0 long)
  rw [div_pow, ← pow_mul] at lo hi
  rw [div_le_iff₀ (by positivity)] at lo; rw [le_div_iff₀ (by positivity)] at hi
  have s : W.dim * tiny ≤ 2 ^ 20 * tiny := mul_le_mul_of_nonneg_right (by exact_mod_cast small) t0.le
  have down := one_add_mul_le_pow (a := -(6 * tiny)) (by linarith) W.dim
  rw [← sub_eq_add_neg] at down
  have up := Real.one_add_pow_le_one_add_two_mul (x := 7 * tiny) (n := W.dim) (by positivity) (by linarith)
  have e : negligible = 2 ^ 30 * tiny := by rw [tiny]; ring
  exact abs_le.2 ⟨by linarith, by linarith⟩

end EKEX.Geometry
