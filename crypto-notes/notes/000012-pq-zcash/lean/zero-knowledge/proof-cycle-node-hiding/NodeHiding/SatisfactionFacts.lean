import NodeHiding.NodeToyFamily
import NodeHiding.PointIdealLaw
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
namespace Toy
variable {K F Z : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) {e : ℕ} (b : Module.Basis (Fin 3) K F)
theorem ww_eq (x v s r) : ww (circ b) (table b x v) s r = if r = 0 ∧ s < 3 then v s else 0 := by
  unfold ww ip tot circ
  split_ifs with h
  · rw [sum_eq_single (65 + s) (fun u _ hu => sum_eq_zero fun j _ => by simp only [hu, and_false, if_false, zero_mul])
      (fun c => absurd (mem_range.mpr (by omega)) c), ← sum_subset (range_subset_range.mpr (by norm_num : 3 ≤ 256))
      (fun j _ hj => by simp only [nat, dif_neg (mt mem_range.mpr hj), ite_self, zero_mul]), sum_range]
    conv_rhs => rw [← b.sum_repr (v s)]
    refine sum_congr rfl fun j _ => ?_
    simp only [h.1, h.2, and_self, if_true, table, nat, j.2, dif_pos, Fin.eta]
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, Algebra.smul_def, mul_comm]
  · exact sum_eq_zero fun u _ => sum_eq_zero fun j _ => by
      simp only [if_neg (fun c : r = 0 ∧ s < 3 ∧ u = 65 + s => h ⟨c.1, c.2.1⟩), zero_mul]

theorem sat_iff (x v) : Sat S (circ b) x (table b x v) ↔ v 0 * v 1 = v 2 := by
  refine ⟨fun h => by simpa [ww_eq] using h.mul 0 (by norm_num), fun h => ⟨fun u j c => ?_, fun u _ i _ j _ => ?_,
    fun r _ => ?_, fun r _ => by simp [ww_eq], fun r _ => ?_, fun i => by simp [table, nat]⟩⟩
  · simp only [table, nat]; split_ifs <;> first | rfl | omega
  · simp only [circ, app, Pi.zero_apply, zero_mul, sum_const_zero]
  · simp only [ww_eq]; by_cases c : r = 0 <;> simp [c, h]
  · simp only [ww_eq]
    rw [if_neg (by omega)]
    exact sum_eq_zero fun i _ => by rw [if_neg (by omega), zero_mul]

theorem zsc (R₀ : Reg K F Bool K F (K × K) Z e) (hn h) : (node b R₀ hn h).ZSC S := by
  refine ⟨fun _ _ s r u j c => if_neg (by omega), ?_, fun st inp d _ c =>
    (sat_iff S b ((reg R₀ hn).pub st inp d) (vals (reg R₀ hn) st inp d)).mpr (c ())⟩
  rintro ⟨_ | _, r⟩ inp d s - - c
  · have : r = inp.2.1 * inp.2.2 := c
    simp [node, vals, this]
  · exact c
end Toy

theorem not_kl_ret {A : Type} [Finite A] [Nonempty A] (h : 3 ≤ Nat.card A) (a : A) : ¬ KLle (ret a) (unif A) 1 := fun k => by
  have := k.2
  rw [E_ret, w_unif, w_eq, E_ret, if_pos rfl, one_div, inv_inv, Real.log_le_iff_le_exp (by positivity)] at this
  have b : (3 : ℝ) ≤ Nat.card A := by exact_mod_cast h
  have := Real.exp_one_lt_d9
  linarith
end NodeHiding
