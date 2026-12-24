import Vrf.Transparency.Statement.Anchored
import Common.Tools.Law
/-! # The assumption on sums can hold: inversion in place of `P` meets it with `3n/|F|` -/
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Core Polynomial ENNReal
variable {F ι : Type} [Field F]
theorem inv_sum_zeros (T : Finset ι) (a : ι → F) {i : ι} (m : i ∈ T) (h : ∀ j ∈ T, j ≠ i → a j ≠ a i) :
    {d | ∑ j ∈ T, (a j + d)⁻¹ = 0}.encard ≤ (2 * T.card : ℕ) := by
  let N : F[X] := ∑ j ∈ T, ∏ l ∈ T.erase j, (X + C (a l))
  let M : F[X] := ∏ l ∈ T, (X + C (a l))
  have deg (s : Finset ι) : (∏ l ∈ s, (X + C (a l))).natDegree ≤ s.card :=
    (natDegree_prod_le ..).trans_eq (by simp)
  have n0 : N ≠ 0 := fun e => by
    have := congrArg (eval (-a i)) e
    rw [eval_finset_sum, Finset.sum_eq_single_of_mem i m fun j _ ne => by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, m⟩) (by simp), eval_prod, eval_zero,
      Finset.prod_eq_zero_iff] at this
    obtain ⟨j, hj, e⟩ := this
    exact h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) (by simpa [neg_add_eq_zero, eq_comm] using e)
  have m0 : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => X_add_C_ne_zero _
  refine (Set.encard_le_encard (t := (N * M).roots.toFinset) fun d hd => ?_).trans ?_
  · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (mul_ne_zero n0 m0), IsRoot, eval_mul, mul_eq_zero]
    refine (Classical.em (M.eval d = 0)).elim .inr fun q => .inl ?_
    have : N.eval d = M.eval d * ∑ j ∈ T, (a j + d)⁻¹ := by
      rw [eval_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have ne : a j + d ≠ 0 := fun z => q (by rw [eval_prod]; exact Finset.prod_eq_zero hj (by simpa [add_comm] using z))
      simp only [M]
      rw [← Finset.mul_prod_erase T _ hj, eval_mul, eval_add, eval_X, eval_C, add_comm d]; field_simp
    rw [this, show ∑ j ∈ T, (a j + d)⁻¹ = 0 from hd, mul_zero]
  · rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, two_mul]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_mul_le.trans (add_le_add
      (natDegree_sum_le_of_forall_le _ _ fun j _ => (deg _).trans Finset.card_erase_le) (deg _))))
variable [Fintype F]
theorem resample (i : Fin 4) (g : (Fin 4 → F) → ℝ≥0∞) :
    mean (unif (Fin 4 → F)) g = mean (unif (Fin 4 → F)) fun v => mean (unif F) fun a => g (Function.update v i a) := by
  rw [unif_pi, mean_each_update _ i, mean_comm]
theorem images_meet {l l' : Link F} (ne : l ≠ l') : mean (unif (Fin 4 → F)) (fun γ =>
    ind (γ 0 * l.1 + γ 1 * l.2.1 + γ 2 * l.2.2 = γ 0 * l'.1 + γ 1 * l'.2.1 + γ 2 * l'.2.2)) ≤ (1 : ℕ) / Fintype.card F := by
  have one {x y : F} (h : x ≠ y) (u v : F) : mean (unif F) (fun a => ind (a * x + u = a * y + v)) ≤ (1 : ℕ) / Fintype.card F :=
    mean_unif_set {a | a * x + u = a * y + v} 1 (Set.encard_le_one_iff.2 fun a b ha hb =>
      mul_right_cancel₀ (sub_ne_zero.2 h) (by simp only [Set.mem_setOf_eq] at ha hb; linear_combination ha - hb))
  by_cases a : l.1 = l'.1; swap
  · rw [resample 0]; exact mean_le _ fun v _ => by simpa [add_assoc] using one a _ _
  by_cases b : l.2.1 = l'.2.1; swap
  · rw [resample 1]; exact mean_le _ fun v _ => by
      simpa [add_assoc, add_left_comm (v 0 * _)] using one b (v 0 * l.1 + v 2 * l.2.2) (v 0 * l'.1 + v 2 * l'.2.2)
  rw [resample 2]
  exact mean_le _ fun v _ => by
    simpa [add_comm (_ * l.2.2), add_comm (_ * l'.2.2)] using one (x := l.2.2) (y := l'.2.2) (fun e => ne (Prod.ext a (Prod.ext b e)))
      (v 0 * l.1 + v 1 * l.2.1) (v 0 * l'.1 + v 1 * l'.2.1)
theorem sums_inv {Key : Type} (E : Key → Equiv.Perm F) (cut : F → Key) (n : ℕ) :
    (⟨E, cut, (·⁻¹), .id F⟩ : Cipher Key F F).Sums n (3 * n / Fintype.card F) := by
  intro T ⟨i, m⟩ le
  let a (γ : Fin 4 → F) (l : Link F) := γ 0 * l.1 + γ 1 * l.2.1 + γ 2 * l.2.2
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have := mean_ind (unif (Fin 4 → F)) fun γ => ∑ l ∈ T, (a γ l + γ 3)⁻¹ = 0
  refine this.symm.trans_le ?_
  rw [resample 3]
  refine (mean_le_add_bad _ (g' := fun _ => (2 * T.card : ℕ) / Fintype.card F) (B := fun γ => ∃ j ∈ T.erase i, a γ j = a γ i)
    (fun _ => mean_ind_le_one ..) fun γ _ nb => ?_).trans ?_
  · simpa [a] using mean_unif_set _ _ (inv_sum_zeros T (a γ) m fun j hj ne e => nb ⟨j, Finset.mem_erase.2 ⟨ne, hj⟩, e⟩)
  · refine (add_le_add (mean_le _ fun _ _ => le_rfl) ((mean_ind_exists_le ..).trans
      (Finset.sum_le_card_nsmul _ _ _ fun j hj => images_meet (Finset.ne_of_mem_erase hj)))).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), nsmul_eq_mul, ← mul_div_assoc, ← ENNReal.add_div,
      ENNReal.ofReal_natCast, show (3 * n : ℝ) = (3 * n : ℕ) by simp, ENNReal.ofReal_natCast]
    refine ENNReal.div_le_div_right ?_ _
    have := Finset.card_erase_le (s := T) (a := i)
    exact_mod_cast (by omega : 2 * T.card + (T.erase i).card * 1 ≤ 3 * n)
end Vrf.Transparency.Anchored
