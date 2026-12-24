import Vrf.Lattice.Proof.Streams.Main
import Vrf.Math.Planted
import Vrf.Math.UnifHom
import Common.Tools.GaussVec
/-! # Uniform rows modulo a power of two rarely share a kernel vector -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Vrf.Math Matrix
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q e n : ℕ}

theorem mean_kernel {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] (φ : G →+ H) {a : G} (h : φ a ≠ 0) :
    mean (unif G) (fun x => ind (φ x = 0)) ≤ 2⁻¹ := by
  have s := mean_unif_equiv (Equiv.addRight a) fun x => ind (φ x = 0)
  have : mean (unif G) (fun x => ind (φ x = 0)) + mean (unif G) (fun x => ind (φ x = 0)) ≤ 1 := by
    nth_rw 1 [← s]
    rw [← mean_add]
    refine mean_le _ fun x _ => ?_
    by_cases z : φ x = 0
    · simp [ind, z, h]
    · rw [ind_neg z, add_zero]; exact ind_le_one _
  rw [← two_mul] at this
  exact ENNReal.le_inv_iff_mul_le.2 (by rwa [mul_comm])
/-- A nonzero kernel vector has a nonzero multiple of order two. -/
theorem order_two {V W : Type} [AddCommGroup V] [AddCommGroup W] (φ : V →+ W) :
    ∀ (j : ℕ) (d : V), 2 ^ j • d = 0 → d ≠ 0 → φ d = 0 → ∃ d, d ≠ 0 ∧ 2 • d = 0 ∧ φ d = 0
  | 0, d, z, h, _ => absurd (by simpa using z) h
  | j + 1, d, z, h, k => by
    by_cases t : 2 • d = 0
    exacts [⟨d, h, t, k⟩, order_two φ j (2 • d) (by rw [← mul_nsmul', ← pow_succ, z]) t (by rw [map_nsmul, k, nsmul_zero])]
/-- The union bound over the nonzero vectors modulo 2. -/
theorem mean_deficient [NeZero q] (hq : q = 2 ^ e) : mean (each n fun _ => unif (ι → ZMod q)) (fun M => ind (∃ d, d ≠ 0 ∧ of M *ᵥ d = 0)) ≤
    2 ^ Fintype.card ι * 2⁻¹ ^ n := by
  subst hq
  let v (δ : ι → Bool) (j : ι) : ZMod (2 ^ e) := if δ j then (2 ^ e / 2 : ℕ) else 0
  refine (mean_mono _ (g' := fun M => ind (∃ δ, v δ ≠ 0 ∧ of M *ᵥ v δ = 0)) fun M _ => ind_mono fun ⟨d, h, k⟩ => ?_).trans
    ((mean_exists_le (ε := 2⁻¹ ^ n) _ fun δ => ?_).trans_eq (by simp))
  · obtain ⟨d, h, t, k⟩ := order_two (of M).mulVecLin.toAddMonoidHom e d (funext fun j => by
      simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]) h k
    have : v (fun j => d j ≠ 0) = d := funext fun j => by
      by_cases z : d j = 0
      · simp [v, z]
      have := ((ZMod.neg_eq_self_iff (d j)).1 (neg_eq_of_add_eq_zero_left ((two_nsmul _).symm.trans (congrFun t j)))).resolve_left z
      simp only [v, ne_eq, z, not_false_eq_true, decide_true, if_true]
      rw [show 2 ^ e / 2 = (d j).val by omega, ZMod.natCast_zmod_val]
    exact ⟨_, this.symm ▸ h, this.symm ▸ k⟩
  by_cases z : v δ = 0
  · simp [z, ind]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 z
  have one := mean_kernel (AddMonoidHom.mk' (· ⬝ᵥ v δ) fun _ _ => add_dotProduct ..) (a := Pi.single j 1) (by simpa using hj)
  refine (mean_mono _ (g' := fun M => ∏ i, ind (M i ⬝ᵥ v δ = 0)) fun M _ => ?_).trans ?_
  · by_cases k : of M *ᵥ v δ = 0
    · exact (ind_le_one _).trans_eq (Finset.prod_eq_one fun i _ => ind_pos (congrFun k i)).symm
    · simp [ind, k]
  · rw [Gauss.mean_each_prod (fun _ => unif _) fun _ r => ind (r ⬝ᵥ v δ = 0), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left' one n
end Vrf.Lattice.Witness
