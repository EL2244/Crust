import BlockCiphers.SecretSBoxes.Notions
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CheckingCandidateKeys

/-! A function of a sum of lookups is a sum of products of lookups. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical
open KeySearch (pbm pbu pbl pbp pbs)

section
variable {I B : Type} [Fintype I] [Fintype B]
theorem df_ind (G : (B → F2) → F2) (a : B → F2) : G a = ∑ v, G v * ∏ t, (a t + (1 + v t)) := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun v _ ne => ?_]
  · rw [Finset.prod_eq_one fun t _ => (show ∀ x : F2, x + (1 + x) = 1 by decide) _, mul_one]
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 ne
    rw [Finset.prod_eq_zero (Finset.mem_univ t) ((show ∀ x y : F2, y ≠ x → x + (1 + y) = 0 by decide) _ _ ht), mul_zero]
def dfT (i₀ : I) (G : (B → F2) → F2) (v : B → F2) (σ : B → I) (i : I) (y : B → F2) : F2 :=
  (if i = i₀ then G v else 1) * ∏ t, if σ t = i then y t + (if i = i₀ then 1 + v t else 0) else 1
theorem df_mul (i₀ : I) (G : (B → F2) → F2) (Y : I → B → F2) : G (∑ i, Y i) = ∑ v, ∑ σ : B → I, ∏ i, dfT i₀ G v σ i (Y i) := by
  rw [df_ind G]
  refine Finset.sum_congr rfl fun v _ => ?_
  have a (t : B) : (∑ i, Y i) t + (1 + v t) = ∑ i, (Y i t + if i = i₀ then 1 + v t else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_apply, Fintype.sum_eq_single i₀ fun i ne => ite_eq_right ne, ite_eq_left rfl]
  rw [Finset.prod_congr rfl fun t _ => a t, Fintype.prod_sum (κ := fun _ : B => I), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold dfT
  rw [Finset.prod_mul_distrib, Fintype.prod_eq_single i₀ fun i ne => ite_eq_right ne, ite_eq_left rfl, Finset.prod_comm]
  refine congrArg _ (Finset.prod_congr rfl fun t _ => ?_)
  rw [Fintype.prod_eq_single (σ t) fun i ne => ite_eq_right ne.symm, ite_eq_left rfl]
end

theorem sumOfProductsStep : SumOfProductsStep := fun Ky I B H _ _ _ _ u κ h G W hI hH => by
  obtain ⟨i₀⟩ : Nonempty I := inferInstance
  let e := (Fintype.equivFin I).symm
  refine ⟨H × (B → F2) × (B → I), inferInstance, u, fun p _ a => p (e a),
    fun k q a x => dfT i₀ (G k q.1) q.2.1 q.2.2 (e a) (W k q.1 (e a) x), ?_, by omega, IsProj.hasCirc (by fun_prop), fun k p => ?_⟩
  · have c : Fintype.card F2 = 2 := by simp
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, c]
    have x := Nat.pow_le_pow_left hI (Fintype.card B)
    rw [← pow_mul, Nat.mul_comm] at x
    exact pbu _ (pbm hH (pbm le_rfl x)) (by rw [Nat.mul_succ]; omega)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Fintype.sum_prod_type, df_mul i₀ (G k η)]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun σ _ => (e.prod_comp fun i => dfT i₀ (G k η) v σ i (W k η i (p i))).symm

end BlockCiphers.SecretSBoxes
