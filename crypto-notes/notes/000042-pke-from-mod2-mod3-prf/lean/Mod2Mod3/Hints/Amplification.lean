import Mod2Mod3.Hints.Planted
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.OneWay.XorLemma
import Shared.LinearAlgebra.Estimates

/-! # Amplifying the hardness

If the hidden bits of an instance are sometimes hard to find, then one of them is slightly hard to predict. By the XOR
lemma, the sum of this bit over many independent instances is quite hard to predict. So it is hard to find the hidden bits
of all these instances together. -/

namespace Mod2Mod3
open Complexity Cryptography

variable {Ω View : Type} [Finite Ω] [Nonempty Ω] [Bits View] {N S : ℕ}

/-- If every circuit misses N bits with probability δ > Nη, then every circuit misses a certain one of them with probability η. -/
theorem exists_unpredictable_bit {view : Ω → View} {hidden : Ω → Str N} {δ η : ℝ} (lt : N * η < δ)
    (hard : Unpredictable (law fun ω => (view ω, hidden ω)) (N * S) (1 - δ)) :
    ∃ i, Unpredictable (law fun ω => (view ω, hidden ω i)) S (1 - η) := by
  simp only [Unpredictable, pr_law] at hard ⊢
  by_contra! easy
  choose C size good using easy
  have finds := hard (fun v i => C i v) ((HasCirc.pi_const size).mono (by simp))
  have misses : ((unif Ω).pr fun ω => ¬(fun i => C i (view ω)) = hidden ω) ≤ Fintype.card (Fin N) * η := by
    simp only [funext_iff, not_forall]
    exact Law.pr_exists_le_card_mul_const _ fun i => by rw [Law.pr_not]; linarith [good i]
  rw [Law.pr_not, Fintype.card_fin] at misses
  linarith

/-- Put ν independent instances side by side. Whoever finds all their hidden bits also knows the sum of the bits number i. -/
theorem hardInstances_of_sum {Param J : Type} [Bits Param] [Finite Param] [Finite J] {ρ : Ω → Param} {hidden : Ω → Str N}
    {g : Param × Str N → Fin N → J → F2} {T ν : ℕ} {i : Fin N} {p : ℝ} (short : len Param ≤ T) (small : HasCirc g T)
    (sum : Unpredictable (xorOfCopies (law fun ω : Ω × (Fin N → F2 → J → F2) =>
      ((ρ ω.1, labelTable (g (ρ ω.1, hidden ω.1)) (hidden ω.1) ω.2), hidden ω.1 i)) ν) (ν * (S + 1)) p) :
    HardInstances (ν * N) J (ν * N * T + ν * T) S p := by
  obtain ⟨e⟩ : Nonempty (Fin (ν * N) ≃ Fin ν × Fin N) := ⟨finProdFinEquiv.symm⟩
  refine ⟨Fin ν → Ω, Fin ν → Param, inferInstance, inferInstance, inferInstance, inferInstance, fun ω h => ρ (ω h),
    fun ω q => hidden (ω (e q).1) (e q).2, fun p q => g (p.1 (e q).1, fun i => p.2 (e.symm ((e q).1, i))) (e q).2,
    ?_, ?_, fun A size => ?_⟩
  · rw [len_fun, Fintype.card_fin]
    exact le_add_left (Nat.mul_le_mul_left ν short)
  · exact (HasCirc.pi_const fun q => (IsProj.apply (e q).2).comp_circ (small.comp_proj (by fun_prop))).mono (by simp)
  let regroup : (Fin ν → Ω × (Fin N → F2 → J → F2)) ≃ (Fin ν → Ω) × (Fin (ν * N) → F2 → J → F2) :=
    { toFun ω := (fun h => (ω h).1, fun q => (ω (e q).1).2 (e q).2)
      invFun ω h := (ω.1 h, fun i => ω.2 (e.symm (h, i)))
      left_inv _ := by simp
      right_inv _ := by simp }
  refine le_trans ?_ (sum (fun v => ∑ h, A (fun h => (v h).1, fun q => (v (e q).1).2 (e q).2) (e.symm (h, i)))
    ((HasCirc.sum _ fun h _ => (IsProj.apply (e.symm (h, i))).comp_circ (size.comp_proj (by fun_prop))).mono (by simp)))
  rw [xorOfCopies, Law.iid, ← law_pi_eq_pi, law_map, pr_law, ← pr_unif_equiv regroup]
  exact Law.pr_mono _ fun ω found =>
    Finset.sum_congr rfl fun h _ => by simpa [regroup] using! congrFun found (e.symm (h, i))

/-- **Lemma 10.5.** From instances that resist with probability 1/T to instances that resist with probability 1/4. -/
theorem HardInstances.amplify {J : Type} [Finite J] {T : ℕ} (two : 2 ≤ T) (few : N ≤ T)
    (h : HardInstances N J T (T ^ 50 * (S + 1)) (1 - 1 / T)) : ∃ N' ≤ T ^ 7, HardInstances N' J (T ^ 7) S (3 / 4) := by
  obtain ⟨Ω, Param, _, _, _, _, ρ, hidden, g, short, small, hard⟩ := h
  have one : (1 : ℝ) ≤ T := by exact_mod_cast one_le_two.trans two
  -- One bit is missed with probability 1/2T², so the sum of 3T² copies of it has correlation at most 1/4 + 1/4.
  have share : N * (1 / T ^ 2 / 2 : ℝ) < 1 / T := by
    field_simp
    exact_mod_cast (by omega : N < T * 2)
  obtain ⟨i, bit⟩ := exists_unpredictable_bit share
    (S := (12 * T ^ 2) ^ 2 * (3 * T ^ 2 * (S + 1) + 1) + ((12 * T ^ 2) ^ 2 + 2) ^ 3)
    (view := fun ω : Ω × (Fin N → F2 → J → F2) => (ρ ω.1, labelTable (g (ρ ω.1, hidden ω.1)) (hidden ω.1) ω.2))
    (hidden := fun ω => hidden ω.1) fun A size => hard A (size.mono (by monomial_bound two))
  have sum := (bit.xor (by positivity) (by positivity) (3 * T ^ 2)).unpredictable
  have power : (1 - 2 * (1 / T ^ 2 / 2) : ℝ) ^ (3 * T ^ 2) ≤ 1 / 4 :=
    (Real.one_sub_pow_le_inv (by positivity) (by field_simp; nlinarith) _).trans_eq (by push_cast; field)
  have sampling : ((3 * T ^ 2 : ℕ) : ℝ) / (12 * T ^ 2 : ℕ) = 1 / 4 := by push_cast; field
  exact ⟨3 * T ^ 2 * N, by monomial_bound two,
    (hardInstances_of_sum short small sum).mono (by monomial_bound two) le_rfl (by linarith)⟩

end Mod2Mod3
