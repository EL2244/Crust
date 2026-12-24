import Mathlib
open Finset
namespace LaneReading
open Classical in
lemma hyper {F T : Type*} [Field F] [Fintype F] [Fintype T] (D : T → F) (hD : D ≠ 0) :
    (univ.filter fun ρ : T → F => ∑ t, ρ t * D t = 0).card * Fintype.card F ≤ Fintype.card (T → F) := by
  obtain ⟨t0, h0⟩ := Function.ne_iff.1 hD
  rw [← card_univ (α := F), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => p.1 + Pi.single t0 p.2) (fun _ _ => by simp) ?_
  rintro ⟨ρ, c⟩ h1 ⟨ρ', c'⟩ h2 e
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_setOf_eq] at h1 h2
  have e2 := congrArg (fun z : T → F => ∑ t, z t * D t) e
  simp only [Pi.add_apply, add_mul, sum_add_distrib, h1.1, h2.1, Pi.single_apply, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, zero_add] at e2
  have : c = c' := mul_right_cancel₀ h0 e2
  subst this
  exact Prod.ext (add_right_cancel e) rfl

open Classical in
/-- **Uniform world.**  Key = M + pay ρ, M uniform in a finite group, ρ uniform; the prover is
any kernel w(key, c) ≥ 0; acc and De read (key, c) only.  Weight(acc, De ≠ 0, ρ·De(j) = 0 ∀ j) · |F| ≤
weight(acc, De ≠ 0), BOTH in the uniform world. -/
theorem hidden_batch_uniform {F T J Mx Cn : Type*} [Field F] [Fintype F] [Fintype T] [AddCommGroup Mx] [Fintype Mx]
    [Fintype Cn] (pay : (T → F) → Mx) (w : Mx → Cn → ℝ) (w0 : ∀ M c, 0 ≤ w M c)
    (acc : Mx → Cn → Prop) (De : Mx → Cn → J → T → F) :
    (∑ ρ : T → F, ∑ M, ∑ c, if acc (M + pay ρ) c ∧ De (M + pay ρ) c ≠ 0 ∧
        ∀ j, ∑ t, ρ t * De (M + pay ρ) c j t = 0 then w (M + pay ρ) c else 0) * Fintype.card F ≤
      Fintype.card (T → F) * ∑ M, ∑ c, if acc M c ∧ De M c ≠ 0 then w M c else 0 := by
  have sh : ∀ ρ : T → F, (∑ M, ∑ c, if acc (M + pay ρ) c ∧ De (M + pay ρ) c ≠ 0 ∧
        ∀ j, ∑ t, ρ t * De (M + pay ρ) c j t = 0 then w (M + pay ρ) c else 0) =
      ∑ M, ∑ c, if acc M c ∧ De M c ≠ 0 ∧ ∀ j, ∑ t, ρ t * De M c j t = 0 then w M c else 0 := fun ρ =>
    Equiv.sum_comp (Equiv.addRight (pay ρ)) fun M => ∑ c,
      if acc M c ∧ De M c ≠ 0 ∧ ∀ j, ∑ t, ρ t * De M c j t = 0 then w M c else 0
  simp only [sh]
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun M _ => ?_
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_le_sum fun c _ => ?_
  split_ifs with h
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h.2
    have k : (((univ.filter fun ρ : T → F => ∑ t, ρ t * De M c j t = 0).card : ℝ)) * Fintype.card F ≤
        Fintype.card (T → F) := by exact_mod_cast hyper _ hj
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_right_comm]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ k) (w0 M c)
    gcongr with ρ _
    exact fun h => h.2.2 j
  · have : ∀ P : Prop, ¬ (acc M c ∧ De M c ≠ 0 ∧ P) := fun P hp => h ⟨hp.1, hp.2.1⟩
    simp [this]

end LaneReading
#print axioms LaneReading.hidden_batch_uniform
