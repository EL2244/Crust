import NodeHiding.PotentialChainRule
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law
/-- by induction on the number of groups -/
theorem sweep_pi : ∀ (n : ℕ) {Ω' : Type} {Ω V : Fin n → Type} [∀ i, Finite (V i)] [∀ i, Nonempty (V i)]
    (μ' : Law Ω') (μ : ∀ i, Law (Ω i)) (φ : ∀ i, Ω' → (∀ j, Ω j) → V i),
    (∀ i o x x', (∀ j ≤ i, x j = x' j) → φ i o x = φ i o x') →
    (∀ i o x, (μ i).map (fun t => φ i o (Function.update x i t)) = unif (V i)) →
    (μ'.bind fun o => (pi μ).map fun x i => φ i o x) = unif (∀ i, V i) := by
  intro n Ω' Ω V _ _ μ' μ φ h1 h2
  rw [← bind_const μ' (unif (∀ i, V i))]
  refine congrArg _ (funext fun o => ?_)
  rw [← pi_unif]
  ext v
  have key : ∀ k ≤ n, ((pi μ).E fun x => ∏ i : Fin n, if (i : ℕ) < k then (if φ i o x = v i then (1:ℝ) else 0) else 1)
      = ∏ i : Fin n, if (i : ℕ) < k then (unif (V i)).w (v i) else 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      let i₀ : Fin n := ⟨k, hk⟩
      have sp : ∀ g : Fin n → ℝ, (∏ i : Fin n, if (i : ℕ) < k + 1 then g i else 1)
          = (∏ i : Fin n, if (i : ℕ) < k then g i else 1) * g i₀ := fun g => by
        rw [← mul_prod_erase _ _ (mem_univ i₀), ← mul_prod_erase univ (fun i : Fin n => if (i : ℕ) < k then g i else 1) (mem_univ i₀)]
        simp only [i₀, lt_irrefl, Nat.lt_succ_self, if_true, if_false, one_mul]
        rw [mul_comm]
        refine congrArg (· * _) (prod_congr rfl fun i hi => ?_)
        have : (i : ℕ) ≠ k := fun e => ne_of_mem_erase hi (Fin.ext e)
        simp only [show (i : ℕ) < k + 1 ↔ (i : ℕ) < k by omega]
      simp only [sp]
      rw [← ih (by omega), resample μ (fun i => i ≠ i₀), ← E_mul']
      refine E_congr _ fun x => ?_
      have u : ∀ y : ∀ j, Ω j, (fun i => @ite _ (i ≠ i₀) (propDecidable _) (x i) (y i)) = Function.update x i₀ (y i₀) := fun y => by
        funext i; by_cases c : i = i₀
        · subst c; simp
        · simp [c]
      have e : ∀ t, (∏ i : Fin n, if (i : ℕ) < k then (if φ i o (Function.update x i₀ t) = v i then (1:ℝ) else 0) else 1)
          = ∏ i : Fin n, if (i : ℕ) < k then (if φ i o x = v i then (1:ℝ) else 0) else 1 := fun t =>
        prod_congr rfl fun i _ => by
          split_ifs with c <;> first | rfl | (exfalso; have := h1 i o (Function.update x i₀ t) x (fun j hj =>
            Function.update_of_ne (fun e => by have : (j : ℕ) ≤ i := hj; rw [e] at this; simp only [i₀] at this; omega) _ _); simp_all)
      simp only [u, e, E_mul]
      rw [E_pi_coord μ i₀ fun t => if φ i₀ o (Function.update x i₀ t) = v i₀ then (1:ℝ) else 0, ← h2 i₀ o x, w_map]
      rfl
  have := key n le_rfl
  simp only [Fin.is_lt, if_true] at this
  rw [w_map, w_pi, ← this]
  refine E_congr _ fun x => ?_
  rw [prod_ite_zero]; simp [funext_iff]
end NodeHiding
