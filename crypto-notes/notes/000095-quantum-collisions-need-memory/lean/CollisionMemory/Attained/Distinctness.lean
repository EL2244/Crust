import CollisionMemory.Attained.Statements
import CollisionMemory.Attained.Walk
import Shared.Probability.Birthday

/-!
# The walk attains the curves for element distinctness and double encryption

Both problems look for a pair: two positions with the same value, or two keys that meet in the middle.
-/

noncomputable section
namespace CollisionMemory
open Finset Function

/-- **Ambainis's algorithm for element distinctness.** -/
theorem distinctness_attained : DistinctnessAttained := by
  refine ⟨10 ^ 8, fun M N s two_le range s_pos cube => ?_⟩
  have walk := separable_of_pairs (id : Fin N → Fin N) (yes := fun f => ∃ p, IsCollision f p) (no := Injective) two_le range
    (Fintype.card_fin N).le s_pos cube fun f ⟨p, ne, same⟩ =>
      ⟨p.1, p.2, fun g injective first second => ne (injective (first.symm.trans (same.trans second)))⟩
  obtain ⟨A, within, noRecord, yes, no⟩ := walk.mono (S' := 10 ^ 8 * s * Real.logb 2 N)
    (by linarith [mul_nonneg (s.cast_nonneg : (0 : ℝ) ≤ s) (Real.logb_natCast_nonneg one_le_two N)])
  exact ⟨A, within, noRecord, fun f hf => le_trans (by norm_num) (yes f hf), fun f hf => (no f hf).trans (by norm_num)⟩

/-- Some pair of keys encrypts the plaintexts `x` as `ϖ` does. -/
def Explains {Key Block ι : Type} (x : ι → Block) (ϖ : Equiv.Perm Block) (E : Key → Equiv.Perm Block) : Prop :=
  ∃ k : Key × Key, ∀ i, ϖ (x i) = E k.2 (E k.1 (x i))

/-- With three plaintexts, a random permutation is seldom explained. -/
theorem pr_explains_le {M n : ℕ} (large : 16 ≤ M) (blocks : M ≤ n) {x : Fin 3 → Fin n} (distinct : Injective x)
    (E : Fin M → Equiv.Perm (Fin n)) : (unif (Equiv.Perm (Fin n))).pr (Explains x · E) ≤ 1 / 2 := by
  have each (k : Fin M × Fin M) : (unif (Equiv.Perm (Fin n))).pr (fun ϖ => ∀ i, ϖ (x i) = E k.2 (E k.1 (x i))) = _ :=
    pr_perm_forall_eq distinct ((E k.2).injective.comp ((E k.1).injective.comp distinct))
  have many : M * M * 2 ≤ n.descFactorial 3 := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    calc _ = M * 2 * (M * 1) := by ring
      _ ≤ 3 * (n - 1) * ((n - 0) * 1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  refine (Law.pr_exists_le _ _).trans ?_
  simp only [each, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.2 (Nat.descFactorial_pos.2 (by omega))) two_pos, one_mul]
  exact_mod_cast many

/-- **The meet-in-the-middle attack on double encryption.** For each key, the table holds the encryptions of three plaintexts
and the decryptions of their three ciphertexts. -/
theorem double_encryption_attained : DoubleEncryptionAttained := by
  refine ⟨10 ^ 8, fun M n s _ large blocks s_pos cube => ?_⟩
  obtain ⟨x, distinct⟩ : ∃ x : Fin 3 → Fin n, Injective x := ⟨_, Fin.castLE_injective (by omega)⟩
  have walk (ϖ : Equiv.Perm (Fin n)) :
      Separable (X := Fin M) (10 ^ 8 * M / √s) (10 ^ 8 * s * Real.logb 2 n) (Explains x ϖ) (¬Explains x ϖ ·) := by
    refine (separable_of_pairs (n := n ^ 6) (fun (π : Equiv.Perm (Fin n)) i => (π (x i), π.symm (ϖ (x i)))) (by omega)
      (blocks.trans (Nat.le_self_pow (by decide) n)) ?_ s_pos cube ?_).mono ?_
    · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
      exact le_of_eq (by ring)
    · refine fun E ⟨k, encrypts⟩ => ⟨k.1, k.2, fun E' unexplained first second => unexplained ⟨k, fun i => ?_⟩⟩
      rw [← Equiv.symm_apply_eq, ← (Prod.mk.inj (congrFun first i)).1, ← (Prod.mk.inj (congrFun second i)).2,
        Equiv.symm_apply_eq, encrypts]
    · rw [Nat.cast_pow, Real.logb_pow, Nat.cast_ofNat]
      linarith [mul_nonneg (s.cast_nonneg : (0 : ℝ) ≤ s) (Real.logb_natCast_nonneg one_le_two n)]
  choose A within noRecord yes no using walk
  refine ⟨A, fun ϖ => ⟨within ϖ, noRecord ϖ⟩, (Law.const_le_ex _ fun E => ?_).trans (le_abs_self _)⟩
  have real : (0.999 : ℝ) ≤ (unif (Fin M × Fin M)).ex fun (k₁, k₂) => (A (E k₂ * E k₁)).acceptance E :=
    Law.const_le_ex _ fun k => yes (E k.2 * E k.1) E ⟨k, fun _ => rfl⟩
  have ideal := (unif (Equiv.Perm (Fin n))).ex_le_add_pr (bad := (Explains x · E)) (by norm_num)
    (fun ϖ => (within ϖ).fits.accepts.le_one E) fun ϖ => no ϖ E
  exact le_trans (by linarith [pr_explains_le large blocks distinct E]) (sub_le_sub real ideal)

end CollisionMemory
