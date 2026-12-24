import WorstCaseEquivalence.Scheme.QuantumAttackers

/-!
# The scheme with fair coins

Section 5 describes algorithms as if they could sample exactly. Here the coins of the scheme are drawn to within `2 ^ (-n³)`.
Decryption is correct for all coins, and no attacker can make much of the difference.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Scheme Shared.Quantum Interactive

section
variable {n : ℕ} {E E' : Algorithms n} {δ : ℝ} (gen : Close δ E.gen E'.gen) (enc : ∀ pk μ, Close δ (E.enc pk μ) (E'.enc pk μ))

private theorem ex_mem_Icc {X : Type} (μ : Law X) {f : X → ℝ} {b : ℝ} (h : ∀ x, f x ∈ Set.Icc 0 b) : μ.ex f ∈ Set.Icc 0 b :=
  ⟨μ.const_le_ex fun x => (h x).1, μ.ex_le_const fun x => (h x).2⟩

private theorem abs_ex_sub_ex_le {X : Type} {μ ν : Law X} (close : Close δ μ ν) {f g : X → ℝ} (near : ∀ x, |f x - g x| ≤ δ)
    (bounded : ∀ x, g x ∈ Set.Icc 0 1) : |μ.ex f - ν.ex g| ≤ 2 * δ := by
  linarith [abs_sub_le (μ.ex f) (μ.ex g) (ν.ex g), μ.abs_ex_sub_le_const near,
    close.abs_ex_sub_le (fun x => (bounded x).1) fun x => (bounded x).2]

include gen enc

theorem Attacker.success_close (A : Attacker n) : |A.success E - A.success E'| ≤ 2 * δ :=
  abs_ex_sub_ex_le gen
    (fun _ => Law.abs_ex_sub_le_const _ fun _ => Law.abs_ex_sub_le_const _ fun _ =>
      (enc _ _).abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..)
    fun _ => ex_mem_Icc _ fun _ => ex_mem_Icc _ fun _ => ex_mem_Icc _ fun _ => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩

theorem QuantumAttacker.success_close {gates : Set QGate} (A : QuantumAttacker gates n) (unitary : UnitaryGates gates)
    (start : IsState A.start) : |A.success E - A.success E'| ≤ 2 * δ := by
  have total := A.sum_normSq_afterChoosing unitary start
  have within := A.guesses_mem unitary
  rw [success_eq, success_eq]
  refine abs_ex_sub_ex_le gen (fun keys => Law.abs_ex_sub_le_const _ fun b => ?_) fun keys => ex_mem_Icc _ fun b => ?_
  · rw [← Finset.sum_sub_distrib, ← one_mul δ, ← total keys.1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    rw [← sub_zero (normSq _)]
    exact (enc _ _).abs_ex_sub_le_mul (fun _ => (within ..).1) fun _ => (within ..).2
  · rw [← total keys.1]
    exact ⟨Finset.sum_nonneg fun _ _ => Law.const_le_ex _ fun _ => (within ..).1,
      Finset.sum_le_sum fun _ _ => Law.ex_le_const _ fun _ => (within ..).2⟩

end

theorem scheme_is_efficient : SchemeIsEfficient := by
  obtain ⟨keyCoins, hkeys, closeKeys⟩ :=
    PApprox.exists_sample (e := enc) (ν := fun n => unif (KeyCoins n)) (k := fun n => n ^ 3) (by ptime) (by ptime)
  obtain ⟨errors, herrors, closeErrors⟩ :=
    PApprox.exists_sample (e := enc) (ν := fun n => unif (Errors n)) (k := fun n => n ^ 3) (by ptime) (by ptime)
  refine ⟨_, isEfficient_withCoins (samplable_iff.2 hkeys) (samplable_iff.2 herrors), fun n => ?_⟩
  have gen : Close (1 / 2 ^ n ^ 3) (withCoins (keyCoins n) (errors n)).gen (withCoins (unif _) (unif _)).gen :=
    (closeKeys n).map _
  have enc (pk μ) :
      Close (1 / 2 ^ n ^ 3) ((withCoins (keyCoins n) (errors n)).enc pk μ) ((withCoins (unif _) (unif _)).enc pk μ) :=
    (closeErrors n).map _
  rw [withCoins_unif] at gen enc
  rw [← mul_one_div 2]
  exact ⟨gen, enc, rfl, correct_withCoins _ _, Attacker.success_close gen enc, fun _ => QuantumAttacker.success_close gen enc⟩

end WorstCaseEquivalence
