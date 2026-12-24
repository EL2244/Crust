import GoldreichFromLpn.Predicate
import GoldreichFromLpn.Reduction.RunningTime

/-!
# The reduction (Section 5)

Any balanced function that tolerates `r` errors at every input gives a reduction from sparse LPN. The steps are:

* `exists_guess`: a distribution of guesses that the errors turn into the uniform one (Lemma 5.1);
* `close_output` and `close_output_half`: one trial that accepts gives one correct output (Lemma 5.2);
* `close_algorithm`: many trials can share a pool of samples, and enough of them accept;
* `exists_machine`: all this takes polynomial time.
-/

noncomputable section
namespace GoldreichFromLpn
open Complexity Cryptography Real

variable {K k r s t : ℕ}

/-- The conclusion of Theorem 3.2 for a given predicate `P` and constant `C`. -/
def ReducesTo (k r : ℕ) (P : Str K → F2) (C : ℕ) : Prop :=
  ∃ A : ∀ n m, ℚ → Samples n (C * m) k → Law (Samples n m K), PPT (fun p : ℕ × ℕ × Binary ℚ => A p.1 p.2.1 p.2.2.val) ∧
    ∀ (n m : ℕ) [NeZero n] (η : ℚ), C ≤ n → n ≤ m → (0 : ℝ) ≤ η → (η : ℝ) ≤ 1 / C →
      let error : ℝ := C * m * η ^ (r + 1) + 3 * n * exp (-m / n)
      (∀ x, Close error ((lpnSamples k (C * m) η x).bind (A n m η)) (goldreichSamples P m x)) ∧
      Close error ((uniformSamples n (C * m) k).bind (A n m η)) (uniformSamples n m K)

/-- The three ways to fail: inexact guesses, a pool that runs out, and too few trials that accept. -/
theorem failures_le {n m : ℕ} (two : 2 ≤ n) :
    1 / 2 ^ (2 * m) + (n * (2 * exp (-m / n)) + exp (-m)) ≤ 3 * n * exp (-m / n) := by
  have two' : (2 : ℝ) ≤ n := by exact_mod_cast two
  have coins : (1 / 2 ^ (2 * m) : ℝ) ≤ exp (-m) :=
    calc _ ≤ exp (-1 / 2) ^ (2 * m) := by rw [← one_div_pow]; gcongr; linarith [add_one_le_exp (-1 / 2)]
      _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have accepted : exp (-m) ≤ exp (-m / n) :=
    exp_le_exp.2 (by rw [neg_div, neg_le_neg_iff]; exact div_le_self (Nat.cast_nonneg m) (by linarith))
  linarith [mul_le_mul_of_nonneg_right two' (exp_pos (-m / n)).le]

namespace Tolerant
variable [NeZero s] [NeZero t] (F : Tolerant t s r)

/-- A polynomial-time machine turns `C m` samples into `m` independent outputs of accepting trials. -/
theorem exists_ppt {C : ℕ} (enough : Fintype.card (Inputs t s 1) ≤ C) :
    ∃ A : ∀ n m, ℚ → Samples n (C * m) (s + 1) → Law (Samples n m (t * ((s + 1) * s))),
      PPT (fun p : ℕ × ℕ × Binary ℚ => A p.1 p.2.1 p.2.2.val) ∧
      ∀ (n m : ℕ) [NeZero n] (η : ℚ) (θ : ℝ) (x : Str n),
        minLength t s ≤ n → (0 : ℝ) ≤ η → (η : ℝ) ≤ 1 / noiseLimit t s → F.Tuned η θ →
        Close (3 * n * exp (-m / n)) ((lpnSamples (s + 1) (C * m) θ x).bind (A n m η))
          (((F.output η (lpnSample (s + 1) θ x)).iid (Fin m)).map unzip) := by
  obtain ⟨A, deal, efficient, precise⟩ := F.exists_machine enough
  refine ⟨A, efficient, fun n m _ η θ x long nonneg small tuned => ?_⟩
  have ideal := F.close_algorithm (m := m) tuned long x
  rw [Law.iid, ← Law.pi_map_comp (fun _ => lpnSample (s + 1) θ x) (deal m).injective] at ideal
  have real := Close.bind (lpnSamples (s + 1) (C * m) θ x) (precise n m η nonneg small)
  rw [lpnSamples_eq] at real ⊢
  exact (real.trans ideal).mono (failures_le (by have := terms_le long; have := NeZero.pos s; omega))

/-- **Theorem 3.2 holds for every tolerant function.** -/
theorem reducesTo : ∃ C, max (s + 1) (t * ((s + 1) * s)) ≤ C ∧ ReducesTo (s + 1) r F.predicate C := by
  obtain ⟨C, arities, inputs, length, noise, errors⟩ :
      ∃ C, max (s + 1) (t * ((s + 1) * s)) ≤ C ∧ Fintype.card (Inputs t s 1) ≤ C ∧
      minLength t s ≤ C ∧ noiseLimit t s ≤ C ∧ 2 ^ t * Fintype.card (Drawn t s) ^ (r + 1) ≤ C := by
    simp only [← max_le_iff]
    exact ⟨_, le_rfl⟩
  obtain ⟨A, efficient, close⟩ := F.exists_ppt inputs
  refine ⟨C, arities, A, efficient, fun n m _ η hn _ nonneg hη => ?_⟩
  have long := length.trans hn
  have small : (η : ℝ) ≤ 1 / noiseLimit t s := hη.trans (one_div_natCast_le (Nat.succ_pos _) noise)
  -- In both cases the errors of the `m` outputs add up.
  have total {θ x ν} (tuned : F.Tuned η θ)
      (one : Close (2 ^ t * (Fintype.card (Drawn t s) * η) ^ (r + 1)) (F.output η (lpnSample (s + 1) θ x)) ν) :
      Close (C * m * η ^ (r + 1) + 3 * n * exp (-m / n)) ((lpnSamples (s + 1) (C * m) θ x).bind (A n m η))
        ((ν.iid (Fin m)).map unzip) := by
    refine ((close n m η θ x long nonneg small tuned).trans ((one.iid (Fin m)).map unzip)).mono ?_
    have := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 errors)
      (mul_nonneg m.cast_nonneg (pow_nonneg nonneg (r + 1)))
    rw [Fintype.card_fin, mul_pow]
    push_cast at this
    linarith
  refine ⟨fun x => ?_, ?_⟩
  · rw [goldreichSamples_eq]
    exact total (F.tuned_self nonneg small) (F.close_output long nonneg small x)
  · rw [← lpnSamples_half 0, uniformSamples_eq]
    have uniform := F.close_output_half long nonneg small 0
    exact total F.tuned_half (uniform.mono (le_mul_of_one_le_left uniform.nonneg (one_le_pow₀ one_le_two)))

end Tolerant

/-- **Theorem 3.2, for the predicate of Section 4.** The vote is tolerant, by Proposition 4.2. -/
theorem reducesTo_predicate (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ C, max k (arity k r) ≤ C ∧ ReducesTo k r (predicate k r) C := by
  choose reuse tolerates using (vote_tolerates_errors k hk r hr).2
  have odd := odd_voters k hr
  have : NeZero (voters k r) := ⟨odd.pos.ne'⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Tolerant.reducesTo (s := s + 1) ⟨vote _ _, balanced_vote _ odd, reuse, tolerates⟩

/-- **Theorem 3.2.** -/
theorem reduction : Reduction := fun k hk r hr => by
  obtain ⟨C, large, A, efficient, close⟩ := reducesTo_predicate hk hr
  refine ⟨C, A, large, balanced_predicate hk hr, efficient, fun n m _ η hn hm nonneg small => ?_⟩
  simp only [statDist_le_iff]
  exact close n m η hn hm (by exact_mod_cast nonneg) (by simpa using (Rat.cast_le (K := ℝ)).2 small)

end GoldreichFromLpn
