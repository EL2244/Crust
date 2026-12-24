import Homomorphic.Background.Circuits
import Homomorphic.Paths.WeightReduction
import Homomorphic.Tables.Errors
import Shared.Probability.Concentration.Hoeffding

/-! # The decision problem (Remark 5.2)

A guess of the secret can be tested: the secret agrees with most of the labels, and with uniform labels no vector does. -/

noncomputable section
namespace Homomorphic
open Complexity Cryptography Filter Finset Real Shared

variable {k n q : ℕ} {η : ℝ}

/-- Fewer than a quarter of the labels disagree with the guess. -/
def Fits (x : Fin q → Str n × F2) (guess : Str n) : Prop := 4 * #{i | (x i).2 ≠ (x i).1 ⬝ᵥ guess} < q

instance (x : Fin q → Str n × F2) (guess : Str n) : Decidable (Fits x guess) := Nat.decLt _ _

theorem Recovers.dotProduct_eq {guess s a : Str n} (h : Recovers k guess s) (weight : hammingNorm a = k) : a ⬝ᵥ guess = a ⬝ᵥ s := by
  obtain rfl | ⟨even, rfl⟩ := h
  · rfl
  · rw [dotProduct_add, dotProduct_one, sum_eq_weight, weight, even.natCast_zmod_two, add_zero]

theorem pr_recovers_le_pr_fits (fits : k ≤ n) (quiet : η ≤ 1 / 16) (many : 24 * n ≤ q) (s : Str n) (A : (Fin q → Str n × F2) → Str n) :
    (((sample k η s).iid (Fin q)).pr fun x => Recovers k (A x) s) ≤
      (((sample k η s).iid (Fin q)).pr fun x => Fits x (A x)) + exp (-n) := by
  have many : 24 * (n : ℝ) ≤ q := by exact_mod_cast many
  have noisy := Law.hoeffding_count_upper (fun _ : Fin q => sample k η s) univ (fun _ x => x.2 ≠ x.1 ⬝ᵥ s) (p := 1 / 16) (ε := 3 / 16)
    (fun _ _ => by simpa [sample] using pr_noisy_le quiet (by norm_num)) (by norm_num)
  rw [card_fin] at noisy
  refine (Law.pr_mono_support _ fun x mem found => ?_).trans ((Law.pr_or_le _ _ _).trans
    (add_le_add le_rfl (noisy.trans (exp_le_exp.2 (by linarith [n.cast_nonneg (α := ℝ)])))))
  have same (i) : (x i).1 ⬝ᵥ A x = (x i).1 ⬝ᵥ s := by
    obtain ⟨a, row, label⟩ := Law.mem_support_bind.1 (Law.mem_support_pi.1 mem i)
    obtain ⟨e, -, eq⟩ := Law.mem_support_map.1 label
    exact found.dotProduct_eq (eq ▸ (mem_support_fixedWeight fits).1 row)
  simp only [Fits, same]
  refine (lt_or_ge _ _).imp_right fun le => ?_
  have : (q : ℝ) ≤ 4 * #{i | (x i).2 ≠ (x i).1 ⬝ᵥ s} := by exact_mod_cast le
  linarith

theorem pr_exists_fits_le (many : 24 * n ≤ q) :
    ((((fixedWeight n k).prod (unif F2)).iid (Fin q)).pr fun x => ∃ guess, Fits x guess) ≤ exp (-n) := by
  have many : 24 * (n : ℝ) ≤ q := by exact_mod_cast many
  have half (b : F2) : (unif F2).pr (· ≠ b) = 1 / 2 := by rw [Law.pr_not, pr_unif_eq]; norm_num
  have one (guess : Str n) : ((((fixedWeight n k).prod (unif F2)).iid (Fin q)).pr fun x => Fits x guess) ≤ exp (-(2 * n)) := by
    have few := Law.hoeffding_count_lower (fun _ : Fin q => (fixedWeight n k).prod (unif F2)) univ (fun _ x => x.2 ≠ x.1 ⬝ᵥ guess)
      (p := 1 / 2) (ε := 1 / 4) (fun _ _ => by simp only [Law.pr_prod, half, Law.ex_const, le_refl]) (by norm_num)
    rw [card_fin] at few
    refine le_trans (Law.pr_mono _ fun x fit => ?_) (few.trans (exp_le_exp.2 (by linarith [n.cast_nonneg (α := ℝ)])))
    have : 4 * (#{i | (x i).2 ≠ (x i).1 ⬝ᵥ guess} : ℝ) < q := by exact_mod_cast fit
    linarith
  calc _ ≤ _ := Law.pr_exists_le_card_mul_const _ one
    _ ≤ exp 1 ^ n * exp (-(2 * n)) := mul_le_mul_of_nonneg_right
        (le_of_eq_of_le (by simp) (pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp 1]) n)) (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; ring_nf

theorem powersOfTwo_le_atTop : powersOfTwo ≤ atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two

theorem eventually_ge_powersOfTwo (N : ℕ) : ∀ᶠ n in powersOfTwo, N ≤ n := powersOfTwo_le_atTop (eventually_ge_atTop N)

/-- **Remark 5.2.** -/
theorem decision_suffices : DecisionSuffices := by
  intro k q η _ many ⟨a, few⟩ quiet ⟨ε, below, hard⟩
  obtain ⟨p, poly, test⟩ := exists_circuit_size
    (fun a (x : (Fin a.2 → Str a.1 × F2) × Str a.1) => if Fits x.1 x.2 then (1 : F2) else 0) (by unfold Fits; ptime)
  refine ⟨(1 + ε) / 2, by linarith, fun c => ?_⟩
  obtain ⟨c', size⟩ :=
    (show PolyBounded fun n => n ^ c + p (n + n ^ a) from .add (by fun_prop) (poly.comp (by fun_prop))).exists_le_pow
  filter_upwards [many 24, few, quiet, hard c', eventually_ge_powersOfTwo (k + 2), eventually_ge_powersOfTwo ⌈-log ((1 - ε) / 4)⌉₊]
    with n many few quiet hard wide large A circ
  have small : exp (-n) ≤ (1 - ε) / 4 := (exp_le_exp.2 (by linarith [Nat.ceil_le.1 large])).trans (exp_log (by linarith)).le
  have advantage := (abs_le.1 (hard _ ((circ.share (test n (q n) (n + n ^ a) (by omega) (by omega))).mono (size n (by omega))))).2
  simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Law.pr_bind] at advantage
  have real := (unif (Str n)).ex_mono fun s => pr_recovers_le_pr_fits (k := k) (by omega) quiet many s A
  have uniform := (Law.pr_mono _ fun x (fit : Fits x (A x)) => ⟨_, fit⟩).trans (pr_exists_fits_le (k := k) many)
  rw [Law.ex_add, Law.ex_const] at real
  linarith

/-- The parameters of Theorem 3.1 meet the three conditions of the remark. -/
theorem assumption_of_decision {μ : ℚ} (three : 3 ≤ k) (pos : 0 < μ) (lt : μ < 1) :
    let q (n : ℕ) := 2 * ⌊(n : ℝ) ^ sampleExponent k μ⌋₊
    let η (n : ℕ) := (n : ℝ) ^ (-μ : ℝ) / logb 2 n ^ 16
    DecisionSparseLPN k q η → SparseLPN k q η := by
  have superlinear := one_lt_sampleExponent three lt
  have pos : (0 : ℝ) < μ := by exact_mod_cast pos
  generalize sampleExponent k μ = b at *
  obtain ⟨c, above⟩ := exists_nat_gt b
  exact decision_suffices k _ _ three (fun C => .filter_mono powersOfTwo_le_atTop (by growth))
    ⟨c, .filter_mono powersOfTwo_le_atTop (by growth)⟩ (.filter_mono powersOfTwo_le_atTop (by growth))

end Homomorphic
