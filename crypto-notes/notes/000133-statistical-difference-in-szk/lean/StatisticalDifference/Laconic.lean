import StatisticalDifference.Laconic.Game
import StatisticalDifference.Statements
import Shared.Cryptography.ZeroKnowledge.Completeness

/-!
# Provers that send a few bits (Section 4)

The argument for Statistical Difference changes in one way: the function to be approximated is not `|x|`, but the largest of
several biases.
-/

noncomputable section
namespace StatisticalDifference
open Complexity Cryptography

/-- **Theorem 4.1.** -/
theorem laconic_proofs : LaconicProofs := by
  rintro ι _ A k α β gap ⟨V, efficient, laconic, complete, sound⟩
  choose once short using laconic
  -- An integer combination of the averages of `φ (A_λ θ)` tells whether the best prover does well or badly.
  have dense : best ∈ mixtureSpan (Str k) := mem_mixtureSpan_of_continuous continuous_best.continuousOn
  obtain ⟨N₀, K, N, m, separates⟩ := exists_integer_combination dense (fun m _ hx => abs_φ_le_one (m.abs_form_le hx)) gap
  replace separates x := separates _ (Game.biases_mem_cube (V x) (short x))
  -- That combination is an entropy difference.
  have difference : PEntropy enc fun x => N₀ + ∑ j, N j * (Game.biases (V x) (short x)).ex fun θ => φ ((m j).form θ) :=
    (PEntropy.intCast N₀).add
      (pentropy_sum _ fun j => pentropy_int_mul (.const (N j)) (Game.pentropy_ex_φ_form short efficient (m j)))
  refine difference.inSZK (neg_lt_self one_pos) (fun x yes => ?_) fun x no => ?_
  · obtain ⟨P, good⟩ := complete x yes
    exact (separates x).1 (good.trans (Game.acceptance_le (V x) (short x) (once x) P))
  · obtain ⟨P, optimal⟩ := Game.exists_acceptance_eq (V x) (short x) (once x)
    exact (separates x).2 (optimal.ge.trans (sound x no P))

/-- The converse is the guessing game, played twice in parallel. -/
theorem laconic_characterization : LaconicCharacterization := fun ι _ A => by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => laconic_proofs ι A k _ _ (by norm_num) h⟩
  obtain ⟨V, P, proof, -, laconic⟩ := (inSZK_iff_polarizable.1 h).exists_laconic_proof
  exact ⟨2, V, proof.efficient, fun x => ⟨(laconic x).1, (laconic x).2.le⟩, fun x yes => ⟨P x, proof.complete x yes⟩, proof.sound⟩

/-- Polarize, and play the guessing game once. -/
theorem one_bit_suffices : OneBitSuffices := fun ι _ A k α β gap h ε pos => by
  obtain ⟨f, hf, far, near⟩ := inSZK_iff_polarizable.1 (laconic_proofs ι A k α β gap h)
  obtain ⟨u, small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℝ) < 1)
  rw [div_pow, one_pow] at small
  have hC : PTime enc fun x => f (x, u) := by polytime
  let sample (x : ι) (s : Str 1) := ((f (x, u)).circuit (s 0)).run
  have bit : ∀ b : F2, b = 0 ∨ b = 1 := by decide
  refine ⟨fun x => guessingGame (sample x), guessingGame.isEfficient (CircuitPair.ptime_inputs hC) (by unfold sample; ptime)
    (CircuitPair.ptime_outputs hC), fun _ => ⟨rfl, le_rfl⟩, fun x yes => ?_, fun x no P => ?_⟩
  · obtain ⟨guess, error⟩ := exists_guessError_eq (f (x, u)).output
    rw [guessError_eq_mean, ← CircuitPair.distance] at error
    have wrong (b : F2) : ((f (x, u)).output b).pr (guess · ≠ b) ≤ ε := by
      rcases bit b with rfl | rfl <;>
        linarith [far x yes u, ((f (x, u)).output 0).pr_nonneg (guess · ≠ 0), ((f (x, u)).output 1).pr_nonneg (guess · ≠ 1)]
    refine ⟨_, guessingGame.complete (guess := fun y _ => guess y) fun s =>
      le_trans (Law.pr_mono _ fun y ne eq => ?_) (wrong (s 0))⟩
    exact ne (funext fun i => eq.trans (congrArg s (Subsingleton.elim ..)))
  · refine (guessingGame.sound (ν := (f (x, u)).output 1) (ε := ε) (fun s => ?_) P).trans_eq (by norm_num)
    change Close ε ((f (x, u)).output (s 0)) _
    rcases bit (s 0) with eq | eq <;> rw [eq]
    exacts [statDist_le_iff.1 ((near x no u).trans small.le), .of_eq rfl pos.le]

end StatisticalDifference
