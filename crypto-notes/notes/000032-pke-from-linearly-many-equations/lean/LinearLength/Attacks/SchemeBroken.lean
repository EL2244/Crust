import LinearLength.Attacks.AssumptionFalse
import LinearLength.Attacks.SchemeBroken.OneBlock
import LinearLength.Background.BoundedDifferences
import LinearLength.Scheme.Security
import Shared.LinearAlgebra.Growth

/-!
# The scheme is broken at low noise (Section 5.1)

The attacker keeps one equation from each block, and fills in the few unusable blocks with uniform values. This turns an
encryption of `1` into random equations, and an encryption of `0` into equations that the sender's secret nearly solves.
The test of Theorem 5.1 tells them apart. It does not matter that the set of unusable blocks depends on the
coefficients, because the test tolerates every small set of errors.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Filter Finset Real Shared

variable {F K : Type} [Field F] [Field K] [Fintype K] {H : Hypergraph 15} {D S : ℕ} {η η' τ ε : ℝ}

variable (K H) in
/-- The attacker's equations, if the key has the noise rate `η` and the ciphertext has the noise rate `η'`. -/
def attackersEquations (η η' : ℝ) : Law (H.Edge → Equation K) :=
  (unif (H.Unknown → K)).bind fun x => H.choices fun e => attackersEquation η η' (x ∘ H.unknown e)

/-- They are made, block by block, from what an eavesdropper sees. -/
theorem hybrid_bind_keepSide (η η' : ℝ) :
    ((hybrid K H η η').bind fun seen => Law.pi fun e => keepSide (seen e)) = attackersEquations K H η η' := by
  simp only [hybrid, Law.bind_eq, Law.bind_bind, ← Law.pi_bind _ fun _ => keepSide]
  exact Law.bind_comm ..

/-- An encryption of `1` gives random equations. -/
theorem attackersEquations_one (η : ℝ) :
    attackersEquations K H η 1 = randomEquations (H.select sidePlaces) (nonzero K) := by
  simp only [attackersEquations, Hypergraph.choices, attackersEquation_one, Law.bind_const, randomEquations]

/-- An encryption of `0` gives equations that can be solved with few errors, by the bounded differences inequality. -/
theorem pr_attackersEquations_unsolvable (degree : H.DegreeAtMost D) (nonneg : 0 ≤ η) (le_one : η ≤ 1)
    (margin : 0 ≤ τ) :
    (attackersEquations K H η η).pr
      (fun y => ∀ x, (η + 6 / Fintype.card K + τ) * H.M ≤ #(errors (H.select sidePlaces) x y)) ≤
        exp (-(2 * τ ^ 2 / (15 * D + 1) * H.M)) := by
  classical
  refine (unif _).ex_le_const fun x => le_trans (Law.pr_mono _ fun y unsolvable => ?_)
    (degree.pr_many_le (fun e => pr_attackersEquation_wrong nonneg le_one (x ∘ H.unknown e)) margin)
  exact unsolvable x

variable [Bits K] [Faithful K] {T : LinearCode F H.Edge}

/-- If the two encryptions look alike, then the attacker's equations from an encryption of `0` look random. -/
theorem attackersEquations_look_random
    (hides : (scheme K η H T).Hides (S + H.M * tableSize (BlockView K) (Equation K)) ε) :
    attackersEquations K H η η ≈[S, ε] randomEquations (H.select sidePlaces) (nonzero K) := by
  have alike := (hides 0 1).map_proj (f := fun view e => (view.1 e, view.2 e)) (by fun_prop)
  rw [view_eq_hybrid, view_eq_hybrid, ite_eq_left rfl, ite_eq_right one_ne_zero] at alike
  rw [← attackersEquations_one η, ← hybrid_bind_keepSide, ← hybrid_bind_keepSide]
  exact indist_blockwise alike fun _ => keepSide

/-- A test that tolerates the noise and the unusable blocks, with a margin `τ`, tells the two encryptions apart. -/
theorem HasRobustTest.le_advantage (robust : HasRobustTest (H.select sidePlaces) K (η + 6 / Fintype.card K + τ) S)
    (degree : H.DegreeAtMost D) (nonneg : 0 ≤ η) (le_one : η ≤ 1) (margin : 0 ≤ τ)
    (hides : (scheme K η H T).Hides (S + H.M * tableSize (BlockView K) (Equation K)) ε) :
    1 - (exp (-(2 * τ ^ 2 / (15 * D + 1) * H.M)) + exp (-H.M)) ≤ ε := by
  obtain ⟨test, circuit, complete, (sound : _ ≤ exp (-H.M))⟩ := robust
  have rejects : (attackersEquations K H η η).pr (¬test · = 1) ≤ _ :=
    (Law.pr_mono _ fun y rejected x => le_of_not_ge (mt (complete x y) rejected)).trans
      (pr_attackersEquations_unsolvable degree nonneg le_one margin)
  rw [Law.pr_not] at rejects
  linarith [le_of_abs_le (attackersEquations_look_random hides test circuit)]

/-- On a family of bounded degree, such tests of polynomial size have advantage `1 - exp (-Ω(M))`. -/
theorem broken_of_robustTests {H : ℕ → Hypergraph 15} {c : ℕ} (grow : Tendsto (fun m => (H m).M) atTop atTop)
    (degree : ∀ m, (H m).DegreeAtMost D) (nonneg : 0 ≤ η) (le_one : η ≤ 1) (room : η + 6 / Fintype.card K < η')
    (robust : ∀ m, HasRobustTest ((H m).select sidePlaces) K η' (((H m).M + 2) ^ c)) :
    ∃ d : ℕ, ∃ a > 0, ∀ᶠ m in atTop, ∀ T : LinearCode F (H m).Edge,
      ¬(scheme K η (H m) T).Hides ((H m).M ^ d) (1 - exp (-(a * (H m).M))) := by
  obtain ⟨τ, margin, rfl⟩ : ∃ τ > 0, η + 6 / Fintype.card K + τ = η' := ⟨_, sub_pos.2 room, add_sub_cancel ..⟩
  obtain ⟨d, size⟩ : ∃ d, ∀ᶠ M in atTop, (M + 2) ^ c + M * tableSize (BlockView K) (Equation K) ≤ M ^ d :=
    polyBounded_iff_eventually.1 (by fun_prop)
  obtain ⟨a, pos, error⟩ : ∃ a > 0, ∀ᶠ M : ℕ in atTop,
      exp (-(2 * τ ^ 2 / (15 * D + 1) * M)) + exp (-M) < exp (-(a * M)) := by
    have rate : 0 < 2 * τ ^ 2 / (15 * D + 1) := by positivity
    generalize 2 * τ ^ 2 / (15 * D + 1) = b at rate
    obtain ⟨a, pos, small⟩ := _root_.exists_between (lt_min rate one_pos)
    obtain ⟨_, _⟩ := lt_min_iff.1 small
    exact ⟨a, pos, by growth⟩
  refine ⟨d, a, pos, ?_⟩
  filter_upwards [grow.eventually size, grow.eventually error] with m size error T hides
  linarith [(robust m).le_advantage (degree m) nonneg le_one margin.le fun b b' => (hides b b').mono size le_rfl]

/-- In the field of the scheme, the chance that a block is unusable is minute. -/
theorem few_unusable {n : ℕ} (nonneg : 0 ≤ η) (below : η < 1) (large : n₀ η ≤ n) :
    6 / (Fintype.card (GF n) : ℝ) ≤ 6 / 2 ^ 105 := by
  have logq_large : (105 : ℝ) ≤ logq η := by exact_mod_cast le_logq nonneg below
  have many : 105 ≤ n := by exact_mod_cast (by linarith [many_bits nonneg below large] : (105 : ℝ) ≤ n)
  gcongr
  exact_mod_cast (Nat.pow_le_pow_right two_pos many).trans GF.two_pow_le_card

/-- **The scheme is broken** at every noise rate up to `1 / 27 - 10 ^ (-6)`. -/
theorem scheme_broken_at_low_noise : SchemeBrokenAtLowNoise := by
  intro η nonneg low θ n large
  have below : η < 1 := by linarith
  obtain ⟨c, robust⟩ := Blocks.exists_robustTest nonneg below θ large
  exact broken_of_robustTests (Blocks.tendsto_M θ) (fun _ => Blocks.degreeAtMost) nonneg below.le
    (by linarith [few_unusable nonneg below large]) (robust sidePlaces)

end LinearLength
