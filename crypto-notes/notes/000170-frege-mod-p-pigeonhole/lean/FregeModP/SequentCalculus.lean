import FregeModP.LowerBounds
import FregeModP.Background.OrdinaryFrege
import FregeModP.UpperBounds.Translation
import FregeModP.SequentCalculus.Simulation
import FregeModP.SequentCalculus.Completeness
import Shared.LinearAlgebra.GrowthTactic
/-!
# The sequent calculus

Section 6.1 remarks that a bound 2^(n^Ω(1/d)) survives a change to gates of unbounded fan-in, to the sequent calculus,
or to proving a tautology. This file makes all three changes. A sequent proof is a strategy in the game of the Prover
and the Liar, a strategy is a Frege refutation, and Theorem 1.1 applies to that.

The last three theorems test the definition of the calculus.
-/
namespace FregeModP
open SequentCalculus UpperBounds Filter

/-- **A sequent proof of the pigeonhole tautology gives a Frege refutation of the pigeonhole clauses**, of polynomial
size and with a constant added to the depth. -/
theorem SequentCalculus.simulation {p : ℕ} [NeZero p] {F : System p} (hF : F.Complete) : ∃ c, ∀ n d k sequents,
    Proof (pigeonholeTautology p n) d sequents → sequentsSize sequents < 2 ^ k →
      F.RefutesInSize (PHP (n + 1) n) (d + c) (2 ^ (c * (k + 1))) := by
  obtain ⟨c, translate⟩ := derivation_of_strategy hF
  refine ⟨5000 * c + 25 + 1200 * (c * p), fun n d k sequents proof short => ?_⟩
  obtain ⟨lines, derivation, false_mem, depth, -, size⟩ :=
    translate _ _ _ (.const false) (.const false) ((proof.wins short).imp (fun _ => False.elim) le_rfl)
  refine ⟨lines, ⟨derivation, false_mem, fun A hA => (depth A hA).trans (by dsimp only; omega)⟩, size.trans ?_⟩
  exact Nat.pow_le_pow_right two_pos
    (by dsimp only; linarith [(c * k).zero_le, (c * p * k).zero_le, c.zero_le, k.zero_le])

/-- **Depth-`d` sequent proofs of the pigeonhole tautology have size 2^(n^Ω(1/d)).** -/
theorem sequent_lower_bound : SequentLowerBound := by
  intro p prime
  have : NeZero p := ⟨prime.ne_zero⟩
  obtain ⟨F, hF⟩ := exists_complete p
  obtain ⟨c, simulate⟩ := simulation hF
  have := ε_pos p
  refine ⟨ε p / (c + 2), by positivity, fun d => ?_⟩
  obtain ⟨κ, hκ, frege⟩ := pigeonhole_lower_bound p prime F (d + c)
  have pos : 0 < ε p / (c + 2) / (d + 1) := by positivity
  have lt : ε p / (c + 2) / (d + 1) < ε p / ((d + c : ℕ) + 1) := by
    rw [div_div]
    exact div_lt_div_of_pos_left this (by positivity) (by norm_cast; linarith [(c * d).zero_le, d.zero_le])
  generalize ε p / (c + 2) / (d + 1) = a at pos lt
  generalize ε p / ((d + c : ℕ) + 1) = b at lt frege
  have overhead : ∀ᶠ n : ℕ in atTop, c * (⌈(n : ℝ) ^ a⌉₊ + 1 : ℝ) < κ * (n : ℝ) ^ b := by growth
  filter_upwards [frege, overhead] with n frege overhead sequents proof
  by_contra! short
  obtain ⟨lines, refutation, size⟩ := simulate n d ⌈(n : ℝ) ^ a⌉₊ sequents proof <| by
    exact_mod_cast short.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _))
  have : (2 : ℝ) ^ (κ * (n : ℝ) ^ b) ≤ 2 ^ (c * (⌈(n : ℝ) ^ a⌉₊ + 1 : ℝ)) :=
    (frege.1 lines refutation).trans (by exact_mod_cast size)
  exact this.not_gt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two overhead)

namespace SequentCalculus
variable {p d : ℕ} {V : Type} {A : WideFormula p V}

/-- **The calculus is sound.** -/
theorem sound {sequents : List (Sequent p V)} (proof : Proof A d sequents) (x : V → Bool) : A.eval x = true :=
  valid_singleton.1 (proof.derivation.forall_mem (fun _ _ => Step.valid) _ proof.goal_mem) x

/-- **The calculus is complete at every depth.** -/
theorem complete (tautology : ∀ x, A.eval x = true) (depth : A.depth ≤ d) : ∃ sequents, Proof A d sequents := by
  obtain ⟨sequents, derivation, mem⟩ := (valid_singleton.2 tautology).provable (List.forall_mem_singleton.2 depth)
  exact ⟨sequents, derivation.mono fun _ _ => And.left, mem, derivation.forall_mem fun _ _ step _ => step.2⟩

/-- **The pigeonhole tautology has a proof of depth 3**, so the lower bound is not vacuous. -/
theorem pigeonhole_provable (p n : ℕ) : ∃ sequents, Proof (pigeonholeTautology p n) 3 sequents :=
  complete (eval_pigeonholeTautology p n) (depth_pigeonholeTautology p n)

end SequentCalculus
end FregeModP
