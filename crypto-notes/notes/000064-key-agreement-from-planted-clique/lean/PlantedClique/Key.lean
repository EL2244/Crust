import PlantedClique.Hardness
import PlantedClique.Key.AllPatterns
import PlantedClique.Key.Feasibility
import PlantedClique.Key.OnePattern

/-!
# Section 12. From one run to a key

This file puts Part II together, as in the paper's Figure 4. A run on a pattern gives each party a sign. It is *real* if
Alice uses a signal, and *null* if she does not. The earlier sections provide four facts.

1. In a real run, Alice's sign is correlated with Bob's (`run_correlated`, Proposition 9.6).
2. An efficient statistic that is small on null runs is small on real runs (`real_runs`, Proposition 11.7).
3. If the pattern is hard to count, Eve cannot guess Bob's sign in a null run (`null_runs`, Proposition 11.8).
4. For every polynomial bound on Eve, some pattern is hard to count (`some_pattern_is_hard`, Theorem 10.9).

Alice hides each real run among many null ones. By the first three facts, this gives a key bit that is correct for every
pattern, and hidden for a hard one. The parties do not know which pattern is hard. So they use all the patterns that
they can afford, many times each, and multiply the key bits.

| Files | What happens there |
|-|-|
| `Decoys`, `OnePattern` | The key bit of one pattern (Construction 12.1 and Proposition 12.2). |
| `AllPatterns` | The patterns that the parties can afford (Construction 12.3). |
| `Xor`, `Amplification` | The product is well hidden if the bits of one pattern are a little hidden (Lemma 13.10). |
| `Sizes`, `Steps`, `Feasibility` | A key bit takes polynomial time, with one exponent for all patterns. |

Below, `n` is the security parameter λ, and `r` is the number of rounds that a run may take. For every `r` the time is
polynomial and the error negligible, and a larger `r` defeats larger circuits. Its choice is left to `Tradeoff.lean`.

As in the paper, `m` is the number of points at each node of a pattern. `SignIsHidden S ε (withBobsSign bit)` says that
no circuit of size `S`, given what Eve sees, has a correlation above `ε` with Bob's bit.
-/

noncomputable section

namespace PlantedClique

open Complexity Filter Params

/-- The key bit of a pattern that the parties use. This is the joint law of Eve's view, Alice's bit and Bob's bit. -/
def UsedPattern.bit {r n : ℕ} (H : UsedPattern r n) := H.params.patternBit H.pattern

/-- **Time.** Two machines that are given a pattern `H` can agree on its key bit, in polynomial time and `O(r)` rounds.
`Machines.lean` explains how to read such statements. -/
theorem usedPatterns_feasible {α : Type} {e : α → Tree} {r n : α → ℕ} {H : ∀ a, UsedPattern (r a) (n a)}
    (hH : PTime e H) : Feasible e r fun a (_ _ : Unit) => (H a).bit :=
  have run := feasible_run (UsedPattern.ptime_params hH) (UsedPattern.ptime_pattern hH) fun a => (H a).rounds_le
  run.keyBit (by ptime) (by ptime)

/-- **Error.** For every pattern that is used, the two bits differ with negligible probability. -/
theorem usedPatterns_correct (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r (H : UsedPattern r n), disagreement H.bit ≤ 1 / (n : ℝ) ^ C := by
  have negligible : ∀ᶠ n : ℕ in atTop, Real.exp (-(√(√n) / 2)) ≤ 1 / (n : ℝ) ^ C := by growth
  filter_upwards [negligible] with n negligible r H
  have large : √n ≤ H.params.m := Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast H.lt_m_sq.le⟩
  calc disagreement H.bit ≤ Real.exp (-(√H.params.m / 2)) := patternBit_correct H.params H.pattern
    _ ≤ Real.exp (-(√(√n) / 2)) := by gcongr
    _ ≤ 1 / (n : ℝ) ^ C := negligible

/-- **Security.** For every `C` there is a number of nodes such that, for all large parameters, the key bit of some
pattern is hidden from circuits of size `m ^ C`. Eve's correlation is at most `1 / m`, but 1/4 is all that we need. -/
theorem some_pattern_hides (assumption : PlantedCliqueAssumption) (C : ℕ) : ∃ v ≥ 1, ∀ᶠ L in large, L.v = v →
    ∃ H : Pattern L.v, SignIsHidden (L.m ^ C) (1 / 4) (withBobsSign (L.patternBit H)) := by
  -- The key bit is hidden if the pattern is hard at the exponent C + c₀, where c₀ does not depend on the pattern.
  obtain ⟨c₀, hides⟩ := patternBit_hidden assumption
  -- With enough nodes, some pattern is that hard.
  obtain ⟨v, nodes, hard⟩ := some_pattern_is_hard assumption (C + c₀)
  refine ⟨v, nodes, ?_⟩
  filter_upwards [hides v C, eventually_m hard, eventually_m (eventually_ge_atTop 4)] with L hides ⟨H, hard⟩ four rfl
  exact ⟨H, (hides rfl H hard).mono le_rfl (one_div_le_one_div_of_le four_pos (by exact_mod_cast four))⟩

/-- Given enough rounds, the parties use such a pattern. Since `n < m²`, it hides its bit from circuits of size `n ^ C`
if it does from those of size `m ^ (2 C)`. -/
theorem some_usedPattern_hides (assumption : PlantedCliqueAssumption) (C : ℕ) : ∃ r₀, ∀ᶠ n : ℕ in atTop, ∀ r ≥ r₀,
    ∃ H : UsedPattern r n, SignIsHidden (n ^ C) (1 / 4) (withBobsSign H.bit) := by
  obtain ⟨v, nodes, hides⟩ := some_pattern_hides assumption (2 * C)
  obtain ⟨r₀, used⟩ := UsedPattern.eventually_exists nodes hides
  refine ⟨r₀, ?_⟩
  filter_upwards [used] with n used r enough
  obtain ⟨H, hidden⟩ := used r enough
  have size : n ^ C ≤ H.params.m ^ (2 * C) := pow_mul H.params.m 2 C ▸ Nat.pow_le_pow_left H.lt_m_sq.le C
  exact ⟨H, hidden.mono size le_rfl⟩

/-- **Theorem 1.2, before the number of messages is chosen.** If planted cliques are hard to find, then more messages
defeat larger circuits. The key is the product of `n` key bits from each pattern that is used. -/
theorem tradeoff_of_planted_clique (assumption : PlantedCliqueAssumption) : Tradeoff :=
  tradeoff_of_key_bits (fun r n (H : UsedPattern r n) => H.bit)
    (listed := UsedPattern.listed (by ptime) (by ptime))
    (feasible := fun _ => usedPatterns_feasible)
    (correct := usedPatterns_correct)
    (hidden := some_usedPattern_hides assumption)

end PlantedClique
