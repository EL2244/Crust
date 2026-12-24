import EvaluationWithoutOT.OneOracle.Machines.Security
import EvaluationWithoutOT.OneOracle.Fixing

/-!
# Games that are hard whatever has been given away (Proposition 6.10)

An adversary's advice may depend on the oracle. In effect it gives away a few keys, and leaves the rest of the oracle
random. So it is enough to bound the adversary's payoff on average over every such *source*.
-/

namespace EvaluationWithoutOT
open Complexity Shared Filter
open Cryptography (QueryAlg)

variable {Addr Req Ans α β : Type} [Coded α] {S : ℕ → Service Addr Req Ans} {T : ℕ → ℕ}

variable (S T) in
/-- Against an adversary with `t` queries, the game is an experiment with `poly(t)` queries. Under a source that has
revealed `ℓ` keys, its mean payoff is above par by at most `poly(t) (ℓ + 1) / T²`. -/
structure Game.HardUnderSources (g : Game (Query Req) (Answer Ans) α β) : Prop where
  shortInputs : g.ShortInputs
  bound : ∃ b, PolyBounded b ∧ ∀ᶠ κ in atTop, 0 < T κ ∧
    ∀ t ≥ κ, ∀ A : α → QueryAlg (Query Req) (Answer Ans) β, (∀ x, (A x).AsksWithin (cheap S t) t) →
      IsExperiment (cheap S (b t)) (b t) (g.payoff κ A) ∧
      ∀ μ known, IsSource S κ μ known → (∀ O ∈ μ.support, ∀ k, O (.gen k) < (S k.κ).publicKeys k.κ) →
        (μ.ex fun O => g.payoff κ A (oracle S O)) ≤ g.par κ + b t * (known.card + 1) / (T κ : ℝ) ^ 2

/-- **Proposition 6.10.** A set of oracles that is not rare looks, up to an error of `1 / T`, like a source that has
revealed `T · poly(t)` keys. So the payoff is rarely above par by more than `poly(t) / T`. -/
theorem Game.HardUnderSources.rarelyWon {g : Game (Query Req) (Answer Ans) α β} (h : g.HardUnderSources S T)
    (size : PolySize S) : (sessionsOracle S).RarelyWon T g := by
  obtain ⟨b, hb, bound⟩ := h.bound
  obtain ⟨ℓ, hℓ, rare⟩ := rare_of_sources size
  refine ⟨fun t => b t * (ℓ (t + b t) + 1) + 1, by fun_prop, ?_⟩
  filter_upwards [bound] with κ ⟨pos, bound⟩ t large A hA
  obtain ⟨experiment, mean⟩ := bound t large A hA
  have one : (1 : ℝ) ≤ T κ := by exact_mod_cast pos
  refine (sessionsOracle S).rare_mono
    (rare (t + b t) (T κ) _ (g.par κ + b t * (ℓ (t + b t) + 1) / T κ) pos
      (experiment.mono (fun _ cheap => Nat.le_trans cheap (Nat.le_add_left ..)) (Nat.le_add_left ..))
      fun μ known source few range => ?_)
    (Nat.le_add_right ..) fun O hO => ?_
  · have few : (known.card : ℝ) ≤ T κ * ℓ (t + b t) := by exact_mod_cast few
    refine (mean μ known (source.mono (by omega)) range).trans (add_le_add le_rfl ?_)
    calc (b t : ℝ) * (known.card + 1) / (T κ : ℝ) ^ 2 ≤ b t * (T κ * ℓ (t + b t) + T κ) / (T κ : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  · rw [Set.mem_ofPred_eq] at hO ⊢
    exact lt_of_le_of_lt (le_of_eq (by push_cast; ring)) hO

end EvaluationWithoutOT
