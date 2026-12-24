import AdaptiveCoinFlipping.Forcing
import Shared.Probability.Concentration.SubGaussian

/-!
# Attacks that toss coins and have no budget

The two adversaries of the proof are randomized, and exceed the allowed number of corruptions with small probability.
We call such a thing an `Attack`. It becomes an `Adversary` when its coins are fixed in the best way and it omits any
corruptions that would take it past the allowed number.
-/

noncomputable section

namespace AdaptiveCoinFlipping

open Real Protocol

variable {n : ℕ} {M : Type}

/-- A randomized plan of attack on a protocol. -/
inductive Attack : Protocol n M → Type
  /-- The protocol is over. -/
  | done (b : Bool) : Attack (output b)
  /-- Corrupt a random set of players, and go on. -/
  | corrupt {P} (players : Law (Finset (Fin n))) (rest : Attack P) : Attack P
  /-- Let the next message `a` be sent, drawn from `ν` if the speaker is corrupted, and go on as `rest a`. -/
  | speak {i μ next} (ν : Law M) (allowed : ν.support ⊆ μ.support) (rest : ∀ a, Attack (next a)) :
      Attack (message i μ next)

/-- How a run ends. -/
structure Result (n : ℕ) where
  outcome : Bool
  corrupted : Finset (Fin n)

namespace Attack

/-- The result of an attack that starts with the players in `C` corrupted. -/
def run : {P : Protocol n M} → Attack P → (C : Finset (Fin n)) → Law (Result n)
  | _, done b, C => .pure ⟨b, C⟩
  | _, corrupt players rest, C => players.bind fun D => rest.run (D ∪ C)
  | _, speak (i := i) (μ := μ) ν _ rest, C => (if i ∈ C then ν else μ).bind fun a => (rest a).run C

variable {P : Protocol n M} {C : Finset (Fin n)} {k ε : ℝ} {b : Bool}

theorem subset_corrupted (X : Attack P) {r : Result n} (hr : r ∈ (X.run C).support) : C ⊆ r.corrupted := by
  induction X generalizing C with
  | done b => simp_all [run]
  | corrupt _ _ ih =>
    obtain ⟨D, -, hr⟩ := Law.mem_support_bind.1 hr
    exact Finset.subset_union_right.trans (ih hr)
  | speak _ _ _ ih =>
    obtain ⟨a, -, hr⟩ := Law.mem_support_bind.1 hr
    exact ih a hr

/-- An adversary with `k` corruptions obtains `b` at least as often as an attack obtains it within `k` corruptions. -/
theorem canForceFrom [Nonempty M] (X : Attack P) (hC : C.card ≤ k) :
    P.CanForceFrom C k b ((X.run C).pr fun r => r.outcome = b ∧ r.corrupted.card ≤ k) := by
  induction X generalizing C with
  | done c =>
    exact (canForceFrom_output hC c).mono subset_rfl (by simp [run, Law.pr_pure, Law.mass_pure, hC])
  | speak ν allowed rest ih => exact canForceFrom_message hC allowed fun a => ih a hC
  | corrupt players rest ih =>
    obtain ⟨D, -, best⟩ := players.exists_mem_ex_le fun D =>
      (rest.run (D ∪ C)).pr fun r => r.outcome = b ∧ r.corrupted.card ≤ k
    by_cases affordable : (D ∪ C).card ≤ k
    · exact (ih affordable).mono Finset.subset_union_right best
    · -- The attack has already failed, so nothing is lost by leaving `D` alone.
      refine (ih hC).mono subset_rfl ((best.trans_eq ?_).trans (Law.pr_nonneg _ _))
      exact Law.pr_eq_zero_iff.2 fun r hr h =>
        affordable ((Nat.cast_le.2 (Finset.card_le_card (rest.subset_corrupted hr))).trans h.2)

/-- It suffices to give an attack that obtains `b` except with probability `ε`, and exceeds `k` corruptions with
probability at most `ε`. -/
theorem canForce [Nonempty M] (X : Attack P) (hk : 0 ≤ k) (wrong : (X.run ∅).pr (·.outcome ≠ b) ≤ ε)
    (costly : (X.run ∅).pr (k < ·.corrupted.card) ≤ ε) : P.CanForce k b (1 - 2 * ε) := by
  refine (X.canForceFrom (C := ∅) (by simpa using hk)).canForce.mono le_rfl ?_
  have fails : ((X.run ∅).pr fun r => ¬(r.outcome = b ∧ r.corrupted.card ≤ k)) ≤ ε + ε :=
    (Law.pr_le_add _ fun r h => (not_and_or.1 h).imp_right not_le.1).trans (add_le_add wrong costly)
  rw [Law.pr_not] at fails
  linarith

end Attack

/-- Markov's inequality for an exponential moment, in the form that bounds the corruptions of both attacks. -/
theorem pr_gt_le_of_ex_exp_le {α : Type} {μ : Law α} {X : α → ℝ} {t m ε s : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (moment : (μ.ex fun a => exp (t * X a)) ≤ exp m) (hs : m + log (1 / ε) ≤ s) : μ.pr (s / t < X ·) ≤ ε :=
  calc μ.pr (s / t < X ·)
      ≤ μ.pr (s / t ≤ X ·) := μ.pr_mono fun _ => le_of_lt
    _ ≤ exp (m - t * (s / t)) := Law.pr_ge_le_of_ex_exp_le ht.le moment _
    _ ≤ ε := by
      rw [one_div, log_inv] at hs
      rw [mul_div_cancel₀ _ ht.ne', ← le_log_iff_exp_le hε]
      linarith

end AdaptiveCoinFlipping
