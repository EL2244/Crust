import Shared.Cryptography.Definitions.ZeroKnowledge
import Shared.Probability.Basic
import Shared.Probability.Sampling

/-!
# Commitment, challenge, opening

This is the protocol of Goldreich, Micali and Wigderson, on one instance. The prover sends a commitment `c`. The verifier
sends a challenge `b`, and the prover answers with an opening `a` such that `commit b a = c`. The challenge has two bits,
to bring the soundness error below 1/3.

On a no-instance the commitment *binds:* it can be opened to only one challenge. On a yes-instance it *hides:* for an
opening drawn from `ρ`, the law of `commit b a` does not depend on `b`.
-/

noncomputable section
namespace OneWayActions.ThreeMessages
open Complexity Cryptography

variable {m : ℕ} (commit : Str 2 → Str m → Str m) (ρ : Law (Str m))

/-- The prover's message number `i`. -/
def answer (conversation : List (Str 2 × Str m)) (i : ℕ) : Str m := (conversation.map (·.2)).getD i fun _ => 0

/-- The verifier has to speak first, so its first question is blank. -/
abbrev verifier : Verifier where
  coins := 2
  rounds := 2
  questionLength := 2
  answerLength := m
  ask v := if v.2 = [] then 0 else v.1
  accepts v := commit v.1 (answer v.2 1) = answer v.2 0

/-- The prover sends a random commitment, and then a random opening that fits the challenge. -/
def prover : (verifier commit).Prover
  | [], _ => ρ.map (commit 0)
  | (_, c) :: _, b => ρ.cond (commit b · = c)

/-! ## Completeness and soundness -/

theorem acceptance_eq (P : (verifier commit).Prover) : (verifier commit).acceptance P =
    (unif (Str 2)).ex fun b => (P [] 0).ex fun c => (P [(0, c)] b).pr (commit b · = c) := by
  simp [Verifier.acceptance, Verifier.view, Verifier.viewAfter, answer]

variable {commit ρ}

/-- A commitment that hides can be opened to every challenge, so the verifier always accepts. -/
theorem complete (hides : ∀ b, ρ.map (commit b) = ρ.map (commit 0)) :
    1 ≤ (verifier commit).acceptance (prover commit ρ) := by
  rw [acceptance_eq]
  refine Law.const_le_ex _ fun b => Law.const_le_ex_support _ fun c mem => ?_
  have opens : c ∈ (ρ.map (commit b)).support := hides b ▸ mem
  exact (Law.pr_cond_self (μ := ρ) (E := (commit b · = c)) (Law.mass_pos opens)).ge

/-- A commitment that binds can be opened to at most one of the four challenges. -/
theorem sound (binds : ∀ b b' a a', commit b a = commit b' a' → b = b') (P : (verifier commit).Prover) :
    (verifier commit).acceptance P ≤ 1 / 4 := by
  rw [acceptance_eq, Law.ex_comm]
  refine Law.ex_le_const _ fun c => ?_
  obtain ⟨b₀, only⟩ : ∃ b₀, ∀ b a, commit b a = c → b = b₀ := by
    by_cases opens : ∃ b a, commit b a = c
    · obtain ⟨b₀, a₀, rfl⟩ := opens
      exact ⟨b₀, fun b a => binds b b₀ a a₀⟩
    · exact ⟨0, fun b a eq => absurd ⟨b, a, eq⟩ opens⟩
  calc _ ≤ (unif (Str 2)).ex fun b => (P [(0, c)] b).pr fun _ => b = b₀ := Law.ex_mono _ fun b => Law.pr_mono _ (only b)
    _ = (unif (Str 2)).pr (· = b₀) := Law.ex_congr _ fun b => Law.ex_const _ _
    _ = 1 / 4 := by rw [pr_unif_eq]; norm_num

/-! ## The simulator

It guesses the challenge, commits to its guess, and tries again if the verifier asks something else. -/

/-- The commitment says nothing about the guess. So the guess is right a quarter of the time, and then the commitment and its
opening are distributed as the prover's. -/
theorem ex_right_guess (hides : ∀ b, ρ.map (commit b) = ρ.map (commit 0)) (challenge : Str m → Str 2)
    (φ : Str m → Str 2 × Str m → ℝ) :
    (((unif (Str 2)).prod ρ).ex fun t => if challenge (commit t.1 t.2) = t.1 then φ (commit t.1 t.2) t else 0) =
      ((ρ.map (commit 0)).ex fun c => (ρ.cond (commit (challenge c) · = c)).ex fun a => φ c (challenge c, a)) / 4 :=
  calc _ = (unif (Str 2)).ex fun b => (ρ.map (commit 0)).ex fun c =>
        (ρ.cond (commit b · = c)).ex fun a => if challenge c = b then φ c (b, a) else 0 :=
      Law.ex_congr (unif (Str 2)) fun b =>
        hides b ▸ (ρ.ex_ex_cond (commit b) fun c a => if challenge c = b then φ c (b, a) else 0).symm
    _ = _ := by
      rw [Law.ex_comm, ← Law.ex_div_const]
      refine Law.ex_congr _ fun c => ?_
      rw [ex_unif, Finset.sum_eq_single (challenge c) (fun b _ ne => by simp [ne.symm]) (by simp)]
      norm_num

theorem pr_right_guess (hides : ∀ b, ρ.map (commit b) = ρ.map (commit 0)) (challenge : Str m → Str 2) :
    (((unif (Str 2)).prod ρ).pr fun t => challenge (commit t.1 t.2) = t.1) = 1 / 4 := by
  rw [Law.pr_eq]
  simpa only [Law.ex_const] using ex_right_guess hides challenge fun _ _ => 1

variable (commit) {r : ℕ} (ask : Str r × List (Str 2 × Str m) → Str 2)

/-- The challenge with which a verifier answers the commitment `c`. -/
def challenge (coins : Str r) (c : Str m) : Str 2 := ask (coins, [(ask (coins, []), c)])

/-- The first attempt, a guess with an opening, in which the guess is right. -/
def firstRight (coins : Str r) (attempts : List (Str 2 × Str m)) : Str 2 × Str m :=
  (attempts.find? fun t => challenge ask coins (commit t.1 t.2) = t.1).getD (0, fun _ => 0)

/-- The view that goes with a right guess. -/
def viewOf (coins : Str r) (t : Str 2 × Str m) : Str r × List (Str 2 × Str m) :=
  (coins, [(ask (coins, []), commit t.1 t.2), t])

/-- The simulator's output, given the verifier's coins and `k` attempts. -/
def simulate {k : ℕ} (choices : Str r × (Fin k → Str 2 × Str m)) : Str r × List (Str 2 × Str m) :=
  viewOf commit ask choices.1 (firstRight commit ask choices.1 (List.ofFn choices.2))

variable (ρ) in
/-- What a verifier with the given coins sees when it talks to the real prover. -/
def realView (coins : Str r) : Law (Str r × List (Str 2 × Str m)) :=
  (ρ.map (commit 0)).bind fun c => (ρ.cond (commit (challenge ask coins c) · = c)).map fun a =>
    (coins, [(ask (coins, []), c), (challenge ask coins c, a)])

variable {commit}

theorem view_eq (accepts) :
    Verifier.view ⟨r, 2, 2, m, ask, accepts⟩ (prover commit ρ) = (unif (Str r)).bind (realView commit ρ ask) := rfl

/-- An attempt in which the guess is right gives exactly the real view. -/
theorem map_cond_right_guess (hides : ∀ b, ρ.map (commit b) = ρ.map (commit 0)) (coins : Str r) :
    (((unif (Str 2)).prod ρ).cond fun t => challenge ask coins (commit t.1 t.2) = t.1).map (viewOf commit ask coins) =
      realView commit ρ ask coins := by
  have quarter := pr_right_guess hides (challenge ask coins)
  ext φ
  rw [Law.ex_map, Law.ex_cond (by rw [quarter]; norm_num), quarter, div_eq_iff (by norm_num), mul_one_div]
  exact ex_right_guess hides (challenge ask coins) fun c t => φ (coins, [(ask (coins, []), c), t])

/-- So with `k` attempts, the simulator comes within `(3 / 4) ^ k` of the view of any verifier. -/
theorem close_simulate (hides : ∀ b, ρ.map (commit b) = ρ.map (commit 0)) (accepts) (k : ℕ) :
    Close ((3 / 4) ^ k) (((unif (Str r)).prod (((unif (Str 2)).prod ρ).iid (Fin k))).map (simulate commit ask))
      (Verifier.view ⟨r, 2, 2, m, ask, accepts⟩ (prover commit ρ)) := by
  rw [view_eq, Law.prod, Law.bind_map]
  refine Close.bind _ fun coins => ?_
  have close := (((unif (Str 2)).prod ρ).close_iid_find? (fun t => challenge ask coins (commit t.1 t.2) = t.1) k
    (0, fun _ => 0)).map (viewOf commit ask coins)
  rw [pr_right_guess hides, map_cond_right_guess ask hides, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at close
  exact close

end OneWayActions.ThreeMessages
