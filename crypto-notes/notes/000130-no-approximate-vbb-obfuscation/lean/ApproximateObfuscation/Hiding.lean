import ApproximateObfuscation.Hiding.Games

/-!
# The secret is hidden from queries (Section 5)

* `Tables` and `Symbolic` prove Lemma 5.1: with truly random secrets, executing instructions reveals nothing about the hidden
  strings.
* `Hit` deduces that nobody then queries two matching points, and that until somebody does, the answers of `Key` could be random.
* `Keys` builds, from a one-way function, secrets that look truly random.
* `Games` carries this over to efficient attackers.

Here the steps are put together. In Game 2, the secret `w` no longer occurs in the oracle.
-/

set_option synthInstance.maxSize 2048

namespace ApproximateObfuscation

open Complexity Cryptography Function Hiding

/-- **Proposition 3.3.** One-way functions give efficient secrets `s` and an efficient function `R`, such that oracle access to
the function of Section 3 hides the first part `w` of the key. -/
theorem OneWayFunctionsExist.hiding {𝒜 : Attackers} (h : OneWayFunctionsExist 𝒜) :
    ∃ (rest seed : ℕ → ℕ) (s : ∀ n, Str (rest n) → Secrets (n + n))
      (R : ∀ n, Str (seed n) → Point (n + n) → Str n × Str (rest n)), PTime enc rest ∧ PTime enc seed ∧
      Secrets.Computed (ext enc fun n => Str (rest n)) (fun p => s p.1 p.2) ∧ (Efficient fun n => uncurry (R n)) ∧
      HidesSecret 𝒜 fun n w (r : Str (rest n) × Str (seed n)) => (s n r.1).function (w, r.1) (R n r.2) := by
  obtain ⟨rest, s, hrest, hs, looksRandom⟩ := exists_keys h
  obtain ⟨seed, R, hseed, hR, prf⟩ := h.prf (fun n => Point (n + n)) (Keys rest) (by ptime) (by ptime)
  refine ⟨rest, seed, s, R, hrest, hseed, hs, hR, fun D canRun => ?_⟩
  obtain ⟨e, he, hD⟩ := canRun.computed PTime.self
  let real (n ζ) := average D n ζ fun k A => (law (R n)).pr fun R => A.run ((s n k.2).function k R) = 1
  let gameTwo (n ζ) := average D n ζ fun k A => (unif _).pr fun O => A.run (decoy (s n k.2) O) = 1
  -- However the attacker's input is related to the secret, it cannot tell the real game from Game 2.
  have close (ζ : ∀ n, Law (Str n × Str n)) (hζ : PSample e ζ) : Negligible fun n => real n (ζ n) - gameTwo n (ζ n) :=
    ((game_one he hD hζ (he.ptime hrest) hs prf).add (game_two h he hD hζ hrest hs looksRandom)).congr fun n => by
      simp only [real, gameTwo, average, Law.ex_sub, sub_add_sub_cancel]
  have hn := he.parameter
  have secret := close (fun n => law fun w : Str n => (w, w)) (by ptime)
  have independent := close (fun n => (unif (Str n)).prod (unif (Str n))) (by ptime)
  -- In Game 2 the two inputs are alike.
  have alike (n) : gameTwo n (law fun w : Str n => (w, w)) = gameTwo n ((unif (Str n)).prod (unif (Str n))) := by
    simp only [gameTwo, average, Law.ex_prod, ex_law, Law.ex_const]
  have accepts (n ζ) : real n ζ = ζ.ex fun v => (unif (Str (rest n) × Str (seed n))).ex fun r =>
      (D n).accepts v.2 ((s n r.1).function (v.1, r.1) (R n r.2)) := by
    simp only [OracleMachine.accepts, ← OracleMachine.run_start, ex_pr_comm (unif (Str (rest n) × Str (seed n))), pr_unif_prod]
    rfl
  refine (secret.add (independent.trans_abs_le fun _ => (abs_sub_comm _ _).le)).congr fun n => ?_
  rw [alike, sub_add_sub_cancel, accepts, accepts]
  simp only [Law.ex_sub, Law.ex_const, ex_law, Law.ex_prod]

end ApproximateObfuscation
