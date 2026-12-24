import EKEX.Sessions.Levels
import EKEX.Sessions.Quantum.Test
import EKEX.Sessions.Classical.Test

/-! # If Bob's string is hard to find, the keys look random

A key is a hash of Bob's string, so Eve can tell it from a random one only by querying that string. The proof has three steps.

1. The game with many sessions comes down to one accepted batch, with everything else wired in (`advantage_le`).
2. What Eve gains from that batch is at most the probability of finding Bob's string among her queries. If they are classical,
   they can be listed (`Strategy.Lists.gain_le`). If they are in superposition, they are measured weakly, at 161 strengths
   (`Strategy.Circuit.gain_le`).
3. Listing or measuring them takes a circuit that is not much larger than Eve (`amplifiesCounts`, `amplifiesTest`).

That no such circuit finds the string is the direct product theorem, which is a hypothesis here. Correctness is in
`Sessions/Correctness.lean`. -/

noncomputable section
namespace EKEX
open Complexity
set_option exponentiation.threshold 300

/-- No test of size `U` that reads the messages and a string is drawn to Bob's string. If its probabilities of accepting sum to
`Γ ≤ most` over all strings, it accepts his with probability at most `a Γ + e`. -/
def Protocol.HardToDetect (P : Protocol) (O : Observers) (U V most a e : ℝ) (slack : ℕ := 1) : Prop :=
  ∀ K : P.Messages × (Fin P.runs → Bool) → Law Bool, O.AmplifiesTest K U V slack →
    ∀ Γ, 0 ≤ Γ → Γ ≤ most → (∀ m, ∑ x, (K (m, x)).pr (· = true) ≤ Γ) →
      (P.onAccepted fun m x => (K (m, x)).pr (· = true)) ≤ a * Γ + e

/-- A list of `q` guesses, whose matches at `k` positions can be counted in size `U`, has Bob's string with probability at most `e`. -/
def Protocol.HardToGuess (P : Protocol) (O : Observers) (k : ℕ) (U V q e : ℝ) (slack : ℕ := 1) : Prop :=
  ∀ guesses : P.Messages → Law (List (Fin P.runs → Bool)), O.AmplifiesCounts guesses k U V slack →
    (∀ m, ∀ l ∈ (guesses m).support, l.length ≤ q) → (P.onAccepted fun m x => (guesses m).pr (x ∈ ·)) ≤ e

variable {G : EKEX.GateSet} {P : Protocol} {n : ℕ} (hW : P.runs ≤ 696) (short : len P.Messages ≤ 2 ^ 60)
include hW short

section OneBatch
variable {In : Type} [Bits In] {eve : Strategy In n} {U V Q e : ℝ} {slack : ℕ} (C : Setting P In n)

/-- One batch, for quantum queries. Eve's size and her number of queries are kept apart. -/
theorem quantum_gain_le {q size : ℕ} {a : ℝ} (E : eve.Circuit G q size)
    (hard : P.HardToDetect (observers G) U V (20 * Q ^ 2) a e slack) (few : q ≤ Q) (many : 1000 ≤ Q) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hU : size + 2 ^ 87 * (10 * slack + 6) ≤ U) (hV : 2 ^ 11 * size + 2 ^ 98 * (slack + 1) ≤ V) :
    (P.onAccepted fun m x => |C.gain eve m x|) ≤ a * (20 * Q ^ 2) + 114 * e + 2 * Q / 2 ^ 160 :=
  E.gain_le hW C few many ha he fun i hi f hf => by
    simpa only [E.pr_detector] using hard _ (E.amplifiesTest hW C short hi hf hU hV)

/-- One batch, for classical queries. -/
theorem classical_gain_le {N s k : ℕ} {q : ℝ} {asked : Finset (Fin n)} {queries : Hash → In × Keys n → Fin N → Block}
    (lists : eve.Lists queries) (ordinary : eve.Ordinary q asked) (circuit : HashCirc queries s)
    (hard : P.HardToGuess (observers G) k U V Q e slack) (few : N ≤ Q)
    (hU : s + N * (2 * k + 12) + 2 ^ 87 * (10 * slack + 6) ≤ U) (hV : 2 ^ 98 * (slack + 1) ≤ V) :
    (P.onAccepted fun m x => |C.gain eve m x|) ≤ e :=
  lists.gain_le hW C ordinary fun y => hard _ (C.amplifiesCounts G hW short circuit y hU hV) fun m l hl => by
    obtain ⟨H, rfl⟩ := mem_support_law.1 hl
    rwa [List.length_ofFn]

end OneBatch

variable (fails : (P.batch.pr fun B => ¬P.Accepts B) ≤ 1 / 250) (I : Implementation P) (admissible : I.Admissible) (hn : n ≤ 2 ^ 32)
include fails admissible hn

theorem quantum_security_of_hard
    (hard : ∀ T : ℝ, 2 ^ 43 ≤ T → T ≤ 2 ^ 128 →
      P.HardToDetect (observers G) (40 * T + 2 ^ 92) (2 ^ 17 * T + 2 ^ 135) (20 * (T / 2 ^ 10) ^ 2) (1 / 2 ^ 273) (T / 2 ^ 169))
    (eve : QuantumEve G (Fin n → I.Transcript) n) : I.advantage eve.strategy ≤ eve.gates / 2 ^ 128 := by
  obtain ⟨circuit⟩ := eve.compiled
  obtain ⟨asked, requests, asks⟩ := eve.asks
  have queries : (2 : ℝ) ^ 10 * eve.queries ≤ eve.gates := by exact_mod_cast eve.queries_le
  have size : (eve.watchedSize : ℝ) ≤ 39 * eve.gates + 2 ^ 44 := by exact_mod_cast eve.watchedSize_le hn
  refine I.advantage_le_div (circuit.ordinary asks) hn hW admissible fails (by linarith [eve.queries.cast_nonneg (α := ℝ)])
    (by exact_mod_cast requests) (by norm_num) (by norm_num) fun T above low high C => ?_
  have T0 : 0 ≤ T := by linarith
  refine (quantum_gain_le hW short C circuit (hard T low high) (by linarith) (by linarith) (by positivity) (by positivity)
    (by push_cast; linarith) (by push_cast; linarith)).trans ?_
  linarith [mul_le_mul_of_nonneg_left high T0]

theorem classical_security_of_hard
    (hard : ∀ T : ℝ, 2 ^ 43 ≤ T → T ≤ 2 ^ 143 →
      P.HardToGuess (observers G) 280 (2.15 * T + 2 ^ 92) (2400 * T + 2 ^ 135) (T / 2 ^ 10) (0.98 * T / 2 ^ 175))
    (eve : ClassicalEve (Fin n → I.Transcript) n) : I.advantage eve.strategy ≤ eve.gates / 2 ^ 143 := by
  obtain ⟨N, s, _, asked, lists, ordinary, circuit, queries, size, requests⟩ := eve.listed
  have queries : (2 : ℝ) ^ 10 * N ≤ eve.gates := by
    exact_mod_cast (queries ▸ (ClassicalStep.sums_le eve.steps).1 : 2 ^ 10 * N ≤ eve.gates)
  have size : (32 : ℝ) * s ≤ 49 * eve.gates := by
    exact_mod_cast (size ▸ (ClassicalStep.sums_le eve.steps).2 : 32 * s ≤ 49 * eve.gates)
  refine I.advantage_le_div ordinary hn hW admissible fails (by linarith [N.cast_nonneg (α := ℝ)])
    (by exact_mod_cast requests) (by norm_num) (by norm_num) fun T above low high C => ?_
  exact (classical_gain_le hW short C lists ordinary circuit (hard T low high) (by linarith) (by push_cast; linarith)
    (by push_cast; linarith)).trans (by linarith)

end EKEX
