import OneWayActions.Eve.OneTrial
import OneWayActions.Votes.Rehearsals
import Shared.Probability.Part

/-!
# Eve rehearses

Lemma 5.5 holds on average over the oracle, but the protocol is chosen after the oracle. So Eve first reads the small tables,
and then runs the protocol and her attack on it a random number of times, with her own coins. Only then does she turn to the
real transcript. This is the machine `E` of Section 6.2. By the martingale inequality of `Votes/Rehearsals`, it works for all
but an exponentially small fraction of the oracles.
-/

noncomputable section
namespace OneWayActions.Hashing.Plan
open Cryptography Classical

variable {H : Hashing} {C : Type} [Finite C] [Nonempty C] (P : H.Plan C)

/-- Eve starts by reading the small tables. -/
def start : List H.Query := H.smallQueries P.Q P.q

/-- The coins of a trial are those of the parties, and the number of Eve's stages. -/
abbrev TrialCoins : Type := (Party → C) × Fin P.J

/-- A trial runs the protocol and then Eve. Its score is the paper's `X`, moved into `[0, 1]`. -/
def trial (h : H.History) (c : P.TrialCoins) : H.Alg ℝ :=
  (P.protocol.play c.1).bind fun o => (P.guess h o.transcript c.2).map fun guess =>
    ((if guess ≠ o.key bob then 1 else 0) + 4 * (1 - if o.key alice ≠ o.key bob then 1 else 0)) / 5

/-- Eve's coins: the number of rehearsals, coins for them, and the number of stages of the real attack. -/
abbrev Coins : Type := Fin P.k × (Fin P.k → P.TrialCoins) × Fin P.J

/-- The rehearsals. -/
def rehearsals (i : Fin P.k) (coins : Fin P.k → P.TrialCoins) : H.Alg H.History :=
  rehearse P.start P.trial (List.ofFn fun l : Fin i => coins (l.castLE i.2.le))

/-- **The eavesdropper.** -/
def eavesdropper (t : List Bool) (r : P.Coins) : H.Alg Bool := (P.rehearsals r.1 r.2.1).bind fun h => P.guess h t r.2.2

/-- The probability that she guesses Bob's key. -/
def success (F : Table H.Query) : ℝ := (P.protocol.outcome (oracle F)).ex fun o =>
  (unif P.Coins).pr fun r => (P.eavesdropper o.transcript r).run (oracle F) = o.key bob

variable {P} {F : Table H.Query}

/-! ## The history after some rehearsals -/

/-- The history is the list of all queries so far, with their answers. -/
theorem trace_rehearse (earlier : List P.TrialCoins) :
    (rehearse P.start P.trial earlier).trace (oracle F) = (rehearse P.start P.trial earlier).run (oracle F) := by
  induction earlier with
  | nil => simp [rehearse, QueryAlg.trace]
  | cons c earlier ih =>
    simp only [rehearse, QueryAlg.trace_bind, ih]
    simp [QueryAlg.trace]

/-- Each trial adds at most the same amount to it. -/
theorem bounds_rehearse (valid : F.Valid) (earlier : List P.TrialCoins) :
    P.Bounds ((rehearse P.start P.trial earlier).run (oracle F)) (P.Q + earlier.length * P.trialLength) := by
  induction earlier with
  | nil =>
    rw [rehearse, run_askAll]
    refine (Eve.bounds_nil.askAll valid (l := P.start) (List.forall_mem_map.2 fun z mem => ?_)).mono ?_
    · exact P.isArena.encode_mem z (Finset.mem_filter.1 (Finset.mem_toList.1 mem)).2
    · simpa [start, smallQueries] using (Finset.card_filter_le _ _).trans (H.card_small_le P.Q)
  | cons c earlier ih =>
    simp only [rehearse, QueryAlg.run_bind, QueryAlg.run_map, QueryAlg.run_withTrace]
    rw [trial, QueryAlg.trace_bind, QueryAlg.trace_map]
    refine ((ih.guess valid _ c.2.2).insert valid (P.cost c.1) (P.inside c.1)).mono (le_of_eq ?_)
    rw [List.length_cons, Parameters.trialLength]
    ring

/-- So Lemma 5.5 applies to every trial. -/
theorem before_rehearse (proper : F.Proper) {earlier : List P.TrialCoins} (few : earlier.length ≤ P.k) :
    P.Before ((rehearse P.start P.trial earlier).run (oracle F)) F := by
  have bounds : P.Bounds _ P.historyLength :=
    (bounds_rehearse proper.valid earlier).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _)
  refine ⟨⟨proper, agrees_run_rehearse _ _ _ _, fun z small short => ?_,
    (bounds.mono (Nat.le_add_right _ P.trialLength)).card_le.trans P.enough.strings_le⟩, bounds⟩
  refine History.mem_strings.2 ⟨.encode z, oracle F (.encode z), ?_, Finset.mem_singleton_self _⟩
  clear few bounds
  induction earlier with
  | nil => simp [rehearse, start, smallQueries, small, short]
  | cons c earlier ih => simp [rehearse, ih]

/-- The total size of Eve's queries. -/
theorem cost_eavesdropper (proper : F.Proper) (t : List Bool) (r : P.Coins) :
    (((P.eavesdropper t r).asked (oracle F)).map Query.size).sum ≤ P.totalLength * P.s := by
  have bounds : P.Bounds ((P.eavesdropper t r).trace (oracle F)) P.totalLength := by
    rw [eavesdropper, QueryAlg.trace_bind, rehearsals, trace_rehearse]
    exact ((before_rehearse proper (by simp)).bounds.guess proper.valid t r.2.2.2).mono
      (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  refine (List.sum_le_length_nsmul _ P.s (List.forall_mem_map.2 fun i mem => ?_)).trans
    (Nat.mul_le_mul_right _ (by simpa using bounds.length_le))
  exact (bounds.size_le (i, oracle F i) (QueryAlg.mem_trace.2 ⟨mem, rfl⟩)).trans (max_le le_rfl P.enough.fits)

/-! ## The score -/

/-- The mean score of a trial, in terms of Eve's failure and the parties' error. -/
theorem ex_trial (h : H.History) : ((unif P.TrialCoins).ex fun c => (P.trial h c).run (oracle F)) =
    ((unif (Party → C)).ex (P.failure h F) + 4 * (1 - P.protocol.error (oracle F))) / 5 := by
  unfold failure real
  simp only [trial, QueryAlg.run_bind, QueryAlg.run_map, Law.ex_div_const, Law.ex_add, Law.ex_const_mul, Law.ex_sub,
    Law.ex_const, ex_unif_pair, QueryProtocol.error, QueryProtocol.outcome, Law.pr_eq, ex_law]
  congr 4
  exact Law.ex_congr _ fun _ => (Law.ex_congr _ fun _ => by congr).trans (Law.ex_const _ _)

/-- The real attack is just one more trial. -/
theorem one_sub_success : 1 - P.success F = (unif (Fin P.k)).ex fun i => ((unif P.TrialCoins).iid (Fin i)).ex fun earlier =>
    (unif (Party → C)).ex (P.failure ((rehearse P.start P.trial (List.ofFn earlier)).run (oracle F)) F) :=
  calc 1 - P.success F
      = (unif (Party → C)).ex fun c => (unif P.Coins).pr fun r =>
          (P.eavesdropper (P.real F c).transcript r).run (oracle F) ≠ (P.real F c).key bob := by
        simp only [success, real, QueryProtocol.outcome, ex_law, ne_eq, Law.pr_not, Law.ex_sub, Law.ex_const]
    _ = (unif (Party → C)).ex fun c => (unif (Fin P.k)).ex fun i => (unif (Fin P.k → P.TrialCoins)).ex fun coins =>
          P.failure ((P.rehearsals i coins).run (oracle F)) F c := by
        simp only [pr_unif_prod, eavesdropper, QueryAlg.run_bind, failure]
    _ = _ := by
        refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun i => (Law.ex_comm _ _ _).trans ?_)
        rw [← unif_fun, ← law_restrict (Fin.castLE_injective i.2.le)]
        rfl

/-- So the mean score of a random trial measures Eve's success. -/
theorem meanScore_eq : meanScore P.start P.trial (unif P.TrialCoins) P.k (oracle F) =
    (1 - P.success F + 4 * (1 - P.protocol.error (oracle F))) / 5 := by
  simp only [meanScore, ex_trial, one_sub_success, Law.ex_div_const, Law.ex_add, Law.ex_const]

/-- **For almost every table, Eve wins or the parties disagree.** By Lemma 5.5 each trial has mean score at most 0.85, given
the earlier ones. For a table on which the protocol is correct and secure, the mean score is at least 0.86. -/
theorem unlikely_failure {T : ℕ} (many : 40000 * T ≤ P.k) :
    Unlikely (fun F => P.protocol.error (oracle F) ≤ 0.02 ∧ P.success F ≤ 0.6) (1 / 2 ^ T) := by
  have many' : (40000 * T : ℝ) ≤ P.k := by exact_mod_cast many
  refine (unlikely_meanScore P.start P.trial (unif P.TrialCoins) P.k P.arena (a := 0.85) (ε := 0.01) (t := T) (by norm_num)
    (by linarith) (fun h c O => ?_) ?_).mono (fun F _ ⟨correct, secure⟩ => ?_) le_rfl
  · simp only [trial, QueryAlg.run_bind, QueryAlg.run_map]
    split_ifs <;> norm_num
  · rintro F₀ proper earlier few _ rfl
    simp only [ex_trial, Law.ex_div_const, Law.ex_add, Law.ex_const_mul, Law.ex_sub, Law.ex_const]
    linarith [(before_rehearse proper few.le).ex_failure_le]
  · rw [meanScore_eq]
    linarith

end OneWayActions.Hashing.Plan
