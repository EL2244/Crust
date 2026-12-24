import SemiHonest.Vote.Task
import SemiHonest.NoOracle.Prefixes
import SemiHonest.Background.Security

/-!
# What the transcript of a vote must hide, and what it must show

These are the facts (a) to (d) in the proof of Theorem 7.1(ii). They are all that the proof needs from security.
-/

noncomputable section
namespace SemiHonest.Vote
open Classical

variable {κ : ℕ} {M : Type} {ε : ℝ}

/-- The transcripts keep the three secrets of the vote, and show an outright vote, each up to an error of order `ε`. -/
structure KeepsSecrets (T : Transcripts (Proposal κ) (Ballot κ) M) (ε : ℝ) : Prop where
  /-- (a) If Alice supplied the key, she does not learn how Bob arrived at his vote. -/
  ballot : ∀ m z i, Close (2 * ε) (T.law (m, some z) (.inr (z, i))) (T.law (m, some z) (.inl (m i)))
  /-- (b) If Bob votes yes outright, he does not learn which kind of key it was. -/
  kind : ∀ m, Close (2 * ε) ((unif (Key κ)).bind fun z => T.law (m, some z) (.inl true)) (T.law (m, none) (.inl true))
  /-- (c) If the key was drawn and the vote is no, he does not learn the document. -/
  document : ∃ ν, ∀ m, Close ε (T.law (m, none) (.inl false)) ν
  /-- (d) Some event tells a no from a yes. -/
  shows_vote : ∀ m z, ∃ E : List M → Prop,
    (T.law (m, some z) (.inl false)).pr (¬E ·) + (T.law (m, some z) (.inl true)).pr E ≤ 2 * ε

theorem keepsSecrets_of_secure {P : Protocol (Proposal κ) (Ballot κ) (Outcome κ) (Outcome κ)} (no : P.NoOracle)
    (secure : P.Secure (vote κ) 0 ε) : KeepsSecrets no.transcripts ε := by
  have ⟨simA, simB, sim⟩ := secure
  have alice (x y) : Close ε (no.transcripts.law x y) ((vote κ x y).bind fun o => (simA x o.1).map (·.2.transcript)) :=
    (sim x y).1.close_snd.map (·.1.transcript)
  have bob (x y) : Close ε (no.transcripts.law x y) ((vote κ x y).bind fun o => (simB y o.2).map (·.2.transcript)) :=
    (sim x y).2.close_snd.map (·.1.transcript)
  refine ⟨fun m z i => ?_, fun m => ?_, ⟨(simB (.inl false) none).map (·.2.transcript), fun m => ?_⟩, fun m z => ?_⟩
  · have same : vote κ (m, some z) (.inr (z, i)) = vote κ (m, some z) (.inl (m i)) := by simp [vote_supplied, tally]
    exact two_mul ε ▸ (same ▸ alice _ _).trans (alice _ _).symm
  · have same : vote κ (m, none) (.inl true) = (unif (Key κ)).bind fun z => vote κ (m, some z) (.inl true) := by
      ext φ
      simp [vote_supplied, vote_drawn, tally, outcome]
    exact two_mul ε ▸ (Close.bind _ fun z => bob (m, some z) (.inl true)).trans (same ▸ bob (m, none) (.inl true)).symm
  · simpa [vote_drawn, tally, outcome] using bob (m, none) (.inl false)
  · -- Alice's output gives the vote, and it can be sampled from the transcript.
    obtain ⟨out, hout⟩ := no.exists_output_rule (m, some z)
    have right (v) : Close ε ((no.transcripts.law (m, some z) (.inl v)).bind out) (.pure (some (v, m, z))) := by
      have := (secure.close_outputs (m, some z) (.inl v)).map Prod.fst
      rwa [Law.map_map, hout, vote_supplied] at this
    have far := (((right false).symm.trans ((close_statDist _ _).bind_left out)).trans (right true)).pr_le
      (· = some (false, m, z))
    rw [statDist_eq_pr_sub_pr, Law.pr_pure, Law.pr_pure, ite_eq_left rfl, ite_eq_right (by simp)] at far
    refine ⟨fun t => (no.transcripts.law (m, some z) (.inl true)).mass t <
      (no.transcripts.law (m, some z) (.inl false)).mass t, ?_⟩
    rw [Law.pr_not]
    linarith

end SemiHonest.Vote
