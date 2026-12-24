import EvaluationWithoutOT.Dealer.Following

/-!
# A party makes the record (Section 9.5)

A party knows where each exchange of tags stopped, because it took part. The words that it has presented are an adequate
hint, and one leak in each level is enough.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer

variable {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {Msg V : Type} {N g i T : ℕ} {X : Setting Δ μ Msg N g}
  {D : Dialogue (Query Request) (Answer (Option Reply)) V Msg} {δ : ℝ}

namespace Setting

variable (X) in
/-- The party's algorithm, given the messages and its own queries. -/
def insider : Law (List Msg → List (Query Request) → Algorithm (Record Msg Observation)) :=
  X.coins.map fun c messages asked => X.replay c (X.presented asked) 0 messages

/-- Its output has nearly the law of the real record, jointly with the two memories. -/
theorem Follows.close_insider (h : X.Follows D T δ) (pos : 0 < g) (hi : i ≤ T) (p : Party) :
    Close δ (X.insider.bind fun a =>
      D.outcome (μ.map (oracle (services Δ))) i fun s O => (a s.messages (s.asked p)).run O) (X.joint D i) := by
  refine (h.close_joint _ _ fun ω h₀ => ?_).mono (h.ex_miss_le hi)
  have short := hi.trans h.short
  -- The hint is adequate, so the party computes the imitated record.
  have close := close_bind_on_support (X.redraw ω.1) fun O hO => close_replay (D := D) h₀ (alike_of_mem hO) short pos
    (X.fewWords_presented ((execution_asked (Δ := Δ) D ω i p).trans short)) fun H w common => common p
  -- The hint depends only on the execution, so that record has the right law.
  rw [← Law.pr_bind, X.imitatedRecord_law h₀ pos] at close
  exact close

end Setting

theorem Followable.insiderRecord {ok : Set (Query Request)} (h : Followable Δ μ ok T N 1 (1 / ((2 * T + 1 : ℕ) + 1))) :
    HasInsiderRecord (μ.map (oracle (services Δ))) ok T (cheap (services Δ) (replayCost N)) (replayCost N) := by
  intro V Msg D asks i hi
  obtain ⟨X, follows⟩ := h V Msg D asks
  obtain ⟨ideal, indep, close⟩ := follows.indep i hi
  refine ⟨_, ideal, indep, fun p =>
    ⟨X.insider, fun a ha _ _ => ?_, ((follows.close_insider Nat.one_pos hi p).trans close).mono ?_⟩⟩
  · obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 ha
    exact X.replay_asksWithin
  · rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith

end EvaluationWithoutOT.Dealer
