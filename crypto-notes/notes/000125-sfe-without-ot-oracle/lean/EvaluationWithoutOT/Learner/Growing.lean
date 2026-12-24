import EvaluationWithoutOT.Learner.Queries
import EvaluationWithoutOT.Learner.Learning

/-!
# When Eve can make her observations herself

In the analysis, Eve's observations are simply handed to her. If she can also obtain them from the oracle, then she can
keep her record while the protocol runs.
-/

namespace EvaluationWithoutOT

variable {Addr Req Ans Obs V Msg : Type} {S : ℕ → Service Addr Req Ans} {A : ℕ → Analysis Addr Req Ans Obs}
  {μ : Law (Tables Addr)} {known : Finset Key} {s : ℕ}

/-- The memories are nearly independent given anything that equals Eve's record when there is no collision. -/
theorem Learns.nearlyIndep {D : Dialogue (Query Req) (Answer Ans) V Msg} {plan : Plan Msg Obs} {i : ℕ} {δ ε : ℝ}
    (h : Learns S A μ known s D plan i δ) (le : δ + δ ≤ ε) {eve : List Msg → (Query Req → Answer Ans) → Record Msg Obs}
    (computes : ∀ O ∈ μ.support, (∀ κ ≤ s, CollisionFree S O κ) → ∀ l, l.length = i →
      eve l (oracle S O) = record plan (look S known (fun H => (A H.κ).observe) O) l) :
    NearlyIndepGiven ε (D.outcome (μ.map (oracle S)) i fun state => eve state.messages) := by
  obtain ⟨ideal, indep, close⟩ := h.indep
  refine ⟨ideal, indep, (Close.trans (ε := δ) ?_ close).mono le⟩
  rw [show D.outcome (μ.map (oracle S)) i _ = (μ.prod D.starts).map fun ω =>
    (eve (D.run (oracle S ω.1) ω.2 i).messages (oracle S ω.1), (D.run (oracle S ω.1) ω.2 i).memory alice,
      (D.run (oracle S ω.1) ω.2 i).memory bob) from Law.ext' fun _ => rfl]
  refine (close_map_map _ _ _).mono (le_trans (Law.pr_mono_support _ fun ω mem => mt fun keepsUp => ?_) h.keepsUp)
  exact Prod.ext (computes ω.1 (Law.mem_support_prod.1 mem).1 keepsUp.free _ (D.length_messages ..)) rfl

/-- Suppose that every dialogue is learned by a plan with `n` marks for each message, and that each observation takes
`c` requests. Then Eve has a growing record. -/
theorem hasGrowingRecord_of_plans {ok : Set (Query Req)} {s' t n c q : ℕ} (source : IsSource S s' μ known)
    (plans : ∀ (V Msg : Type) (D : Dialogue (Query Req) (Answer Ans) V Msg), D.AsksOnly ok →
      ∃ plan : Plan Msg Obs, plan.Bounded s t n ∧ ∀ i ≤ t, Learns S A μ known s D plan i (1 / (t + 1)))
    (observable : ∀ κ ≤ s, ∀ st : Status, st.Few (t * n * (t + 1)) → Observable (S κ) st.known c ((A κ).observe st))
    (precise : 2 * s + 1 ≤ t) (price : s + c ≤ q) (count : (t * n + 1) * (t * n * (c + 3)) ≤ q) :
    HasGrowingRecord (μ.map (oracle S)) ok s (cheap S q) q := by
  intro V Msg D asks
  obtain ⟨plan, bounded, learns⟩ := plans V Msg D asks
  -- Eve reads the public keys of the known keys off any possible tables.
  obtain ⟨O₀, possible⟩ := μ.support_nonempty
  obtain ⟨see, few, correct⟩ := exists_eve S known (O₀ <| .gen ·) (fun H => (A H.κ).observe) bounded
    fun H st small => observable _ small st
  choose eve within computes using fun l : List Msg => few (l.take s) (by rw [List.length_take]; omega)
  replace computes {l : List Msg} (short : l.length ≤ s) (O) : (eve l).run O = record plan (see O) l := by
    rw [computes, List.take_of_length_le short]
  obtain ⟨earlier, recalls⟩ := exists_earlier plan
  refine ⟨_, eve, earlier, fun l => (within l).mono (fun _ h => Nat.le_trans h price) count, fun l O i short => ?_,
    fun i le => (learns i (by omega)).nearlyIndep (eve := fun l O => (eve l).run O) ?_ fun O mem free l length => ?_⟩
  · rw [computes short, computes ((List.length_take_le' ..).trans short), recalls]
  · have precise : (2 * s + 1 : ℝ) ≤ t := by exact_mod_cast precise
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · exact (computes (by omega) _).trans (correct O (fun k hk => source.fixed k hk _ mem _ possible) free l (by omega))

end EvaluationWithoutOT
