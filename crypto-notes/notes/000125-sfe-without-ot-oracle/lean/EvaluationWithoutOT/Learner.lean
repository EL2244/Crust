import EvaluationWithoutOT.Learner.Process.Comparison
import EvaluationWithoutOT.Learner.Growing
import Shared.LinearAlgebra.Growth

/-!
# An eavesdropper who makes the views independent

This is Theorem 7.4, and also Lemmas 9.2 and 9.3. The paper builds a process for each of its oracles. Here one process
serves both, and an oracle has to supply only the three properties of a single session in `Learner/OneSession`.

`Eve` defines the eavesdropper, `Learning` says what she achieves, and `Queries` counts her queries. She is analyzed in
an idealized execution, in the folder `Process`.

* `Logs` and `Stages` define the process, in which the parties answer their own queries.
* `Evidence`, `Pairing`, `Product` and `Laws` prove the product property. By `Crossing`, the views are then nearly
  independent whenever nothing is heavy.
* `Luck`, `Clean` and `Steps` show that the process rarely leaves the real execution.
* `Heavy` and `Plan` choose Eve's marks so that nothing is heavy when a move begins.
-/

namespace EvaluationWithoutOT
open Shared Process

variable {Addr Req Ans Obs : Type}

variable (Addr Req Ans Obs) in
/-- **The eavesdropper.** For every dialogue there is a plan with polynomially many marks such that, after every move,
the two memories are nearly independent given Eve's record. -/
theorem learner : ∃ q, PolyBounded q ∧ ∀ (S : ℕ → Service Addr Req Ans) (A : ℕ → Analysis Addr Req Ans Obs) μ known s t,
    s ≤ t → Learnable S A μ known s t (q t) →
    ∀ (V Msg : Type) (D : Dialogue (Query Req) (Answer Ans) V Msg), D.AsksOnly (analyzed A s) →
      ∃ plan : Plan Msg Obs, plan.Bounded s t (q t) ∧ ∀ i ≤ t, Learns S A μ known s D plan i (1 / (t + 1)) := by
  refine ⟨fun t => scaleFor t ^ 27, by unfold scaleFor; fun_prop, fun S A μ known s t le learnable V Msg D asks => ?_⟩
  let E : Setting Addr Req Ans Obs := ⟨S, A, μ, known, s, t, scaleFor t ^ 27, le, lt_scaleFor_pow t, learnable⟩
  have scale : Scale E (scaleFor t) := ⟨le_rfl, le_rfl⟩
  have allowed (l v) : E.Allowed (D.ask l v) := ⟨(asks l v).2, (asks l v).1⟩
  -- In the process, Eve marks until nothing is heavy.
  obtain ⟨plan, bounded, stages⟩ := exists_plan scale allowed
  refine ⟨plan, bounded.mono le_rfl (Nat.pow_le_pow_right scale.pos (by omega)), fun i le => ?_⟩
  obtain ⟨X, regular, planned⟩ := stages i le
  -- Then the views are nearly independent, and the process is probably still the real execution.
  refine planned.learns regular.valid (regular.independent scale) ?_ ?_ <;>
    linarith [regular.safe, regular.safe_move scale le allowed, scale.error_le le, tiny_nonneg (scaleFor t) 3]

/-! ## A growing record -/

/-- The analysis covers all requests to `S`, with words of length at most `b`. While there are at most `n` words, Eve
can make her observations with `c` requests. And unless she can try all keys as well, a tag takes `n` tries to guess. -/
structure Analysis.Practicable (A : Analysis Addr Req Ans Obs) (S : Service Addr Req Ans) (b n c : ℕ) : Prop where
  allowed : A.allowed = Set.univ
  sound : A.Sound S b
  unguessable : c ≤ S.keys → A.Unguessable S.sessionLaw n
  observable : ∀ st : Status, st.Few n → Observable S st.known c (A.observe st)

/-- For dialogues of size `s`, words have length at most `t`, Eve handles at most `n` of them, and her cost is `Y s`. -/
private theorem exists_sizes {b c q : ℕ → ℕ} (hb : PolyBounded b) (hc : PolyBounded c) (hq : PolyBounded q) :
    ∃ Y, PolyBounded Y ∧ ∀ s, ∃ t n, 2 * s + 1 ≤ t ∧ (∀ κ ≤ s, b κ ≤ t) ∧ s + q t + t * q t * (t + 1) ≤ n ∧
      s + c n + q t + (t * q t + 1) * (t * q t * (c n + 3)) ≤ Y s := by
  obtain ⟨b', hb', mono, above⟩ := hb.exists_monotone
  have ht : PolyBounded fun s => 2 * s + 1 + b' s := by fun_prop
  have hqt := hq.comp ht
  have hcn := hc.comp ((PolyBounded.id.add hqt).add ((ht.mul hqt).mul ht.succ))
  exact ⟨_, ((PolyBounded.id.add hcn).add hqt).add ((ht.mul hqt).succ.mul ((ht.mul hqt).mul (hcn.add (.const 3)))),
    fun s => ⟨2 * s + 1 + b' s, _, Nat.le_add_right ..,
      fun κ le => ((above κ).trans (mono le)).trans (Nat.le_add_left ..), le_rfl, le_rfl⟩⟩

/-- **Theorem 7.4,** for any oracle that has a practicable analysis at polynomial cost. We count only Eve's queries, and
we compare each moment with an ideal law separately, which is all that the attacks need. -/
theorem records_of_observable (S : ℕ → Service Addr Req Ans) {b : ℕ → ℕ} (hb : PolyBounded b)
    (h : ∃ c, PolyBounded c ∧ ∀ n, ∀ κ ≤ n, ∃ A : Analysis Addr Req Ans Obs, A.Practicable (S κ) (b κ) n (c n)) :
    Records S Set.univ HasGrowingRecord := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨q, hq, learner⟩ := learner Addr Req Ans Obs
  obtain ⟨Y, hY, sizes⟩ := exists_sizes hb hc hq
  refine ⟨Y, hY, fun s μ known source => ?_⟩
  obtain ⟨t, n, precise, short, words, cost⟩ := sizes s
  obtain ⟨A, practicable⟩ : ∃ A : ℕ → Analysis Addr Req Ans Obs, ∀ κ ≤ s, (A κ).Practicable (S κ) (b κ) n (c n) := by
    choose A hA using fun κ => h n (min κ s) (by omega)
    exact ⟨A, fun κ le => by simpa only [min_eq_left le] using hA κ⟩
  have learnable : Learnable S A μ known s t (q t) :=
    { source := source.mono (by omega)
      sound := fun κ le => (practicable κ le).sound.of_le (short κ le)
      unguessable := fun k le valid new =>
        have manyKeys := (source.spread k (by omega) valid new).1
        ((practicable _ le).unguessable (by omega)).of_le (by omega) }
  exact hasGrowingRecord_of_plans source.toIsSource
    (fun V Msg D asks => learner S A μ known s t (by omega) learnable V Msg D fun l v =>
      mem_analyzed (fun κ le => (practicable κ le).allowed) (asks l v).2)
    (fun κ le st few => (practicable κ le).observable st (Few.of_le few (by omega))) precise (by omega) (by omega)

end EvaluationWithoutOT
