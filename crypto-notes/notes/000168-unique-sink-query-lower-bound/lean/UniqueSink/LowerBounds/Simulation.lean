import UniqueSink.Prediction.Schedule
import Shared.Cryptography.Ideal.Simulation

/-!
# From predictions to classical algorithms

The first half of Proposition 6.2, for any search problem whose secrets are released on a schedule. Answer the queries of each
round by their predictions. The algorithm then knows no more than has been released, so each of its queries is mispredicted with
probability at most `δ`, and its final answer is a solution with probability at most `δ`.
-/

noncomputable section
namespace UniqueSink
open Cryptography

variable {C V X Y : Type} [Finite C] [Finite V] [Nonempty V]

/-- At each of `T` steps, for each point `x`, except with probability `δ` the answer at `x` can be told from the next release,
and `x` is not a solution. This is inequality (6.1). -/
def HoldsOut (time : C → ℕ) (answer : (C → V) → X → Y) (IsSolution : (C → V) → X → Prop) (T : ℕ) (δ : ℝ) : Prop :=
  ∀ t < T, ∀ x J, Predictable time t J δ (answer · x) (¬IsSolution · x)

/-- An algorithm that makes one query at a time, seen as making one query in each round. -/
def oneByOne [Inhabited Y] : QueryAlg X Y X → QueryAlg (List X) (List Y) X :=
  QueryAlg.subst fun x => (QueryAlg.query [x]).map List.headI

theorem run_oneByOne [Inhabited Y] (O : X → Y) (tree : QueryAlg X Y X) : (oneByOne tree).run (List.map O) = tree.run O := by
  simp [oneByOne]

theorem asked_oneByOne [Inhabited Y] (O : X → Y) (tree : QueryAlg X Y X) :
    (oneByOne tree).asked (List.map O) = (tree.asked O).map ([·]) := by
  simp [oneByOne, List.map_eq_flatMap]

namespace HoldsOut
variable {time : C → ℕ} {answer : (C → V) → X → Y} {IsSolution : (C → V) → X → Prop} {T t : ℕ} {δ : ℝ}
  (holds : HoldsOut time answer IsSolution T δ)
include holds

/-- The simulated oracle of a round. -/
theorem exists_simulated (inTime : t < T) : ∃ G : (C → V) → X → Y, KnownAt time (t + 1) G ∧
    ∀ x J, (given time t J).pr (fun I => ¬(answer I x = G I x ∧ ¬IsSolution I x)) ≤ δ := by
  choose g known rare using fun x => Predictable.exists_forall (holds t inTime x)
  exact ⟨fun I x => g x I, fun I J agree => funext fun x => known x agree, rare⟩

/-- An algorithm that starts at step `t`, knowing all that has been released, is unlikely to finish in time. -/
theorem pr_given_le (nonneg : 0 ≤ δ) (tree : QueryAlg (List X) (List Y) X) (t Q : ℕ) (J : C → V) :
    (given time t J).pr (fun I => IsSolution I (tree.run (List.map (answer I))) ∧
      (tree.asked (List.map (answer I))).flatten.length ≤ Q ∧ t + (tree.asked (List.map (answer I))).length < T) ≤
        (Q + 1) * δ := by
  classical
  induction tree generalizing t Q J with
  | ret x =>
    by_cases inTime : t < T
    · obtain ⟨G, -, rare⟩ := holds.exists_simulated inTime
      exact ((Law.pr_mono _ fun I wins right => right.2 wins.1).trans (rare x J)).trans
        (le_mul_of_one_le_left nonneg (by simp))
    · exact (Law.pr_eq_zero _ fun I wins => inTime wins.2.2).trans_le (by positivity)
  | ask xs next ih =>
    simp only [QueryAlg.run, QueryAlg.asked, List.flatten_cons, List.length_append, List.length_cons]
    by_cases overrun : T ≤ t ∨ Q < xs.length
    · exact (Law.pr_eq_zero _ fun I wins => by omega).trans_le (by positivity)
    obtain ⟨G, known, rare⟩ := holds.exists_simulated (t := t) (by omega)
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le (by omega : xs.length ≤ Q)
    -- Either a query of this round is mispredicted, or the algorithm goes on to win with the predicted answers.
    let Wins (ys : List Y) (I : C → V) := IsSolution I ((next ys).run (List.map (answer I))) ∧
      ((next ys).asked (List.map (answer I))).flatten.length ≤ Q ∧ t + 1 + ((next ys).asked (List.map (answer I))).length < T
    have now : (given time t J).pr (fun I => ∃ x ∈ xs.toFinset, answer I x ≠ G I x) ≤ xs.length * δ :=
      (Law.pr_exists_mem_le_card_mul _ _ fun x _ => (Law.pr_mono _ fun I wrong right => wrong right.1).trans (rare x J)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 xs.toFinset_card_le) nonneg)
    have later : (given time t J).pr (fun I => Wins (xs.map (G I)) I) ≤ (Q + 1) * δ := by
      rw [← given_bind_given, Law.pr_bind]
      refine Law.ex_le_const _ fun J' => (Law.pr_mono_support _ fun I possible => ?_).trans (ih (xs.map (G J')) (t + 1) Q J')
      rw [known (agreeAt_of_mem_support possible)]
      exact id
    refine (Law.pr_le_add _ fun I wins => or_iff_not_imp_left.2 fun right => ?_).trans
      ((add_le_add now later).trans_eq (by push_cast; ring))
    rw [← List.map_congr_left (f := answer I) (g := G I) (by simpa using right)]
    exact ⟨wins.1, by omega, by omega⟩

/-- **Proposition 6.2, for classical algorithms.** -/
theorem classical_rounds (nonneg : 0 ≤ δ) (tree : QueryAlg (List X) (List Y) X) (Q : ℕ) :
    (unif (C → V)).pr (fun I => IsSolution I (tree.run (List.map (answer I))) ∧
      (tree.asked (List.map (answer I))).flatten.length ≤ Q ∧ (tree.asked (List.map (answer I))).length < T) ≤ (Q + 1) * δ := by
  rw [← unif_bind_given (time := time) (t := 0), Law.pr_bind]
  exact Law.ex_le_const _ fun J => by simpa only [zero_add] using holds.pr_given_le nonneg tree 0 Q J

theorem classical [Inhabited Y] (nonneg : 0 ≤ δ) (tree : QueryAlg X Y X) {Q : ℕ} (inTime : Q < T) :
    (unif (C → V)).pr (fun I => IsSolution I (tree.run (answer I)) ∧ (tree.asked (answer I)).length ≤ Q) ≤ (Q + 1) * δ := by
  refine (Law.pr_mono _ fun I wins => ?_).trans (holds.classical_rounds nonneg (oneByOne tree) Q)
  rw [run_oneByOne, asked_oneByOne, List.length_map, ← List.flatMap_def, List.flatMap_singleton']
  exact ⟨wins.1, wins.2, wins.2.trans_lt inTime⟩

end HoldsOut
end UniqueSink
