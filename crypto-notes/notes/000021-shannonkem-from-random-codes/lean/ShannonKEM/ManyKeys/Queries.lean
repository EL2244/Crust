import ShannonKEM.Definitions.ManyKeys
import Shared.Probability.Basic
/-!
# The queries of a run

Two runs stay together until they make a query on which their oracles differ. And a run is unlikely
to query a random point of which it knows nothing.
-/
namespace ShannonKEM.KEM.ManyKeys
variable {I : Interface} {W Ω : Type} (O O' : I.Oracles)

theorem queriesOf_ask (k : I.Kind) (query : I.Query k → W) (answer) (steps) (s : State W) :
    queriesOf O (.ask k query answer :: steps) s =
      ⟨k, s.wires ∘ query⟩ :: queriesOf O steps (s.write answer (O k (s.wires ∘ query))) := rfl

/-- If the oracles agree on the queries that both runs make, then the runs are the same. -/
theorem same_run (steps : List (Step I W)) (s : State W)
    (agree : ∀ q ∈ queriesOf O steps s, q ∈ queriesOf O' steps s → O q.1 q.2 = O' q.1 q.2) :
    steps.foldl (Step.run O) s = steps.foldl (Step.run O') s ∧
      queriesOf O steps s = queriesOf O' steps s := by
  induction steps generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons step steps ih =>
    cases step with
    | ask k query answer =>
      have first : O k (s.wires ∘ query) = O' k (s.wires ∘ query) :=
        agree ⟨k, _⟩ List.mem_cons_self List.mem_cons_self
      simp only [queriesOf_ask, List.foldl_cons, Step.run, ← first, List.cons_inj_right] at agree ⊢
      exact ih _ fun q left right => agree q (.tail _ left) (.tail _ right)
    | _ => exact ih _ agree

theorem pr_asked_le (μ : Law Ω) (k : I.Kind) (point : Ω → Bits (I.Query k)) {p : ℝ} (hp : 0 ≤ p)
    (rare : ∀ q, μ.pr (point · = q) ≤ p * I.cost k) (steps : List (Step I W)) (s : State W) :
    μ.pr (fun ω => ⟨k, point ω⟩ ∈ queriesOf O steps s) ≤ p * ((steps.map Step.cost).sum : ℕ) := by
  induction steps generalizing s with
  | nil => simp [queriesOf]
  | cons step steps ih =>
    rw [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    cases step with
    | ask k' query answer =>
      refine (μ.pr_le_add fun ω asked => List.mem_cons.1 (queriesOf_ask O k' query answer steps s ▸
        asked)).trans (add_le_add ?_ (ih _))
      obtain rfl | other := eq_or_ne k k'
      · exact (μ.pr_mono fun _ same => sigma_mk_injective (β := fun k => Bits (I.Query k)) same).trans
          (rare _)
      · exact (μ.pr_eq_zero fun _ same => other (congrArg Sigma.fst same)).trans_le (by positivity)
    | _ => exact le_add_of_nonneg_of_le (by positivity) (ih _)

end ShannonKEM.KEM.ManyKeys
