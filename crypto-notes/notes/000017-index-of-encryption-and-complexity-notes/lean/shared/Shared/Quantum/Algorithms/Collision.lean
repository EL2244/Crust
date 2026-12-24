import Shared.Quantum.Algorithms.Grover
import Shared.Quantum.Algorithms.Classical

/-! # The collision search of Brassard, Høyer and Tapp

Read the function on a set `T`, and use Grover's search to find another input with one of these values. -/

noncomputable section
namespace Shared.Quantum
open Finset
variable {K X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Reading a table of values takes one query for each. -/
theorem HasQueryAlgorithm.read_table (H : K → X → Y) (T : Finset X) :
    HasQueryAlgorithm (fun k => standardOracle (H k)) (fun k => Law.pure fun x => if x ∈ T then H k x else 0) T.card := by
  induction T using Finset.induction_on with
  | empty => exact (const (Law.pure fun _ => 0)).congr fun _ => by simp
  | insert a T ha ih =>
    rw [card_insert_of_notMem ha]
    refine (ih.bind (fun _ => isUnitary_standardOracle _) fun τ => (read H a).map (Function.update τ a)).congr fun k => ?_
    rw [Law.pure_bind, Law.map_pure]
    refine congrArg Law.pure (funext fun x => ?_)
    by_cases h : x = a
    · subst h; simp
    · simp [h]

variable (Y) in
/-- If a fraction `1 / m²` of the inputs lie outside `T` and collide with an input in `T`, then `|T| + 2m + 1` queries find a
collision with probability at least 1/4. For a two-to-one function of `N` inputs, `|T|` and `m` can be about `N^(1/3)`. -/
theorem collision_search (T : Finset X) {m : ℕ} (hm : 0 < m) :
    ∃ A : QueryAlgorithm (X × Y) (X × X), A.queries ≤ T.card + 2 * m + 1 ∧ ∀ H : X → Y,
      1 ≤ (m : ℝ) ^ 2 * (unif X).pr (fun x => x ∉ T ∧ ∃ t ∈ T, H t = H x) →
        1 / 4 ≤ A.prob (standardOracle H) fun p => p.1 ∈ T ∧ p.2 ∉ T ∧ H p.1 = H p.2 := by
  obtain ⟨G, hG, finds⟩ := grover_search_unknown X hm
  obtain ⟨hit, hit_iff⟩ : ∃ hit : (X → Y) → X → Y → Bool, ∀ τ x y, hit τ x y = true ↔ x ∉ T ∧ ∃ t ∈ T, τ t = y := by
    classical exact ⟨fun τ x y => decide (x ∉ T ∧ ∃ t ∈ T, τ t = y), fun _ _ _ => decide_eq_true_iff⟩
  have search (τ : X → Y) :=
    ((G.hasQueryAlgorithm (O := fun H : X → Y => phaseOracle fun x => hit τ x (H x)) fun _ => isUnitary_phaseOracle _).mono
      hG).substitute (QueryImplements.phaseOracle_of_value (fun H : X → Y => H) (fun x => x) (hit τ))
  obtain ⟨A, hA, e⟩ := (HasQueryAlgorithm.read_table (fun H : X → Y => H) T).bind isUnitary_standardOracle fun τ =>
    (search τ).bind isUnitary_standardOracle fun x =>
      (HasQueryAlgorithm.read (fun H : X → Y => H) x).map fun y => (Classical.epsilon fun t => t ∈ T ∧ τ t = y, x)
  refine ⟨A, hA, fun H many => ?_⟩
  have agrees (t : X) (y : Y) : t ∈ T ∧ (if t ∈ T then H t else 0) = y ↔ t ∈ T ∧ H t = y :=
    and_congr_right fun ht => by rw [ite_eq_left ht]
  simp only [e, Law.pure_bind, Law.map_pure, Law.bind_pure_comp, Law.pr_map, QueryAlgorithm.pr_law, agrees]
  refine (finds _ (by simpa only [hit_iff, agrees] using many)).trans (G.prob_mono _ fun x hx => ?_)
  simp only [hit_iff, agrees] at hx
  exact ⟨(Classical.epsilon_spec hx.2).1, hx.1, (Classical.epsilon_spec hx.2).2⟩

end Shared.Quantum
