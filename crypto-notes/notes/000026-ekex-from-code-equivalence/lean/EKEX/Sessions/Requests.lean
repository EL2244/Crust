import EKEX.Sessions.Strategies

/-! # How an attacker's output depends on the keys

She sees the keys only through requests, and each session answers one request. Two facts follow, for any kind of attacker. -/

noncomputable section
namespace EKEX
open Function
variable {n : ℕ} {asked : Finset (Fin n)}

/-- `Φ` depends only on the keys of the sessions in `asked`, and never on a session's Test and Reveal together. -/
structure Asks (asked : Finset (Fin n)) (Φ : Keys n → ℝ) : Prop where
  separable : ∀ (keys : Keys n) j r t t',
    Φ (keys.set j r t) - Φ (keys.set j r t') = Φ (keys.set j none t) - Φ (keys.set j none t')
  ignores : DependsOn Φ asked

theorem Asks.const (c : ℝ) : Asks asked fun _ => c := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Asks.sum {α : Type} (s : Finset α) {Φ : α → Keys n → ℝ} (h : ∀ a, Asks asked (Φ a)) :
    Asks asked fun keys => ∑ a ∈ s, Φ a keys where
  separable keys j r t t' := by
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (h a).separable ..
  ignores _ _ same := Finset.sum_congr rfl fun a _ => (h a).ignores same

/-- Make a request, and go on with its answer. -/
theorem Asks.request {Φ : (Option (Fin 512) → Bool) → Keys n → ℝ} (h : ∀ a, Asks asked (Φ a)) {i : Fin n} (hi : i ∈ asked)
    (request : Fin 2 → Bool) : Asks asked fun keys => Φ (keys.answer i request) (keys.after i request) := by
  have answer {keys keys' : Keys n} (e : keys i (request 1) = keys' i (request 1)) :
      keys.answer i request = keys'.answer i request := by simp only [Keys.answer, e]
  cases asks : request 0
  · simpa [Keys.answer, Keys.after, asks] using h fun _ => false
  simp only [Keys.after, asks, ite_true]
  constructor
  · intro keys j r t t'
    by_cases e : i = j
    · subst e
      have gone (r t) : update (keys.set i r t) i (fun _ => none) = update keys i fun _ => none := update_idem ..
      simp only [gone]
      cases test : request 1
      · rw [answer (keys := keys.set i r t) (keys' := keys.set i r t') (by simp [Keys.set, test]),
          answer (keys := keys.set i none t) (keys' := keys.set i none t') (by simp [Keys.set, test]), sub_self, sub_self]
      · rw [answer (keys := keys.set i r t) (keys' := keys.set i none t) (by simp [Keys.set, test]),
          answer (keys := keys.set i r t') (keys' := keys.set i none t') (by simp [Keys.set, test])]
    · have same (r t) : (keys.set j r t).answer i request = keys.answer i request := answer (by simp [Keys.set, e])
      have swap (r t) : update (keys.set j r t) i (fun _ => none) = Keys.set (update keys i fun _ => none) j r t :=
        update_comm (Ne.symm e) ..
      simp only [same, swap]
      exact (h _).separable ..
  · intro keys keys' same
    simp only [answer (congrFun (same i hi) _)]
    exact (h _).ignores fun j hj => by by_cases e : j = i <;> simp [e, same j hj]

/-- A list of steps asks about at most one session for every 2¹¹ gates. -/
theorem exists_asked {Step : Type} (session : Step → Option (Fin n)) (cost : Step → ℕ)
    (dear : ∀ s j, session s = some j → 2 ^ 11 ≤ cost s) (steps : List Step) :
    ∃ asked : Finset (Fin n), 2 ^ 11 * asked.card ≤ (steps.map cost).sum ∧ ∀ s ∈ steps, ∀ j, session s = some j → j ∈ asked := by
  induction steps with
  | nil => exact ⟨∅, by simp⟩
  | cons s steps ih =>
    obtain ⟨asked, few, all⟩ := ih
    rw [List.map_cons, List.sum_cons]
    cases e : session s with
    | none => exact ⟨asked, by omega, by simpa [e] using all⟩
    | some j =>
      have := dear s j e
      have := Finset.card_insert_le j asked
      exact ⟨insert j asked, by omega, List.forall_mem_cons.2 ⟨by simp [e], fun s hs j' e' =>
        Finset.mem_insert_of_mem (all s hs j' e')⟩⟩

end EKEX
