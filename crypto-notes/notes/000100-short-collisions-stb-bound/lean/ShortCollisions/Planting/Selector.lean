import ShortCollisions.Planting.Simulation
import ShortCollisions.Selection.Selectors

/-!
# The selector that a collision finder gives

The selector simulates the run on the salt `a`. It programs the queries that an *active* vertex makes safe. At a time in `J` the
answer is a target. At any other time it is a value `u t` that the hint has notes on, and that value becomes active. At the end the
selector points to a target that is part of the run's output.
-/

noncomputable section
namespace ShortCollisions.Planting
open Fintype Function

variable {Ω Q R V : Type} {T : ℕ}

/-- The answers that are drawn in advance are targets at the times in `J`, and other values elsewhere. Together they are uniform. -/
theorem law_updateFinset [Finite R] [Nonempty R] (J : Finset (Fin T)) :
    (law fun p : (Fin T → R) × (J → R) => updateFinset p.1 J p.2) = unif (Fin T → R) :=
  law_fst_of_bijective (e := fun p : (Fin T → R) × (J → R) => (updateFinset p.1 J p.2, J.restrict p.1))
    (Involutive.bijective fun p => by simp [updateFinset_updateFinset_of_subset, restrict_updateFinset])

variable [Finite Ω] [Nonempty Ω] [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]
  (M : Model Ω Q R V) (A : Strategy Q R (List Q)) (a : V) (J : Finset (Fin T)) (safe : V → Q → Prop)

/-- The vertices that are active after a view. -/
def Active : List R → V → Prop
  | [], v => v = a
  | r :: l, v => Active l v ∨ (M.vertex r = v ∧ (∀ t ∈ J, (t : ℕ) ≠ l.length) ∧ (¬∃ r', M.Recorded A l r') ∧
      ∃ w, Active l w ∧ safe w (A.next l))

/-- The next query is programmed, unless it repeats an edge. -/
def Programmed (l : List R) : Prop := ∃ v, Active M A a J safe l v ∧ safe v (A.next l)

/-- How the selector answers the simulated run. -/
def script (u : Fin T → R) (y : J → R) : List R → R → R :=
  M.reply A (Programmed M A a J safe) fun t => if h : t < T then updateFinset u J y ⟨t, h⟩ else Classical.arbitrary R

/-- In the complete view `l`, the query at time `t` is new and is part of the output. -/
def InOutput (l : List R) (t : Fin T) : Prop := (¬∃ r, M.Recorded A (l.drop (T - t)) r) ∧ A.next (l.drop (T - t)) ∈ A.output l

open Classical in
/-- The selector. -/
def selector (u : Fin T → R) : Selector Q R J := fun y =>
  A.simulator (script M A a J safe u y) fun l => if h : ∃ t : J, InOutput M A l t.1 then some h.choose else none

variable {M A a J safe} {F F' : Ω} {u : Fin T → R} {y : J → R}

theorem inOutput_view {t : Fin T} :
    InOutput M A (A.view (M.answer F) T) t ↔ M.NewAt A F t ∧ A.query (M.answer F) t ∈ A.result (M.answer F) T := by
  rw [InOutput, A.drop_view _ t.2.le, Model.exists_recorded_iff, not_not]; rfl

theorem active_succ {t : ℕ} {v : V} : Active M A a J safe (A.view (M.answer F) (t + 1)) v ↔
    Active M A a J safe (A.view (M.answer F) t) v ∨ (M.vertex (M.answer F (A.query (M.answer F) t)) = v ∧
      (∀ s ∈ J, (s : ℕ) ≠ t) ∧ M.NewAt A F t ∧ Programmed M A a J safe (A.view (M.answer F) t)) := by
  rw [Strategy.view_succ, Active, Strategy.length_view, Model.exists_recorded_iff, not_not]; rfl

theorem Active.later {s t : ℕ} {v : V} (h : Active M A a J safe (A.view (M.answer F) s) v) (le : s ≤ t) :
    Active M A a J safe (A.view (M.answer F) t) v := by
  induction le with
  | refl => exact h
  | step _ ih => exact active_succ.2 (.inl ih)

/-- The view before a target is given does not depend on that target. -/
theorem simulate_update (O : Q → R) (i : J) (r : R) :
    A.simulate (script M A a J safe u (update y i r)) O i = A.simulate (script M A a J safe u y) O i :=
  A.simulate_congr O fun l lt => funext fun _ => by
    have lt' : l.length < T := lt.trans i.1.2
    have : updateFinset u J (update y i r) ⟨l.length, lt'⟩ = updateFinset u J y ⟨l.length, lt'⟩ := by
      unfold updateFinset
      split_ifs
      exacts [update_of_ne (fun e => lt.ne (congrArg (·.1.1) e)) _ _, rfl]
    simp only [script, Model.reply, dite_eq_left lt', this]

/-- **Notes on the salt and on `u` are enough.** Suppose that the drawn answers are those of `F` at the times that `safe` programs, and
that the oracle agrees with `F` at the other times. Then a selector that knows `safe` only at the salt and at `u` simulates the
run on `F`. -/
theorem simulate_script {safe' : V → Q → Prop} (salt : safe' a = safe a) (noted : ∀ t, safe' (M.vertex (u t)) = safe (M.vertex (u t)))
    (drawn : ∀ t : Fin T, M.NewAt A F t → Programmed M A a J safe (A.view (M.answer F) t) →
      updateFinset u J y t = M.answer F (A.query (M.answer F) t))
    (passed : ∀ t : Fin T, M.NewAt A F t → ¬Programmed M A a J safe (A.view (M.answer F) t) →
      M.answer F' (A.query (M.answer F) t) = M.answer F (A.query (M.answer F) t)) {t : ℕ} (le : t ≤ T) :
    A.simulate (script M A a J safe' u y) (M.answer F') t = A.view (M.answer F) t := by
  let Agree (l : List R) : Prop :=
    ∀ v, (Active M A a J safe' l v ↔ Active M A a J safe l v) ∧ (Active M A a J safe l v → safe' v = safe v)
  have programmed {l} (h : Agree l) : Programmed M A a J safe' l ↔ Programmed M A a J safe l :=
    exists_congr fun v => by rw [(h v).1]; exact and_congr_right fun active => by rw [(h v).2 active]
  have agree (t : ℕ) (le : t ≤ T) : Agree (A.view (M.answer F) t) := by
    induction t with
    | zero => exact fun v => ⟨Iff.rfl, fun e : v = a => e ▸ salt⟩
    | succ t ih =>
      have ih := ih (Nat.le_of_succ_le le)
      refine fun v => ⟨by rw [active_succ, active_succ, (ih v).1, programmed ih], fun active => ?_⟩
      obtain old | ⟨rfl, plain, new, program⟩ := active_succ.1 active
      · exact (ih v).2 old
      · rw [← drawn ⟨t, le⟩ new program, updateFinset, dite_eq_right fun h => plain _ h rfl]
        exact noted _
  refine Model.simulate_eq_view (fun t lt new program => ?_) (fun t lt new program => ?_) le
  · rw [dite_eq_left lt]; exact drawn ⟨t, lt⟩ new ((programmed (agree t lt.le)).1 program)
  · exact passed ⟨t, lt⟩ new (mt (programmed (agree t lt.le)).2 program)

/-- If exactly one target is in the output, the selector points to it. -/
theorem result_selector {O : Q → R} {i : J} (h : ∀ j : J, InOutput M A (A.simulate (script M A a J safe u y) O T) j.1 ↔ j = i) :
    (selector M A a J safe u y).result O T = some i := by
  have some : ∃ j : J, InOutput M A (A.simulate (script M A a J safe u y) O T) j.1 := ⟨i, (h i).2 rfl⟩
  rw [selector, Strategy.result_simulator, dite_eq_left some, (h _).1 some.choose_spec]

end ShortCollisions.Planting
