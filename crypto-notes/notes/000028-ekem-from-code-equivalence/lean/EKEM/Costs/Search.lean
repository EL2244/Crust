import EKEM.FourCodes.Gap
import EKEM.Costs.Experiment
import EKEM.FourCodes.Solver

/-! # The cost of the search

The counters of a test and the number of the current position fit in 56 bits, so one table makes all the decisions. It
is consulted once for each batch. -/

noncomputable section
namespace EKEM
open Complexity Problem
set_option synthInstance.maxSize 2048

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {c : Computer} {s t : ℕ}

theorem Feasible.steps {K : α → β → Law β} (hK : Feasible c (fun p : α × β => K p.1 p.2) t) (start : β) (m : ℕ) :
    Feasible c (fun x => Law.steps (.pure start) (K x) m) (2 * (0 + 2 * len α + len β + 3) + m * t) :=
  .loop (fun m x => Law.steps (.pure start) (K x) m) _ m (.of_straight (.const start)) (fun _ _ => hK)
    fun _ _ _ => rfl

namespace Search
variable {T : RatioTest}

def counters (s : T.State) : Fin T.M × Fin T.M :=
  (⟨s.1.1, by have := s.2.1; omega⟩, ⟨s.1.2, by have := s.2.1; omega⟩)

theorem counters_injective : (counters (T := T)).Injective := fun _ _ h =>
  Subtype.ext (Prod.ext (congrArg (·.1.val) h) (congrArg (·.2.val) h))

instance (priority := high) : Bits T.State := .comap counters
instance : Faithful T.State := ⟨fun _ _ h => counters_injective (Faithful.inj h)⟩
instance : Finite T.State := .of_injective _ counters_injective
instance : Nonempty T.State := ⟨T.start⟩

theorem len_state (short : T.M ≤ 2 ^ 22) : len T.State ≤ 44 :=
  (len_prod (α := Fin T.M) (β := Fin T.M)).trans_le (Nat.add_le_add (len_fin_le short) (len_fin_le short))

theorem len_index : len (Fin (r + 1)) = 12 := by rw [Cryptography.len_fin, r_def]; decide +kernel

/-- The next position, whether it gets a new guess, and the next state of the test. -/
def control (x : (Fin (r + 1) × T.State) × Bool) : (Fin (r + 1) × Bool) × T.State :=
  if x.1.1 = .last r then ((x.1.1, false), x.1.2) else
    (T.step x.1.2 x.2).elim ((x.1.1, false), ·) fun passed => ((if passed then x.1.1 + 1 else x.1.1, true), T.start)

theorem straight_next (short : T.M ≤ 2 ^ 22) (g : Image) :
    Straight (fun p : State T r Image × Bool => next T p.1 p.2 g) (2 ^ 63) := by
  have table := (Straight.free fun p : State T r Image × Bool => ((p.1.1, p.1.2.2), p.2)).small control
    (by add_up [len_index] using [len_state short])
  have input := Straight.free fun p : (State T r Image × Bool) × (Fin (r + 1) × Bool) × T.State => p
  have guesses := Straight.vector fun j : Fin (r + 1) =>
    (input.then_free fun p => (p.2.1, p.1.1.2.1 j)).small (fun q => if j = q.1.1 ∧ q.1.2 then g else q.2)
      (by add_up [len_index, len_position])
  refine ((table.bind ((input.then_free (·.2.1.1)).pair (guesses.pair (input.then_free (·.2.2))))).congr
    fun ⟨⟨i, gs, t⟩, b⟩ => ?_).mono ?_
  · by_cases finished : i = .last r
    · simp [control, next, finished]
    · rcases h : T.step t b with t' | passed <;> simp [control, next, finished, h, funext_iff, Function.update_apply]
  · add_up [len_index, len_position, r_def] using [len_state short]

theorem feasible_batch {trial : α → Law Bool} (h : Feasible c trial t) (small : len α ≤ 2 ^ 33) (b : ℕ) :
    Feasible c (fun x => batch b (trial x)) (2 ^ 36 + b * (t + 2 ^ 37)) := by
  have one := (h.after (.free fun p : α × Bool => p.1)).before
    ((Straight.free fun p : (α × Bool) × Bool => (p.1.2, p.2)).small fun q => q.1 || q.2)
  have all := (one.mono (t := t + 2 ^ 37) (by add_up)).steps (K := fun x any => (trial x).map (any || ·)) false b
  exact all.mono (by add_up)

theorem feasible_search {ν : α × Fin (r + 1) × Image → Law Bool} (h : Feasible c ν t) (small : len α ≤ 2 ^ 33)
    (short : T.M ≤ 2 ^ 22) :
    Feasible c (fun x => search T fun i g => ν (x, i, g)) (2 ^ 38 + rounds * (t + 2 ^ 65)) := by
  have size := len_state short
  have input := Straight.free fun p : α × State T r Image => p
  have current := ((Straight.gather (len_index.trans_le (by omega))).comp
    (input.then_free fun p => (p.2.2.1, fun _ : Fin 1 => p.2.1))).then_free (· 0)
  have bit := h.after ((input.then_free (·.1)).pair ((input.then_free (·.2.1)).pair current))
  have one : Feasible c (fun p : α × State T r Image => round T (fun i g => ν (p.1, i, g)) p.2) (t + 2 ^ 65) :=
    ((Feasible.advice (unif Image) fun g _ =>
      bit.before ((straight_next short g).comp (.free fun p : (α × State T r Image) × Bool => (p.1.2, p.2)))).congr
      fun _ => Law.bind_comm _ _ _).mono
      (by add_up [len_index, len_position, r_def])
  have all := (one.steps (K := fun x => round T fun i g => ν (x, i, g)) (0, default, T.start) rounds).before
    (.free fun p : α × State T r Image => p.2.2.1)
  exact all.mono (by add_up [len_index, len_position, r_def, rounds_def])

end Search

end EKEM
