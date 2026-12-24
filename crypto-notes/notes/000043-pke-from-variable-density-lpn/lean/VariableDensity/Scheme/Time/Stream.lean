import Shared.Complexity.WordRAM.Random
import VariableDensity.Definitions

/-!
# Runs on an infinite stream of random words

In `t` steps a machine sees at most the first `t` words. So a run has only one output, and what happens within `t` steps is
a matter of finite probability.
-/

noncomputable section
namespace VariableDensity
open Complexity.WordRAM MeasureTheory ProbabilityTheory

variable {M : Machine} {x y y' : List ℕ} {r : ℕ → ℕ} {t t' w : ℕ}

/-! ## One run -/

/-- Words beyond the first `t` have no effect on the first `t` steps. -/
theorem later_words_unread (p : Program) (c : Config w) {first : List ℕ} (enough : t ≤ first.length) (later : List ℕ) :
    ((p.next x)^[t] (c.withStream first)).withStream [] =
      ((p.next x)^[t] (c.withStream (first ++ later))).withStream [] := by
  induction t generalizing c first with
  | zero => rfl
  | succ t ih =>
    obtain ⟨u, first, rfl⟩ := List.exists_cons_of_length_pos (t.succ_pos.trans_le enough)
    rcases p.next_withStream x c with ⟨d, step⟩ | ⟨d, step⟩ <;>
      simp only [Function.iterate_succ_apply, List.cons_append, step]
    exacts [ih d (Nat.le_of_succ_le enough), ih (d u) (Nat.le_of_succ_le_succ enough)]

theorem Halts.mono (h : Halts M x r y t) (le : t ≤ t') : Halts M x r y t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  refine Program.Outputs.mono ?_ le
  simp only [Halts, Program.Outputs, Program.run_eq_iterate, List.ofFn_add] at h ⊢
  exact (congrArg (fun c : Config (M.wordLength x) => M.program.length ≤ c.pc ∧ c.output = y)
    (later_words_unread _ (M.program.run _ x [] 0) List.length_ofFn.ge _)).mp h

theorem Halts.unique (h : Halts M x r y t) (h' : Halts M x r y' t') : y = y' :=
  Program.Outputs.unique (h.mono (le_max_left t t')) (h'.mono (le_max_right t t'))

theorem runningTime_le (h : ∃ y, Halts M x r y t) : runningTime M x r ≤ t := iInf₂_le t h

/-! ## A random run -/

instance : IsProbabilityMeasure (uniformOn (Set.Iio (2 ^ w))) :=
  isProbabilityMeasure_uniformOn (Set.finite_Iio _) ⟨0, w.two_pow_pos⟩

instance : IsProbabilityMeasure (randomWords w) := by
  unfold randomWords
  infer_instance

@[fun_prop] theorem measurable_halts : Measurable fun r => Halts M x r y t :=
  (Measurable.of_discrete (f := fun r : Fin t → ℕ => M.program.Outputs _ x (List.ofFn r) y t)).comp (by fun_prop)

/-- The streams with which the machine is still running after `t` steps. -/
def running (M : Machine) (x : List ℕ) (t : ℕ) : Set (ℕ → ℕ) := {r | ∃ y, Halts M x r y t}ᶜ

theorem measurableSet_running (t : ℕ) : MeasurableSet (running M x t) := by
  unfold running
  measurability

/-- The first `t` words of the stream are uniform, in the sense of finite probability. -/
theorem randomWords_real (E : (Fin t → ℕ) → Prop) :
    (randomWords w).real {r | E fun i => r i} = (unif (Fin t → Fin (2 ^ w))).pr fun r => E fun i => r i := by
  classical
  have word : uniformOn (Set.Iio (2 ^ w)) = (uniformOn (.univ : Set (Fin (2 ^ w)))).map Fin.val := by
    ext s
    rw [Measure.map_apply .of_discrete .of_discrete, ← Fin.range_val]
    simp only [uniformOn, cond_apply .of_discrete, ← Set.image_univ, ← Set.image_inter_preimage,
      Measure.count_injective_image Fin.val_injective]
  have words : (randomWords w).map (fun r (i : Fin t) => r i) =
      (uniformOn (.univ : Set (Fin t → Fin (2 ^ w)))).map fun r i => (r i).val := by
    rw [randomWords, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, word,
      ← Measure.infinitePi_map_pi _ fun _ => .of_discrete, Measure.infinitePi_eq_pi, ← uniformOn_pi, Set.pi_univ]
  calc _ = ((randomWords w).map fun r (i : Fin t) => r i).real {r | E r} :=
        (map_measureReal_apply (by fun_prop) .of_discrete).symm
    _ = _ := by
      rw [words, map_measureReal_apply .of_discrete .of_discrete, pr_unif, Measure.real, uniformOn_univ,
        Measure.count_apply_finite _ (Set.toFinite _)]
      simp

end VariableDensity
