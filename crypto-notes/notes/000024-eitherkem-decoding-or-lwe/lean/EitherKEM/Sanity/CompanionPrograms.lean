import EitherKEM.Programs.Classical
import OneInstance.Cost.Programs
/-!
# The two companion papers have the same programs

A classical program of ShannonKEM's model is a program of the same cost in the model of the paper on LWE (note 000059). The only
differences are that the first names its wires, and names its memories by lists of numbers.
-/
noncomputable section
namespace EitherKEM.Sanity
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (F2 IsProj)
variable {X W ι In Out : Type}

/-- The value of a wire, as a function of the input. -/
def wireValue (s : X → State W) (w : W) : X → F2 := fun x => (s x).wires w

/-- The state `t` has all the wires and memories of `s`. -/
structure Mirrors (number : List ℕ ↪ ℕ) (t : OneInstance.State X) (s : X → State W) : Prop where
  wires : ∀ w, wireValue s w ∈ t.wires
  memories : ∀ x name address, t.memories x (number name, address) = (s x).memory (name, address)

variable {number : List ℕ ↪ ℕ} {t : OneInstance.State X} {s : X → State W}

theorem Mirrors.write (h : Mirrors number t s) (v : ι → W) (y : X → Bits ι) {more : Set (X → F2)}
    (old : t.wires ⊆ more) (new : ∀ i, (y · i) ∈ more) :
    Mirrors number { t with wires := more } fun x => (s x).write v (y x) := by
  refine ⟨fun w => ?_, h.memories⟩
  by_cases written : ∃ i, v i = w
  · exact Set.mem_of_eq_of_mem (funext fun _ => dite_eq_left written) (new _)
  · exact Set.mem_of_eq_of_mem (funext fun _ => dite_eq_right written) (old (h.wires w))

theorem Mirrors.step (h : Mirrors number t s) (step : Step noQueries W) :
    ∃ t', OneInstance.Step t step.cost t' ∧ Mirrors number t' fun x => step.run (fun _ => id) (s x) := by
  have onWires (l : List W) : ∀ g ∈ l.map (wireValue s), g ∈ t.wires := List.forall_mem_map.2 fun w _ => h.wires w
  have values (l : List W) (x) : (l.map (wireValue s)).map (· x) = l.map (s x).wires := List.map_map
  cases step with
  | gate op a b _ =>
    exact ⟨_, .gate op (h.wires a) (h.wires b), h.write _ _ (Set.subset_insert _ _) fun _ => .inl rfl⟩
  | @load name address n word =>
    have step := OneInstance.Step.load (number name) _ n (onWires address)
    rw [List.length_map, Nat.add_assoc, Nat.add_comm] at step
    exact ⟨_, step, h.write word _ Set.subset_union_left fun i => .inr ⟨i, funext fun x =>
      congrArg (List.getD · i 0) ((h.memories ..).trans (congrArg (fun a => (s x).memory (name, a)) (values ..)))⟩⟩
  | store name address word =>
    have step := OneInstance.Step.store (number name) _ _ (List.map_append ▸ onWires (address ++ word))
    rw [List.length_map, List.length_map, Nat.add_assoc, Nat.add_comm] at step
    refine ⟨_, step, h.wires, fun x name' address' => ?_⟩
    dsimp only [Step.run]
    rw [values address, values word]
    exact (update_apply ..).trans <| Eq.trans (if_congr (Prod.ext_iff.trans <|
      (number.injective.eq_iff.and .rfl).trans (Prod.ext_iff (x := (name', _)) (y := (name, _))).symm)
      rfl (h.memories ..)) (update_apply (s x).memory ..).symm
  | ask k => exact k.elim

theorem hasProgram_eval [Wired X] [Finite In] [Finite Out] (M : ClassicalProgram noQueries In Out)
    {read : X → Bits In} (wired : IsProj read) : OneInstance.HasProgram (fun x => M.eval (read x)) M.cost := by
  obtain ⟨number, injective⟩ := Countable.exists_injective_nat (List ℕ)
  have all (steps : List (Step noQueries (In ⊕ M.Wire))) : ∀ t (s : X → State _), Mirrors ⟨number, injective⟩ t s →
      OneInstance.Reaches (fun x => (steps.foldl (Step.run fun _ => id) (s x)).wires ∘ M.output) t
        (steps.map Step.cost).sum := by
    induction steps with
    | nil => exact fun _ _ h => .stop fun j => h.wires (M.output j.1)
    | cons step steps later => exact fun _ _ h => (h.step step).elim fun _ next => .step next.1 (later _ _ next.2)
  exact all M.steps _ (fun x => .start (read x))
    ⟨fun | inl i => wired ⟨i, ()⟩ | inr _ => Complexity.const_mem_inputs 0, fun _ _ _ => rfl⟩

end EitherKEM.Sanity
