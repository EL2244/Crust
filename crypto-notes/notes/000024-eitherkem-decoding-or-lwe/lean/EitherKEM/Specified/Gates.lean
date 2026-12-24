import EitherKEM.Circuits.HashCircuits
/-!
# A circuit of the shared library is one in ShannonKEM's model

Each new wire is named by the function that it carries. One more gate provides the constant 1.
-/
noncomputable section
namespace EitherKEM.Specified
open Classical Sum ShannonKEM.KEM
open ShannonKEM (Bits)
open Complexity (F2 HasCirc AddGates inputs bit)
variable {In Out α : Type} [Finite Out] [Wired α] {s : ℕ}

/-- The circuit may have infinitely many input positions, of which `view` reads finitely many. -/
theorem exists_circuit_reading (view : Bits In → α) (reads : ∀ j, ∃ i, ∀ x, x i = bit j (view x))
    {f : α → Bits Out} (h : HasCirc f s) : ∃ C : Circuit In Out, C.cost ≤ s + 1 ∧ ∀ x, C.eval x = f (view x) := by
  let Holds (steps : List (Step noQueries (In ⊕ (α → F2)))) (w : α → F2) := ∃ name, (∀ u, name = inr u → u = w) ∧
    ∀ x, (steps.foldl (Step.run fun _ => id) (.start x)).wires name = w (view x)
  -- A gate adds its wire, and keeps the others.
  have gate {steps a b} (op : F2 → F2 → F2) (ha : Holds steps a) (hb : Holds steps b) : ∃ p q r,
      ∀ w, w = (fun x => op (a x) (b x)) ∨ Holds steps w → Holds (steps ++ [.gate op p q r]) w := by
    obtain ⟨p, -, left⟩ := ha
    obtain ⟨q, -, right⟩ := hb
    refine ⟨p, q, inr fun x => op (a x) (b x), fun w known => ?_⟩
    simp only [Holds, List.foldl_append, List.foldl_cons, List.foldl_nil, Step.run, State.write, left, right]
    by_cases new : w = fun x => op (a x) (b x)
    · subst new
      exact ⟨inr _, fun _ same => (inr_injective same).symm, fun x =>
        (Function.injective_of_subsingleton _).extend_apply _ _ ()⟩
    · obtain ⟨name, own, value⟩ := known.resolve_left new
      exact ⟨name, own, fun x =>
        (Function.extend_apply' _ _ _ fun ⟨_, same⟩ => new (own _ same.symm).symm).trans (value x)⟩
  have all {n S} (built : AddGates (inputs α) n S) : ∃ steps : List (Step noQueries _),
      (∀ s ∈ steps, ∃ op p q r, s = .gate op p q r) ∧ (steps.map Step.cost).sum = n + 1 ∧ ∀ w ∈ S, Holds steps w := by
    induction built with
    | start =>
      have zero : Holds [] fun _ => 0 := ⟨inr _, fun _ same => (inr_injective same).symm, fun _ => rfl⟩
      obtain ⟨p, q, r, adds⟩ := gate (fun _ _ => 1) zero zero
      refine ⟨[.gate _ p q r], fun _ h => ⟨_, _, _, _, List.mem_singleton.1 h⟩, rfl, fun w input => adds w ?_⟩
      obtain ⟨j, rfl⟩ | ⟨c, rfl⟩ := input
      · exact .inr ((reads j).elim fun i value => ⟨inl i, nofun, value⟩)
      · obtain rfl | rfl := Complexity.F2.eq_zero_or_one c
        exacts [.inr zero, .inl rfl]
    | gate op _ ha hb ih =>
      obtain ⟨steps, gates, cost, holds⟩ := ih
      obtain ⟨p, q, r, adds⟩ := gate op (holds _ ha) (holds _ hb)
      refine ⟨steps ++ [.gate op p q r], fun s h => ?_, by simp [cost, Step.cost],
        fun w h => adds w (h.imp id (holds w))⟩
      exact (List.mem_append.1 h).elim (gates s) fun h => ⟨_, _, _, _, List.mem_singleton.1 h⟩
  obtain ⟨n, few, S, built, outputs⟩ := h
  obtain ⟨steps, gates, cost, holds⟩ := all built
  choose name _ value using fun o : Out => holds _ (outputs ⟨o, ()⟩)
  exact ⟨⟨⟨α → F2, steps, name⟩, gates⟩, cost.trans_le (by omega), fun x => funext fun o => value o x⟩

theorem exists_circuit [Finite In] {f : Bits In → Bits Out} (h : HasCirc f s) :
    ∃ C : Circuit In Out, C.cost ≤ s + 1 ∧ C.eval = f :=
  (exists_circuit_reading id (by exact fun j => ⟨j.1, fun _ => rfl⟩) h).imp fun _ h => ⟨h.1, funext h.2⟩

end EitherKEM.Specified
