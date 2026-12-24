import TriangleKeys.Models.Circuits.Wires
import Shared.Complexity.Circuit.Bool

/-!
# The circuit model is the usual one

`HasCost` describes a circuit by its list of gates, so that a machine can print it. The shared library's `HasCirc g s` says
that a map `g` has a circuit of `s` gates, and does not mention such lists. The two notions of size agree exactly.
-/

namespace TriangleKeys
open Complexity Filter Models

variable {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {T : ℕ → ℝ} {A : ∀ n, X n → Law (Y n)}

/-- Explicit circuits are circuits. -/
theorem HasCost.of_explicit (h : HasCost (.circuits true) T A) : HasCost (.circuits false) T A :=
  h.imp fun _ h => ⟨nofun, h.2⟩

private theorem hasCirc_pair_iff {k r l s : ℕ} {g : Str k × Str r → Str l} :
    HasCirc g s ↔ ∃ C : Gates (Fin k ⊕ Fin r) (Fin l) s, (fun p => C.run (Sum.elim p.1 p.2)) = g := by
  constructor
  · intro h
    obtain ⟨C, computes⟩ := hasCirc_iff_run.1
      (h.comp_proj (f := fun x : Fin k ⊕ Fin r → F2 => (fun i => x (.inl i), fun j => x (.inr j))) (by fun_prop))
    exact ⟨C, by rw [computes]; rfl⟩
  · rintro ⟨C, rfl⟩
    refine (hasCirc_iff_run.2 ⟨C, rfl⟩).comp_proj (.pi ?_)
    rintro (_ | _) <;> dsimp <;> fun_prop

/-- A randomized circuit is a circuit with coins among its inputs, and its cost is the number of its coins and gates. -/
theorem hasCost_circuits_iff : HasCost (.circuits false) T A ↔ ∀ᶠ n in atTop,
    ∃ (coins gates : ℕ) (g : Str (length (X n)) × Str coins → Str (length (Y n))),
      HasCirc g gates ∧ (coins + gates : ℕ) ≤ T n ∧ ∀ x, (law fun r => g (wires x, r)) = (A n x).map wires := by
  constructor
  · rintro ⟨C, -, spec⟩
    exact spec.mono fun n ⟨small, computes⟩ =>
      ⟨_, _, _, hasCirc_pair_iff.2 ⟨(C n).2.2, rfl⟩, small, fun x => (output_eq_iff ..).1 (computes x)⟩
  · intro spec
    suffices ∀ᶠ n in atTop, ∃ C : Circuit (X n) (Y n), C.size ≤ T n ∧ ∀ x, C.output x = (A n x).map write by
      have _ (n : ℕ) : Nonempty (Circuit (X n) (Y n)) := ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => .inr (.inl 0)⟩
      exact (Filter.skolem.1 this).imp fun _ right => ⟨nofun, right⟩
    filter_upwards [spec] with n ⟨coins, gates, g, circuit, small, computes⟩
    obtain ⟨C, rfl⟩ := hasCirc_pair_iff.1 circuit
    exact ⟨⟨coins, gates, C⟩, small, fun x => (output_eq_iff ..).2 (computes x)⟩

end TriangleKeys
