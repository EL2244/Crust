import RandomFrege.Stacks.Points
import Shared.Complexity.Boolean.GateSets
/-!
# Events that are decided by a shallow circuit
-/
namespace RandomFrege
open Finset Complexity
variable {V α : Type}

/-- A circuit of `s` AND and OR gates of unbounded fan-in and depth `d` decides `E` from the top `h` bits of each
stack. -/
def Decided (h s d : ℕ) (E : Point V → Prop) : Prop := ∃ f, InSizeDepth .andOr f s d ∧ ∀ x, E x ↔ f (topBits h x) = true

namespace Decided
variable {h h' s s' d d' : ℕ} {E : Point V → Prop}

theorem mono (hE : Decided h s d E) (hh : h ≤ h') (hs : s ≤ s') (hd : d ≤ d') : Decided h' s' d' E :=
  let ⟨_, circuit, spec⟩ := hE
  ⟨_, (circuit.rename fun p => (p.1, p.2.castLE hh)).mono hs hd, spec⟩

theorem const (P : Prop) : Decided 0 0 0 fun _ : Point V => P := open Classical in ⟨_, .const (decide P), by simp⟩

theorem bit (v : V) : Decided 1 0 0 fun x => x v 0 = true := ⟨_, .input (v, 0), fun _ => Iff.rfl⟩

/-- One NOR gate. -/
theorem none {S : Finset α} {E : α → Point V → Prop} (hE : ∀ a, Decided h s d (E a)) :
    Decided h (#S * s + 1) (d + 1) fun x => ∀ a ∈ S, ¬ E a x := by
  choose f circuit spec using hE
  refine ⟨_, ((inSizeDepth_forall (fun _ : S => false) false).comp
    (MapInSizeDepth.pi (F := fun y (a : S) => f a y) fun a => circuit a)).mono (by simp) le_rfl, fun x => ?_⟩
  simp [spec]

variable [DecidableEq V]

theorem pop (hE : Decided h s d E) (A : Finset V) : Decided (h + 1) s d fun x => E (pop A x) :=
  let ⟨_, circuit, spec⟩ := hE
  ⟨_, circuit.rename fun p => (p.1, ⟨if p.1 ∈ A then p.2 + 1 else p.2, by split_ifs <;> omega⟩), fun _ => spec _⟩

theorem push (hE : Decided h s d E) (A : Finset V) (a : V → Bool) : Decided h s d fun x => E (push A a x) := by
  obtain ⟨f, circuit, spec⟩ := hE
  refine ⟨_, circuit.subst fun p => if p.1 ∈ A then
    (if p.2.1 = 0 then .inr (a p.1) else .inl (p.1, ⟨p.2 - 1, by omega⟩)) else .inl p,
    fun x => (spec _).trans (iff_of_eq (congrArg (f · = true) (funext ?_)))⟩
  rintro ⟨v, _ | j, _⟩ <;> by_cases hv : v ∈ A <;> simp [topBits, RandomFrege.push, hv]

end Decided
end RandomFrege
