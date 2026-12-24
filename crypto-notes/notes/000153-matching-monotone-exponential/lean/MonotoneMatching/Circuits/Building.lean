import MonotoneMatching.Circuits.Basic
import Shared.Complexity.Boolean.Basic

/-!
# Building circuits

To build a circuit it is enough to name its gates by any finite type, and to say what each of them computes. Two examples
follow: a DNF, and the substitution of ANDs for the variables of a given circuit.
-/

namespace MonotoneMatching

variable {ι κ G G' : Type}

/-- The gate gives 1 on the input `X`, if `value` tells which of its children do. -/
@[simp] def Gate.GivesOne (X : Set ι) (value : G → Prop) : Gate ι G → Prop
  | .input i => i ∈ X
  | .and s => ∀ g ∈ s, value g
  | .or s => ∃ g ∈ s, value g

/-- The same gate, after its children have been renamed. -/
private def Gate.rewire (f : G → G') : Gate ι G → Gate ι G'
  | .input i => .input i
  | .and s => .and (f '' s)
  | .or s => .or (f '' s)

/-- The values of the gates are the only solution of the equations that the gates impose. -/
theorem MonotoneCircuit.fires_iff_of_consistent (C : MonotoneCircuit ι) {X : Set ι} {value : Fin C.size → Prop}
    (consistent : ∀ g, value g ↔ (C.gate g).GivesOne X value) (g : Fin C.size) : C.Fires X g ↔ value g := by
  induction g using C.gate_induction with
  | input g i h => rw [fires_input h, consistent, h]; rfl
  | and g s h ih => rw [fires_and h, consistent, h]; exact forall₂_congr ih
  | or g s h ih => rw [fires_or h, consistent, h]; exact exists_congr fun g' => and_congr_right (ih g')

/-- A finite acyclic system of gates is a circuit. -/
theorem exists_circuit_of_gates [Fintype G] (gate : G → Gate ι G) (rank : G → ℕ) (value : Set ι → G → Prop) (output : G)
    (acyclic : ∀ g, ∀ g' ∈ (gate g).children, rank g' < rank g)
    (consistent : ∀ X g, value X g ↔ (gate g).GivesOne X (value X)) :
    ∃ C : MonotoneCircuit ι, C.Decides (value · output) ∧ C.size = Fintype.card G := by
  obtain ⟨number, sorted⟩ := Complexity.Circuit.exists_listing rank
  let C : MonotoneCircuit ι :=
    { size := Fintype.card G
      gate := fun j => (gate (number.symm j)).rewire number
      output := number output
      acyclic := fun j j' wired => by
        obtain ⟨g', child, rfl⟩ : j' ∈ number '' (gate (number.symm j)).children := by
          cases h : gate (number.symm j) <;> simp_all [Gate.rewire, Gate.children]
        simpa using sorted _ _ (acyclic _ g' child) }
  refine ⟨C, fun X => ?_, rfl⟩
  refine (C.fires_iff_of_consistent (value := fun j => value X (number.symm j)) (fun j => ?_) _).trans (by simp [C])
  show _ ↔ ((gate (number.symm j)).rewire number).GivesOne X fun j => value X (number.symm j)
  rw [consistent]
  cases gate (number.symm j) <;>
    simp only [Gate.rewire, Gate.GivesOne, Set.forall_mem_image, Set.exists_mem_image, Equiv.symm_apply_apply]

/-- A monotone DNF takes a gate for each variable, a gate for each term, and one more. -/
theorem exists_circuit_dnf {T : Type} [Fintype ι] [Fintype T] (term : T → Set ι) :
    ∃ C : MonotoneCircuit ι, C.Decides (fun X => ∃ t, term t ⊆ X) ∧ C.size = Fintype.card ι + Fintype.card T + 1 := by
  simpa using exists_circuit_of_gates (ι := ι) (G := Option (ι ⊕ T))
    (gate := fun
      | some (.inl i) => .input i
      | some (.inr t) => .and ((fun i => some (.inl i)) '' term t)
      | none => .or (Set.range fun t => some (.inr t)))
    (rank := fun | some (.inl _) => 0 | some (.inr _) => 1 | none => 2)
    (value := fun X => fun | some (.inl i) => i ∈ X | some (.inr t) => term t ⊆ X | none => ∃ t, term t ⊆ X)
    (output := none)
    (acyclic := by rintro (_ | i | t) <;> simp [Gate.children])
    (consistent := by rintro X (_ | i | t) <;> simp [Set.subset_def])

open Classical in
/-- Replace each `live` variable `k` of a circuit by the AND of the new variables in `term k`, and the others by 0. This takes one
more gate for each new variable. -/
theorem MonotoneCircuit.exists_substitute_ands [Finite ι] (C : MonotoneCircuit κ) (live : Set κ) (term : κ → Set ι) {Γ : Set ι}
    (inside : ∀ k, term k ⊆ Γ) :
    ∃ C' : MonotoneCircuit ι, C'.Decides (fun X => C.Accepts {k | k ∈ live ∧ term k ⊆ X}) ∧ C'.size = Γ.ncard + C.size := by
  have := Fintype.ofFinite Γ
  let new : Gate κ (Fin C.size) → Gate ι (Γ ⊕ Fin C.size)
    | .input k => if k ∈ live then .and (.inl '' {i : Γ | i.1 ∈ term k}) else .or ∅
    | .and s => .and (.inr '' s)
    | .or s => .or (.inr '' s)
  have size : Fintype.card (Γ ⊕ Fin C.size) = Γ.ncard + C.size := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [← size]
  refine exists_circuit_of_gates (Sum.elim (fun i => .input i.1) fun g => new (C.gate g)) (Sum.elim (fun _ => 0) fun g => g + 1)
    (fun X => Sum.elim (fun i => i.1 ∈ X) (C.Fires {k | k ∈ live ∧ term k ⊆ X})) (.inr C.output) ?acyclic ?consistent
  case acyclic =>
    rintro (i | g)
    · simp [Gate.children]
    have acyclic := C.acyclic g
    cases h : C.gate g with
    | input k => by_cases hk : k ∈ live <;> simp [new, h, hk, Gate.children]
    | and s | or s => simpa [new, h, Gate.children] using acyclic
  case consistent =>
    rintro X (i | g)
    · rfl
    cases h : C.gate g with
    | input k =>
      by_cases hk : k ∈ live
      · simp only [Sum.elim_inr, fires_input h, h, new, ite_eq_left hk, Gate.GivesOne, Set.forall_mem_image]
        exact ⟨fun all _ hi => all.2 hi, fun all => ⟨hk, fun i hi => all (x := ⟨i, inside k hi⟩) hi⟩⟩
      · simp [new, h, hk, fires_input h]
    | and s => simp [new, h, fires_and h]
    | or s => simp [new, h, fires_or h]

end MonotoneMatching
