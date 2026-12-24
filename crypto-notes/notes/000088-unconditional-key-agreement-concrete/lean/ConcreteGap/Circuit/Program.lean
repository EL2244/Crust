import Shared.Complexity.Definitions.Bits
import Shared.Complexity.PolyTime.Calculus.Strings

/-!
# Lists of gates

A circuit under construction is a list of gates, and its meaning is the system of equations that they impose. One list
is placed after another by moving its wires.
-/

noncomputable section
namespace ConcreteGap.Circuit
open Complexity Finset

variable {ι κ : Type}

/-- An input, a constant, or the number of a gate. -/
abbrev Wire (ι : Type) : Type := ι ⊕ F2 ⊕ ℕ

/-- An operation and its two arguments. -/
abbrev Step (ι : Type) : Type := (F2 → F2 → F2) × Wire ι × Wire ι

/-- The bit on a wire, when the inputs are `x` and the first `n` gates have the values `v`. -/
def fetch (x : ι → F2) (v : ℕ → F2) (n : ℕ) (w : Wire ι) : F2 := w.elim x (Sum.elim id fun g => if g < n then v g else 0)

/-- The values `v` are those of the gates on the input `x`. -/
def Solves (gates : List (Step ι)) (x : ι → F2) (v : ℕ → F2) : Prop :=
  ∀ g (h : g < gates.length), v g = gates[g].1 (fetch x v g gates[g].2.1) (fetch x v g gates[g].2.2)

/-- Keeps a wire as it is after `n` gates, whatever gates are added later. -/
def freeze (n : ℕ) (w : Wire ι) : Wire ι :=
  w.elim .inl fun w => .inr (w.elim .inl fun g => if g < n then .inr g else .inl 0)

/-- A wire of a circuit that is placed after `n` gates, with its inputs connected to the wires `σ`. -/
def move (σ : κ → Wire ι) (n : ℕ) (w : Wire κ) : Wire ι :=
  w.elim (fun k => freeze n (σ k)) fun w => .inr (w.elim .inl fun g => .inr (n + g))

/-- The gates of such a circuit. -/
def place (σ : κ → Wire ι) (n : ℕ) (gates : List (Step κ)) : List (Step ι) :=
  gates.map fun g => (g.1, move σ n g.2.1, move σ n g.2.2)

@[simp] theorem length_place (σ : κ → Wire ι) (n : ℕ) (gates : List (Step κ)) : (place σ n gates).length = gates.length :=
  List.length_map _

variable {x : ι → F2} {v : ℕ → F2} {n m : ℕ}

theorem fetch_freeze (h : n ≤ m) (w : Wire ι) : fetch x v m (freeze n w) = fetch x v n w := by
  rcases w with i | c | g
  · rfl
  · rfl
  · by_cases lt : g < n
    · simp [fetch, freeze, lt, lt.trans_le h]
    · simp [fetch, freeze, lt]

theorem fetch_move (σ : κ → Wire ι) (w : Wire κ) :
    fetch x v (n + m) (move σ n w) = fetch (fun k => fetch x v n (σ k)) (fun g => v (n + g)) m w := by
  rcases w with k | c | g
  · exact fetch_freeze (Nat.le_add_right _ _) _
  · rfl
  · simp [fetch, move]

theorem Solves.left {first later : List (Step ι)} (h : Solves (first ++ later) x v) : Solves first x v := fun g hg => by
  have := h g (by simp; omega)
  rwa [List.getElem_append_left hg] at this

/-- A circuit that is placed after another computes as it did on its own. -/
theorem Solves.right {first : List (Step ι)} {σ : κ → Wire ι} {later : List (Step κ)}
    (h : Solves (first ++ place σ first.length later) x v) :
    Solves later (fun k => fetch x v first.length (σ k)) fun g => v (first.length + g) := fun g hg => by
  simpa [place, fetch_move] using h (first.length + g) (by simpa using hg)

/-- The number of gates in the first `n` of a sequence of circuits. -/
def offset (gates : ℕ → List (Step κ)) (n : ℕ) : ℕ := ∑ i ∈ range n, (gates i).length

/-- The first `n` of a sequence of circuits, one after another. -/
def placeAll (σ : ℕ → κ → Wire ι) (gates : ℕ → List (Step κ)) (n : ℕ) : List (Step ι) :=
  (List.range n).flatMap fun i => place (σ i) (offset gates i) (gates i)

variable {σ : ℕ → κ → Wire ι} {gates : ℕ → List (Step κ)}

theorem offset_succ : offset gates (n + 1) = offset gates n + (gates n).length := sum_range_succ _ _

theorem offset_mono (h : n ≤ m) : offset gates n ≤ offset gates m := sum_le_sum_of_subset (range_mono h)

theorem placeAll_succ : placeAll σ gates (n + 1) = placeAll σ gates n ++ place (σ n) (offset gates n) (gates n) := by
  simp [placeAll, List.range_succ]

theorem length_placeAll : (placeAll σ gates n).length = offset gates n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [placeAll_succ, List.length_append, ih, length_place, offset_succ]

/-- Each of a sequence of circuits computes as it did on its own. -/
theorem Solves.part (h : Solves (placeAll σ gates n) x v) {i : ℕ} (hi : i < n) :
    Solves (gates i) (fun k => fetch x v (offset gates i) (σ i k)) fun g => v (offset gates i + g) := by
  induction hi with
  | refl => rw [placeAll_succ, ← length_placeAll (σ := σ)] at h; simpa only [length_placeAll] using h.right
  | step _ ih => exact ih (placeAll_succ ▸ h).left

end ConcreteGap.Circuit
