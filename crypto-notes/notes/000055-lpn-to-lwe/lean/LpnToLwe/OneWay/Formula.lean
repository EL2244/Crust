import LpnToLwe.Circuits.Checked
import LpnToLwe.Circuits.Programming

/-!
# Conditions given by small formulas

A formula of size `n` is evaluated with `n` registers in `n` steps. That is all the care that the simulation of a Turing
machine in linear space needs.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {Y ι : Type} {A : Set (Y → F2)} {m n : ℕ} {p q : Y → Prop}

/-- The condition `p` is decided from the bits `A` with `n` registers in `n` steps. -/
def Decided (A : Set (Y → F2)) (n : ℕ) (p : Y → Prop) : Prop := Computes A n n {fun y => 𝟙[p y]}

namespace Decided

theorem congr (h : Decided A m p) (le : m ≤ n) (same : ∀ y, p y ↔ q y) : Decided A n q :=
  (Computes.le h le le).congr fun y => by rw [same y]

theorem le (h : Decided A m p) (le : m ≤ n) : Decided A n p := Computes.le h le le

theorem const (P : Prop) : Decided A 1 fun _ => P := Computes.const _

theorem connect (op : Prop → Prop → Prop) (hp : Decided A m p) (hq : Decided A n q) :
    Decided A (m + (n + 1)) fun y => op (p y) (q y) := by
  have value (P : Prop) : (𝟙[P] : F2) = 1 ↔ P := by by_cases h : P <;> simp [h]
  exact (Computes.trans hp ((Computes.inputs hq Set.subset_union_left).trans
    (.op (fun a b => 𝟙[op (a = 1) (b = 1)]) (.inr (.inl (.inr rfl))) (.inr (.inr rfl))))).congr fun y => by
      simp only [value]

theorem all (s : Finset ι) {p : ι → Y → Prop} (h : ∀ i ∈ s, Decided A n (p i)) :
    Decided A (#s * (n + 1) + 1) fun y => ∀ i ∈ s, p i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const True).congr (by omega) (by simp)
  | insert i s new ih =>
    rw [forall_mem_insert] at h
    exact (connect And h.1 (ih h.2)).congr (by rw [card_insert_of_notMem new]; linarith) (by simp)

/-- Distinguish cases by the value of `g`. -/
theorem cases (s : Finset ι) (g : Y → ι) (mem : ∀ y, g y ∈ s) (test : ∀ v ∈ s, Decided A m (g · = v))
    (h : ∀ v ∈ s, ∃ q, Decided A n q ∧ ∀ y, g y = v → (q y ↔ p y)) : Decided A (#s * (m + n + 2) + 1) p := by
  refine (all s (n := m + (n + 1)) (p := fun v y => g y = v → p y) fun v hv => ?_).congr le_rfl fun y =>
    ⟨fun h => h _ (mem y) rfl, fun h _ _ _ => h⟩
  obtain ⟨q, hq, same⟩ := h v hv
  exact (connect (· → ·) (test v hv) hq).congr le_rfl fun y => imp_congr_right (same y)

/-- Any property of a value that is given by its indicators. -/
theorem ofValue (s : Finset ι) (g : Y → ι) (mem : ∀ y, g y ∈ s) (test : ∀ v ∈ s, Decided A 0 (g · = v)) (P : ι → Prop) :
    Decided A (#s * 3 + 1) fun y => P (g y) :=
  cases s g mem test fun v _ => ⟨_, const (P v), fun _ h => h ▸ Iff.rfl⟩

end Decided
end LpnToLwe
