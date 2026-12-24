import Superlinear.SignedSums
import Superlinear.SignedSelection

/-! # Moving items along selected edges

In the graph of Lemma 9.2, each item has eight edges that lead to slots, and each slot has at most 64 edges. A selection
marks some edges at each item, and the item goes along one of its marked edges. Since both degrees are bounded, the sign
of a selection and the movement of the items take a constant number of gates for each bit. This file counts them.

Any function of the eight marks at an item is taken from a table of 256 entries, which costs 2560 gates if its value is
one bit. Nothing depends on the size of these constants. -/

noncomputable section
namespace Superlinear.Recursion.SelectedEdges
open Complexity Finset
variable {ι : Type} [Fintype ι] {n : ℕ}

section
variable (edge : ι → Fin 8 → Fin n)

/-- The edges that lead to the slot `r`. -/
def into (r : Fin n) : Finset (ι × Fin 8) := univ.filter fun e => edge e.1 e.2 = r

/-- The slot to which the selection `p` sends the item `i`. -/
def slotOf (p : ι → Word 8) (i : ι) : Fin n := edge i (chosenEdge (p i))

/-- An item with the marks `x` goes along its edge number `j`. -/
def takes (x : Word 8) (j : Fin 8) : Bool := decide (x ≠ 0 ∧ chosenEdge x = j)

/-- The item that the slot `r` receives. The slot looks at its edges in turn, until it finds one that is taken. -/
def sourceOf (p : ι → Word 8) (r : Fin n) : Option ι :=
  ((into edge r).toList.find? fun e => takes (p e.1) e.2).map Prod.fst

end

variable {edge : ι → Fin 8 → Fin n}

theorem mem_into {r : Fin n} {e : ι × Fin 8} : e ∈ into edge r ↔ edge e.1 e.2 = r := by simp [into]

/-- In a matching, every item with a mark arrives at its slot. -/
theorem sourceOf_eq_some {p : ι → Word 8} (matched : IsMatching edge p) (r : Fin n) (i : ι) :
    sourceOf edge p r = some i ↔ p i ≠ 0 ∧ slotOf edge p i = r := by
  unfold sourceOf
  rcases found : (into edge r).toList.find? fun e => takes (p e.1) e.2 with _ | e
  · have unused := List.find?_eq_none.1 found (i, chosenEdge (p i))
    rw [found]
    exact ⟨by simp, fun h => absurd (decide_eq_true ⟨h.1, rfl⟩) (unused (mem_toList.2 (mem_into.2 h.2)))⟩
  · obtain ⟨marked, chosen⟩ : p e.1 ≠ 0 ∧ chosenEdge (p e.1) = e.2 := of_decide_eq_true (List.find?_some found :)
    have arrives := mem_into.1 (mem_toList.1 (List.mem_of_find?_eq_some found))
    rw [← chosen] at arrives
    rw [found, Option.map_some, Option.some.injEq]
    exact ⟨fun same => same ▸ ⟨marked, arrives⟩, fun h => matched.chosen_injective marked h.1 (arrives.trans h.2.symm)⟩

/-! ## Counting the gates -/

/-- To test for a matching, each slot compares all pairs of its edges. -/
theorem hasCirc_isMatching (degree : ∀ r, (into edge r).card ≤ 64) :
    HasCirc (fun p : ι → Word 8 => IsMatching edge p) (2 ^ 14 * n) := by
  have atSlot (r : Fin n) : HasCirc (fun p : ι → Word 8 =>
      ∀ e ∈ into edge r, ∀ e' ∈ into edge r, p e.1 e.2 = 1 → p e'.1 e'.2 = 1 → e.1 = e'.1) (64 * (64 * 3 + 1)) := by
    gates
    linarith [degree r, Nat.mul_le_mul (degree r) (degree r)]
  refine (Circ.of_iff (Circ.all atSlot) fun p => ?_).mono (by lengths; omega)
  simp only [mem_into]
  exact ⟨fun h r e he e' he' a b => h _ _ _ _ a b (he.trans he'.symm),
    fun h u i v j a b same => h _ (u, i) same (v, j) rfl a b⟩

/-- The sign of a selection for a set of flagged items is a test, times a sign for each item. -/
theorem isSignedSum_sign (items : Fintype.card ι ≤ 2 * n) (degree : ∀ r, (into edge r).card ≤ 64) (pos : 0 < n) :
    IsSignedSum (fun p : (ι → Bool) × (ι → Word 8) => selectionSign edge (fun i => p.1 i) p.2) (2 ^ 18 * n) := by
  have matching : HasCirc (fun p : (ι → Bool) × (ι → Word 8) => IsMatching edge p.2) (2 ^ 14 * n) :=
    (hasCirc_isMatching degree).comp_proj IsProj.id.snd
  have valid : HasCirc (fun p : (ι → Bool) × (ι → Word 8) => IsMatching edge p.2 ∧ ∀ v, p.1 v ↔ p.2 v ≠ 0)
    (2 ^ 15 * n) := by gates
  have parity (v : ι) : HasCirc (fun p : (ι → Bool) × (ι → Word 8) => selectionParity (p.2 v)) 2560 := by
    gates [HasCirc.table selectionParity]
  exact ((IsSignedSum.test valid).mul (.prod univ fun v _ => .sign (parity v))).mono (by lengths; omega)

/-- A chain of multiplexers picks the first item on a list that passes its test. -/
theorem hasCirc_find {γ α E : Type} [Bits γ] [Bits α] {test : γ → E → Bool} {item : γ → E → α} {s : ℕ} (idle : α)
    (tests : ∀ e, HasCirc (fun x => test x e) s) (items : ∀ e, HasCirc (fun x => item x e) 0) :
    ∀ list : List E, HasCirc (fun x => (list.find? (test x)).elim idle (item x)) (list.length * (s + 3 * len α))
  | [] => (Circ.const idle).mono (Nat.zero_le _)
  | e :: list => by
    refine ((Circ.ite (P := fun x => test x e = true) (Circ.eq_true (tests e)) (items e)
      (hasCirc_find idle tests items list)).congr (f := fun x => if test x e = true then _ else _) fun x => ?_).mono ?_
    · cases h : test x e <;> simp [h]
    · rw [List.length_cons]; linarith

/-- Moving the items to their slots. A slot that receives nothing holds `idle`. -/
theorem hasCirc_gather (degree : ∀ r, (into edge r).card ≤ 64) {α : Type} [Strings α] (idle : α) :
    HasCirc (fun (p : (ι → Word 8) × (ι → α)) r => (sourceOf edge p.1 r).elim idle p.2) (2 ^ 18 * n * (len α + 1)) := by
  refine (HasCirc.pi_const (s := 64 * (2560 + 3 * len α)) fun r => ?_).mono (by lengths; nlinarith)
  have tests (e : ι × Fin 8) : HasCirc (fun p : (ι → Word 8) × (ι → α) => takes (p.1 e.1) e.2) 2560 :=
    ((HasCirc.table fun x : Word 8 => takes x e.2).comp (Circ.entry (Circ.fst Circ.id) e.1)).mono (by lengths; omega)
  have first := hasCirc_find (item := fun p e => p.2 e.1) idle tests (fun e => by gates) (into edge r).toList
  refine (first.congr fun p => ?_).mono (Nat.mul_le_mul_right _ (by simpa using degree r))
  unfold sourceOf
  generalize List.find? _ _ = found
  cases found <;> rfl

/-- Bringing the contents of the slots back to the items. -/
theorem hasCirc_scatter (items : Fintype.card ι ≤ 2 * n) (α : Type) [Strings α] :
    HasCirc (fun (p : (ι → Word 8) × (Fin n → α)) i => p.2 (slotOf edge p.1 i)) (2 ^ 18 * n * (len α + 1)) := by
  have fetch (i : ι) := HasCirc.cases (s := 0)
    (f := fun (x : Word 8) (p : (ι → Word 8) × (Fin n → α)) => p.2 (edge i (chosenEdge x)))
    (Circ.entry (Circ.fst Circ.id) i) fun x => by gates
  refine (HasCirc.pi_const fetch).mono ((Nat.mul_le_mul_right _ items).trans ?_)
  lengths
  linarith [Nat.zero_le (n * len α)]

end Superlinear.Recursion.SelectedEdges
