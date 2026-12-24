import GraphIsomorphism.Oracles.Definitions

/-! How the prices of attempts add up. Nothing here is about time. -/

noncomputable section

namespace GraphIsomorphism

open Complexity

theorem sum_union_le {ι : Type} [DecidableEq ι] (s t : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s ∪ t, f i ≤ ∑ i ∈ s, f i + ∑ i ∈ t, f i :=
  (Nat.le_add_right ..).trans_eq Finset.sum_union_inter

/-- The first question that one of several attempts names, or else all their results. -/
def gather {β : Type} (l : List (Tree ⊕ β)) : Tree ⊕ List β :=
  (l.filterMap fun r => r.getLeft?).head?.elim (.inr (l.filterMap fun r => r.getRight?)) .inl

namespace Oracle.Leads

variable {β γ : Type} {O : Oracle} {c c' : ℕ} {A : List Tree → Tree ⊕ β} {B C : List Tree → Tree ⊕ γ} {r : β} {r' : γ}

theorem done : O.Leads c (fun _ => .inr r) r := ⟨∅, by simp, by simp, fun _ => .inl rfl⟩

theorem mono (h : O.Leads c A r) (le : c ≤ c') : O.Leads c' A r :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans le, h.2.2⟩

theorem eq_inr (h : O.Leads c A r) {asked : List Tree} (none : (A asked).getLeft? = none) : A asked = .inr r := by
  obtain ⟨_, -, -, h⟩ := h
  obtain h | ⟨q, -, -, h⟩ := h asked
  · exact h
  · simp [h] at none

/-- `C` first asks what `A` asks, and then behaves as `B` does. -/
theorem trans (h : O.Leads c A r) (h' : O.Leads c' B r') (stop : ∀ asked q, A asked = .inl q → C asked = .inl q)
    (go : ∀ asked, A asked = .inr r → C asked = B asked) : O.Leads (c + c') C r' := by
  obtain ⟨s, ok, le, h⟩ := h
  obtain ⟨s', ok', le', h'⟩ := h'
  refine ⟨s ∪ s', fun q hq => (Finset.mem_union.1 hq).elim (ok q) (ok' q),
    (sum_union_le ..).trans (Nat.add_le_add le le'), fun asked => ?_⟩
  obtain h | ⟨q, mem, new, h⟩ := h asked
  · rw [go asked h]
    exact (h' asked).imp_right fun ⟨q, mem, h⟩ => ⟨q, Finset.mem_union_right _ mem, h⟩
  · exact .inr ⟨q, Finset.mem_union_left _ mem, new, stop asked q h⟩

theorem gather {ι : Type} {c : ι → ℕ} {A : ι → List Tree → Tree ⊕ β} {r : ι → β} (h : ∀ i, O.Leads (c i) (A i) (r i))
    (l : List ι) : O.Leads (l.map c).sum (fun asked => gather (l.map fun i => A i asked)) (l.map r) := by
  induction l with
  | nil => exact done
  | cons i l ih =>
    have rest : O.Leads (l.map c).sum
        (fun asked => (GraphIsomorphism.gather (l.map fun i => A i asked)).map id (r i :: ·)) (r i :: l.map r) :=
      ih.trans (c' := 0) done (fun _ _ h => by rw [h]; rfl) fun _ h => by rw [h]; rfl
    rw [List.map_cons, List.sum_cons]
    refine (h i).trans rest (fun _ _ h => by simp [GraphIsomorphism.gather, h]) fun asked h => ?_
    simp only [GraphIsomorphism.gather, List.map_cons, h, List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr]
    cases (List.filterMap (fun r => r.getLeft?) (l.map fun i => A i asked)).head? <;> rfl

end Oracle.Leads

end GraphIsomorphism
