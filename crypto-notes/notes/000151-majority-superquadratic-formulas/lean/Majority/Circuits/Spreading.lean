import Majority.Circuits.Nodes

/-!
# How changes spread through a circuit

Section 15.1. Changes travel along wires. If adding a variable changes at most c gates of its neighbourhood, then its
effect dies out strictly inside that neighbourhood. Such variables do not interact if their neighbourhoods are disjoint.

We watch only the gates in a set `G`. This lets us pass to a subcircuit, and ignore gates that compute constants.
-/

namespace Majority.Circuits
open Complexity Finset

variable {ι κ : Type} [DecidableEq ι] (C : Circuit ι κ)

/-- The variables from which a path of length at most `r` leads to a node. -/
def near : ℕ → Node C → Finset ι
  | _, .input i => {i}
  | r + 1, .gate j => univ.biUnion fun a => near r (C.arg j a)
  | _, _ => ∅

/-- **Lemma 15.1.** -/
theorem card_near_le (binary : C.Over .binary) (r : ℕ) (w : Node C) : #(near C r w) ≤ 2 ^ r := by
  induction r generalizing w with
  | zero => cases w <;> simp [near]
  | succ r ih =>
    cases w with
    | gate j =>
      refine (card_biUnion_le_card_mul _ _ _ fun a _ => ih (C.arg j a)).trans ?_
      simpa [pow_succ', GateSet.binary] using binary j
    | _ => simp [near, Nat.one_le_two_pow]

/-- V(y): the watched gates within c + 1 steps of the variable `y`. -/
def neighbourhood (G : Finset (Fin C.size)) (c : ℕ) (y : ι) : Finset (Fin C.size) := {j ∈ G | y ∈ near C (c + 1) (.gate j)}

/-- If the node is a gate and is not constant, then it is watched. -/
def Covered (G : Finset (Fin C.size)) (w : Node C) : Prop := ∀ j S T, w = .gate j → val C w S ≠ val C w T → j ∈ G

/-- Adding `y` to the input `X` changes the node. -/
abbrev Changes (X : Finset ι) (y : ι) (w : Node C) : Prop := val C w X ≠ val C w (insert y X)

variable {C} {G : Finset (Fin C.size)} {c : ℕ} {X Y : Finset ι} (closed : ∀ j ∈ G, ∀ a, Covered C G (C.arg j a))

theorem eq_of_changes_input {y i : ι} (h : Changes C X y (.input i)) : y = i := by
  by_contra e; exact h (by simp [val_input, Ne.symm e])

theorem exists_changes_arg {y : ι} {j : Fin C.size} (h : Changes C X y (.gate j)) : ∃ a, Changes C X y (C.arg j a) :=
  not_forall.1 (mt (val_gate_congr C) h)

include closed

/-- A quiet variable's change stops strictly inside its neighbourhood: every gate that reads a changed node lies in it.
For a changed node ends a path of changed nodes from `y`, and that path has at most `c` gates. -/
theorem mem_neighbourhood_of_changes {y : ι} (quiet : #{j ∈ neighbourhood C G c y | Changes C X y (.gate j)} ≤ c)
    {j : Fin C.size} (hj : j ∈ G) {a} (h : Changes C X y (C.arg j a)) : j ∈ neighbourhood C G c y := by
  set Γ := {j ∈ neighbourhood C G c y | Changes C X y (.gate j)}
  suffices path : ∀ w, Covered C G w → Changes C X y w → ∀ r, (∀ i, w = .gate i → #{j ∈ Γ | j ≤ i} ≤ r) → y ∈ near C r w from
    mem_filter.2 ⟨hj, mem_biUnion.2 ⟨a, mem_univ a, path _ (closed j hj a) h c fun _ _ => (card_filter_le _ _).trans quiet⟩⟩
  intro w
  induction w using node_induction with
  | input i => exact fun _ h r _ => by simp [near, eq_of_changes_input h]
  | const b => exact fun _ h => (h rfl).elim
  | gate j ih =>
    intro covered changed r hr
    have hj := covered j _ _ rfl changed
    obtain ⟨a, ha⟩ := exists_changes_arg changed
    have step (r) (h : ∀ i, C.arg j a = .gate i → #{j ∈ Γ | j ≤ i} ≤ r) : y ∈ near C (r + 1) (.gate j) :=
      mem_biUnion.2 ⟨a, mem_univ a, ih a (closed j hj a) ha r h⟩
    have counted : j ∈ {i ∈ Γ | i ≤ j} := mem_filter.2
      ⟨mem_filter.2 ⟨mem_filter.2 ⟨hj, step c fun _ _ => (card_filter_le _ _).trans quiet⟩, changed⟩, le_rfl⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((card_pos.2 ⟨j, counted⟩).trans_le (hr j rfl))
    refine step r fun i hi => Nat.le_of_lt_succ ((card_lt_card ?_).trans_le (hr j rfl))
    have before := C.acyclic j a i hi
    exact ⟨fun k hk => by grind, fun sub => (mem_filter.1 (sub counted)).2.not_gt before⟩

variable (quiet : ∀ y ∈ Y, #{j ∈ neighbourhood C G c y | Changes C X y (.gate j)} ≤ c)
  (apart : (Y : Set ι).PairwiseDisjoint (neighbourhood C G c))
include quiet apart

/-- At most one of the variables affects the inputs of a gate. -/
theorem eq_of_changes_arg {y z : ι} (hy : y ∈ Y) (hz : z ∈ Y) {j : Fin C.size} (hj : j ∈ G) {a b}
    (ha : Changes C X y (C.arg j a)) (hb : Changes C X z (C.arg j b)) : y = z :=
  by_contra fun e => disjoint_left.1 (apart hy hz e) (mem_neighbourhood_of_changes closed (quiet y hy) hj ha)
    (mem_neighbourhood_of_changes closed (quiet z hz) hj hb)

/-- **Lemma 15.2.** At most one of the variables changes a given node. -/
theorem card_changes_le_one {w : Node C} (covered : Covered C G w) : #{y ∈ Y | Changes C X y w} ≤ 1 := by
  refine card_le_one.2 fun y hy z hz => ?_
  rw [mem_filter] at hy hz
  cases w with
  | input i => exact (eq_of_changes_input hy.2).trans (eq_of_changes_input hz.2).symm
  | const b => exact (hy.2 rfl).elim
  | gate j =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (exists_changes_arg hy.2) (exists_changes_arg hz.2)
    exact eq_of_changes_arg closed quiet apart hy.1 hz.1 (covered j _ _ rfl hy.2) ha hb

/-- **Lemma 15.2.** When several of the variables are added, a node notices only the one that changes it alone. -/
theorem val_union_eq {w : Node C} (covered : Covered C G w) {Z Z' : Finset ι} (hZ : Z ⊆ Y) (hZ' : Z' ⊆ Y)
    (agree : ∀ y ∈ Y, Changes C X y w → (y ∈ Z ↔ y ∈ Z')) : val C w (X ∪ Z) = val C w (X ∪ Z') := by
  induction w using node_induction generalizing Z Z' with
  | input i =>
    have h := agree i
    simp only [Changes, val_input] at h ⊢
    clear closed quiet apart agree covered
    grind
  | const b => rfl
  | gate j ih =>
    by_contra differ
    have hj := covered j _ _ rfl differ
    refine differ ?_
    by_cases touched : ∃ y ∈ Y, ∃ a, Changes C X y (C.arg j a)
    · obtain ⟨y, hy, a, ha⟩ := touched
      have only {Z Z'} (hZ : Z ⊆ Y) (hZ' : Z' ⊆ Y) (h : y ∈ Z ↔ y ∈ Z') : val C (.gate j) (X ∪ Z) = val C (.gate j) (X ∪ Z') :=
        val_gate_congr C fun b => ih b (closed j hj b) hZ hZ' fun z hz hb =>
          eq_of_changes_arg closed quiet apart hy hz hj ha hb ▸ h
      by_cases changed : Changes C X y (.gate j)
      · exact only hZ hZ' (agree y hy changed)
      have same {Z} (hZ : Z ⊆ Y) : val C (.gate j) (X ∪ Z) = val C (.gate j) X := by
        by_cases h : y ∈ Z
        · rw [only hZ (singleton_subset_iff.2 hy) (by simpa using h), not_not.1 changed, union_comm, ← insert_eq]
        · rw [only hZ (empty_subset _) (by simpa using h), union_empty]
      rw [same hZ, same hZ']
    · exact val_gate_congr C fun a => ih a (closed j hj a) hZ hZ' fun y hy h => (touched ⟨y, hy, a, h⟩).elim

/-- So by leaving out one variable for each node of `W`, we get a subcube on which all of them are constant. -/
theorem exists_unnoticed {W : Finset (Node C)} (covered : ∀ w ∈ W, Covered C G w) :
    ∃ Y₀ ⊆ Y, #Y ≤ #Y₀ + #W ∧ ∀ w ∈ W, ConstantOn C w X (X ∪ Y₀) := by
  refine ⟨Y \ W.biUnion fun w => {y ∈ Y | Changes C X y w}, sdiff_subset, ?_, fun w hw => ⟨val C w X, fun S lower upper => ?_⟩⟩
  · refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ?_ _)
    simpa using card_biUnion_le_card_mul W _ 1 fun w hw => card_changes_le_one closed quiet apart (covered w hw)
  · have extra {y} (hy : y ∈ S \ X) := mem_sdiff.1 ((mem_union.1 (upper (mem_sdiff.1 hy).1)).resolve_left (mem_sdiff.1 hy).2)
    have h := val_union_eq closed quiet apart (covered w hw) (Z := S \ X) (fun y hy => (extra hy).1) (empty_subset _)
      fun y hy changed => iff_of_false (fun h => (extra h).2 (mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨hy, changed⟩⟩)) (notMem_empty y)
    rwa [union_sdiff_of_subset lower, union_empty] at h

end Majority.Circuits
