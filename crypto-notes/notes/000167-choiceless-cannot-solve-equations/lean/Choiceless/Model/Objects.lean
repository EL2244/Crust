import Choiceless.Definitions
/-! The hereditarily finite sets: extensionality, induction, numbers and transitive closures. -/
namespace Choiceless
open Finset
noncomputable section

variable {A : Type}

namespace HF

variable {x y : HF A}

/-! ## From nested lists to atoms and sets -/

private theorem ofLists_inj {l l' : Lists A} : ofLists l = ofLists l' ↔ l.Equiv l' := Quotient.eq

private theorem ofLists_out (x : HF A) : ofLists (Quotient.out x) = x := Quotient.out_eq x

private theorem ofLists_ofList_inj {l l' : List (Lists A)} :
    ofLists (.ofList l) = ofLists (.ofList l') ↔ (l.map ofLists).toFinset = (l'.map ofLists).toFinset := by
  have subset (l l' : List (Lists A)) :
      Lists'.ofList l ⊆ Lists'.ofList l' ↔ (l.map ofLists).toFinset ⊆ (l'.map ofLists).toFinset := by
    simp [Lists'.subset_def, Lists'.mem_def, ← ofLists_inj, subset_iff]
    simp only [eq_comm]
  rw [Subset.antisymm_iff, ← subset, ← subset, ofLists_inj]
  exact Lists.Equiv.antisymm_iff

private theorem ofLists_ofList (l : List (Lists A)) : ofLists (.ofList l) = set (l.map ofLists).toFinset :=
  ofLists_ofList_inj.2 (by simp [Function.comp_def, ofLists_out])

@[simp] theorem set_inj {s t : Finset (HF A)} : set s = set t ↔ s = t :=
  ofLists_ofList_inj.trans (by simp [Function.comp_def, ofLists_out])

theorem atom_injective : Function.Injective (atom (A := A)) := fun _ _ h => by
  cases Lists.equiv_atom.1 (ofLists_inj.1 h); rfl

@[simp] theorem atom_inj {a b : A} : atom a = atom b ↔ a = b := atom_injective.eq_iff

@[simp] theorem atom_ne_set (a : A) (s : Finset (HF A)) : atom a ≠ set s := fun h => by
  cases Lists.equiv_atom.1 (ofLists_inj.1 h)

@[simp] theorem set_ne_atom (a : A) (s : Finset (HF A)) : set s ≠ atom a := (atom_ne_set a s).symm

private theorem atom_or_set (x : HF A) : (∃ a, x = atom a) ∧ x.elems = ∅ ∨ x = set x.elems := by
  have cases : ∀ l : Lists A,
      (∃ a, ofLists l = atom a) ∧ l.toList = [] ∨ ofLists l = set (l.toList.map ofLists).toFinset
    | ⟨false, .atom a⟩ => .inl ⟨⟨a, rfl⟩, rfl⟩
    | ⟨true, l⟩ => .inr ((congrArg ofLists (Lists.of_toList (l := .of' l) rfl)).symm.trans (ofLists_ofList _))
  simpa only [ofLists_out, elems, List.toFinset_eq_empty_iff, List.map_eq_nil_iff] using cases (Quotient.out x)

@[simp] theorem elems_atom (a : A) : (atom a).elems = ∅ := by simpa using atom_or_set (atom a)

@[simp] theorem elems_set (s : Finset (HF A)) : (set s).elems = s := by simpa [eq_comm] using atom_or_set (set s)

@[elab_as_elim, induction_eliminator]
protected theorem induction {motive : HF A → Prop} (atom : ∀ a, motive (atom a))
    (set : ∀ s, (∀ y ∈ s, motive y) → motive (set s)) (x : HF A) : motive x := by
  rw [← ofLists_out x]
  refine (Lists.inductionMut (fun l => motive (ofLists l)) (fun l => ∀ y ∈ l.toList, motive (ofLists y)) atom
    (fun l ih => ?_) nofun fun _ _ head tail => List.forall_mem_cons.2 ⟨head, tail⟩).1 _
  rw [← Lists'.of_toList l, ← Lists.ofList, ofLists_ofList]
  exact set _ (by simpa using ih)

/-! ## Membership -/

theorem wellFounded : WellFounded fun x y : HF A => x ∈ y.elems := ⟨fun x => by
  induction x with
  | atom a => exact ⟨_, by simp⟩
  | set s ih => exact ⟨_, by simpa using ih⟩⟩

instance : WellFoundedRelation (HF A) := ⟨_, wellFounded⟩

def IsAtom (x : HF A) : Prop := ∃ a, x = atom a

@[simp] theorem isAtom_atom (a : A) : (atom a).IsAtom := ⟨a, rfl⟩
@[simp] theorem not_isAtom_set (s : Finset (HF A)) : ¬(set s).IsAtom := by simp [IsAtom]

theorem set_elems (hx : ¬x.IsAtom) : set x.elems = x := by
  induction x with
  | atom a => exact (hx (isAtom_atom a)).elim
  | set s => rw [elems_set]

/-- Sets with the same elements are equal. -/
theorem set_ext (hx : ¬x.IsAtom) (hy : ¬y.IsAtom) (h : ∀ w, w ∈ x.elems ↔ w ∈ y.elems) : x = y := by
  rw [← set_elems hx, ← set_elems hy, Finset.ext h]

/-! ## Numbers and truth values -/

theorem zero_def : (0 : HF A) = set ∅ := rfl
theorem one_def : (1 : HF A) = set {0} := by show set (insert 0 (set ∅).elems) = _; rw [elems_set]; rfl

@[simp] theorem num_zero : (num 0 : HF A) = 0 := rfl
@[simp] theorem num_one : (num 1 : HF A) = 1 := rfl
@[simp] theorem elems_zero : (0 : HF A).elems = ∅ := elems_set _
@[simp] theorem elems_one : (1 : HF A).elems = {0} := by rw [one_def, elems_set]
@[simp] theorem not_isAtom_num (n : ℕ) : ¬(num n : HF A).IsAtom := by cases n <;> exact not_isAtom_set _
@[simp] theorem not_isAtom_zero : ¬(0 : HF A).IsAtom := not_isAtom_num 0
@[simp] theorem not_isAtom_one : ¬(1 : HF A).IsAtom := not_isAtom_num 1

theorem elems_num (n : ℕ) : (num n : HF A).elems = (range n).image num := by
  induction n with
  | zero => simp
  | succ n ih => rw [num, elems_set, ih, range_add_one, image_insert]

theorem mem_num {n : ℕ} : x ∈ (num n).elems ↔ ∃ i < n, num i = x := by simp [elems_num]

theorem not_mem_self (x : HF A) : x ∉ x.elems := wellFounded.irrefl.irrefl x

theorem num_injective : Function.Injective (num (A := A)) :=
  .of_lt_imp_ne fun i _ lt h => not_mem_self _ (mem_num.2 ⟨i, lt, h⟩)

@[simp] theorem num_inj {i j : ℕ} : (num i : HF A) = num j ↔ i = j := num_injective.eq_iff

@[simp] theorem card_num (n : ℕ) : (num n : HF A).elems.card = n := by
  rw [elems_num, card_image_of_injective _ num_injective, card_range]

instance : NeZero (1 : HF A) := ⟨fun h => Nat.one_ne_zero (num_injective h)⟩

@[simp] theorem truth_eq_one {P : Prop} : (truth P : HF A) = 1 ↔ P := by by_cases h : P <;> simp [truth, h]
@[simp] theorem truth_eq_zero {P : Prop} : (truth P : HF A) = 0 ↔ ¬P := by by_cases h : P <;> simp [truth, h]

/-! ## Transitive closure -/

variable {Y D : Set (HF A)}

theorem subset_tc (Y : Set (HF A)) : Y ⊆ tc Y := fun _ h _ _ sub => sub h
theorem isTransitive_tc (Y : Set (HF A)) : IsTransitive (tc Y) := fun y hy x hx D t sub => t y (hy D t sub) x hx
theorem tc_subset (t : IsTransitive D) (sub : Y ⊆ D) : tc Y ⊆ D := fun _ h => h D t sub

/-- A finite transitive set of objects that contains the atoms, 0 and 1. The pebble game is played on such sets. -/
structure IsDomain (D : Set (HF A)) : Prop where
  finite : D.Finite
  transitive : IsTransitive D
  atom : ∀ a, atom a ∈ D
  one : 1 ∈ D

theorem IsDomain.zero (h : IsDomain D) : 0 ∈ D := h.transitive 1 h.one 0 (by simp)

end HF
end
end Choiceless
