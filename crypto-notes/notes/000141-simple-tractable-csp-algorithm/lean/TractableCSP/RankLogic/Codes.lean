import TractableCSP.RankLogic.Definable

/-!
# Partial assignments as tuples of variables

The elements of the structure are the variables of the instance, so the values in D have to be written with them. A code
has k places. Each place has an entry for a variable v and an entry for every value a, and it says v ↦ a if these two entries
differ. Every tuple is read as some assignment, and an assignment has many codes.
-/

noncomputable section
namespace TractableCSP.RankLogic
open Finset

variable {V D X : Type} {σ : Vocabulary} {k : ℕ}

/-- The length of a code. -/
def width (k : ℕ) (D : Type) : ℕ := Nat.card (Fin k × Option D)

open Classical in
/-- A value with the property, if there is one. -/
def pick (P : D → Prop) : Option D := if h : ∃ a, P a then some h.choose else none

variable [Fintype D]

/-- The position of an entry of the place j. -/
def entry (j : Fin k) (a : Option D) : Fin (width k D) := Finite.equivFin _ (j, a)

/-- The assignment that a tuple of variables stands for. -/
def decode (k : ℕ) (D : Type) [Fintype D] (x : Fin (width k D) → V) : Partial V D := fun v =>
  pick fun a => ∃ j, x (entry j none) = v ∧ ¬ x (entry j (some a)) = v

theorem card_vars_decode [Fintype V] (x : Fin (width k D) → V) : #(vars (decode k D x)) ≤ k := by
  classical
  have sub : vars (decode k D x) ⊆ univ.image fun j => x (entry j none) := fun v mem => by
    obtain ⟨_, j, rfl, _⟩ : ∃ a j, x (entry j none) = v ∧ ¬ x (entry j (some a)) = v := by
      simpa [vars, decode, pick] using mem
    exact mem_image_of_mem _ (mem_univ j)
  simpa using (card_le_card sub).trans card_image_le

/-- If there are two variables, then every assignment to at most k variables has a code. -/
theorem exists_code [Fintype V] [Nontrivial V] {y : Partial V D} (size : #(vars y) ≤ k) : ∃ x, decode k D x = y := by
  classical
  obtain ⟨place⟩ : Nonempty (vars y ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  obtain ⟨owner, owns⟩ : ∃ owner : Fin k → V, ∀ v, owner (place v) = v :=
    ⟨Function.extend place Subtype.val (Classical.arbitrary _), place.injective.extend_apply _ _⟩
  choose other differs using exists_ne (α := V)
  obtain ⟨x, owners, values⟩ : ∃ x : Fin (width k D) → V,
      (∀ j, x (entry j none) = owner j) ∧ ∀ j a, ¬ x (entry j (some a)) = owner j ↔ y (owner j) = some a :=
    ⟨fun i => let (j, a) := (Finite.equivFin _).symm i; if a ≠ none ∧ y (owner j) = a then other (owner j) else owner j,
      by simp [entry], by simp [entry, differs]⟩
  refine ⟨x, funext fun v => ?_⟩
  have reads (a : D) : (∃ j, x (entry j none) = v ∧ ¬ x (entry j (some a)) = v) ↔ y v = some a := by
    simp only [owners]
    refine ⟨by rintro ⟨j, rfl, h⟩; exact (values j a).1 h, fun h => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, owner j = v := ⟨_, owns ⟨v, by simp [vars, h]⟩⟩
    exact ⟨j, rfl, (values j a).2 h⟩
  simp only [decode, reads]
  cases y v <;> simp [pick]

/-! ## What first-order logic can say about codes -/

variable (y z : Fin (width k D) → X) (v : X)

theorem definable_value (value : Option D) :
    Definable (σ := σ) fun _ _ _ _ a => decode k D (fun i => a (y i)) (a v) = value :=
  Definable.cases (test := fun b _ _ _ _ a => ∃ j, a (y (entry j none)) = a v ∧ ¬ a (y (entry j (some b))) = a v)
    (fun _ => by first_order []) fun reads => .const (pick reads = value)

theorem definable_equal :
    Definable (σ := σ) fun _ _ _ _ a => decode k D (fun i => a (y i)) = decode k D fun i => a (z i) := by
  have spell {V : Type} (y z : Partial V D) : y = z ↔ ∀ v value, z v = value → y v = value := by simp [funext_iff]
  simp only [spell]
  first_order [definable_value ..]

theorem definable_sameVars :
    Definable (σ := σ) fun _ _ _ _ a => vars (decode k D fun i => a (y i)) = vars (decode k D fun i => a (z i)) := by
  simp only [vars, Finset.ext_iff, mem_filter, mem_univ, Option.isSome_iff_exists]
  first_order [definable_value ..]

theorem definable_assign (b : D) : Definable (σ := σ) fun _ _ _ _ a =>
    decode k D (fun i => a (z i)) = assign (decode k D fun i => a (y i)) (a v) b := by
  have spell {V : Type} [DecidableEq V] (y z : Partial V D) (v : V) :
      z = assign y v b ↔ z v = some b ∧ ∀ u, ¬ u = v → ∀ value, y u = value → z u = value := by
    simp [assign, Function.eq_update_iff]
  simp only [spell]
  first_order [definable_value ..]

theorem definable_fewer : Definable (σ := σ) fun _ _ _ _ a => #(vars (decode k D fun i => a (y i))) < k := by
  have spell {V : Type} (U : Finset V) : #U < k ↔ ¬ ∃ x : Fin k → V, (∀ i, x i ∈ U) ∧ ∀ i j, x i = x j → i = j := by
    rw [← not_le, not_iff_not]
    refine ⟨fun many => ?_, fun ⟨x, mem, distinct⟩ => ?_⟩
    · obtain ⟨x, sub⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k) (s := U) (by simpa using many)
      exact ⟨x, fun i => sub ⟨i, rfl⟩, fun _ _ same => x.injective same⟩
    · simpa using card_le_card_of_injOn (s := univ) (t := U) x (fun i _ => mem i) fun i _ j _ => distinct i j
  simp only [spell]
  simp only [vars, mem_filter, mem_univ, Option.isSome_iff_exists]
  first_order [definable_value ..]

end TractableCSP.RankLogic
