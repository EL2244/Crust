import Mathlib
/-!
# Counting the bits of a message

A message is any function, and it has ℓ bits if it takes at most 2^ℓ values. With the rules below, its length can be added
up from its description, and it never has to be encoded as a string.
-/
namespace Superquadratic
variable {Ω α β κ : Type*} {f : Ω → α} {g : Ω → β} {ℓ ℓ' : ℕ}

/-- The function takes at most 2^ℓ values. -/
def HasBits (f : Ω → α) (ℓ : ℕ) : Prop := ∃ values : Finset α, values.card ≤ 2 ^ ℓ ∧ ∀ ω, f ω ∈ values

open Classical in
/-- The table of a function on a finite set of arguments. -/
noncomputable def tabulate (A : Finset κ) (f : κ → α) (k : κ) : Option α := if k ∈ A then some (f k) else none

theorem tabulate_eq_iff {A : Finset κ} {f f' : κ → α} : tabulate A f = tabulate A f' ↔ ∀ k ∈ A, f k = f' k := by
  refine funext_iff.trans (forall_congr' fun k => ?_)
  by_cases h : k ∈ A <;> simp [tabulate, h]

namespace HasBits

theorem of_card [Fintype α] (f : Ω → α) (h : Fintype.card α ≤ 2 ^ ℓ) : HasBits f ℓ :=
  ⟨Finset.univ, h, fun _ => Finset.mem_univ _⟩

theorem mono (h : HasBits f ℓ) (le : ℓ ≤ ℓ') : HasBits f ℓ' :=
  h.imp fun _ h => ⟨h.1.trans (Nat.pow_le_pow_right two_pos le), h.2⟩

theorem comp (h : HasBits f ℓ) (e : κ → Ω) : HasBits (fun k => f (e k)) ℓ :=
  h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

/-- Whatever can be read off from a message is no longer than the message. -/
theorem of_factorsThrough (h : HasBits f ℓ) (determined : g.FactorsThrough f) : HasBits g ℓ := by
  classical
  obtain ⟨values, card, mem⟩ := h
  rcases isEmpty_or_nonempty Ω with empty | ⟨⟨ω₀⟩⟩
  · exact ⟨∅, Nat.zero_le _, fun ω => empty.elim ω⟩
  have : Nonempty β := ⟨g ω₀⟩
  obtain ⟨decode, rfl⟩ := (Function.factorsThrough_iff g).1 determined
  exact ⟨values.image decode, Finset.card_image_le.trans card, fun ω => Finset.mem_image_of_mem _ (mem ω)⟩

/-- A message in two parts, where the first part says what the second is about. -/
theorem append {g : α → Ω → β} (hf : HasBits f ℓ) (hg : ∀ ω, HasBits (g (f ω)) ℓ') :
    HasBits (fun ω => (f ω, g (f ω) ω)) (ℓ + ℓ') := by
  classical
  obtain ⟨first, card, mem⟩ := hf
  have (a : α) : ∃ second : Finset β, second.card ≤ 2 ^ ℓ' ∧ ∀ ω, f ω = a → g a ω ∈ second := by
    by_cases h : ∃ ω, f ω = a
    · obtain ⟨ω, rfl⟩ := h
      exact (hg ω).imp fun _ h => ⟨h.1, fun _ _ => h.2 _⟩
    · exact ⟨∅, Nat.zero_le _, fun ω e => (h ⟨ω, e⟩).elim⟩
  choose second card' mem' using this
  refine ⟨first.biUnion fun a => (second a).image (Prod.mk a), ?_, fun ω =>
    Finset.mem_biUnion.2 ⟨_, mem ω, Finset.mem_image_of_mem _ (mem' _ ω rfl)⟩⟩
  calc _ ≤ first.card * 2 ^ ℓ' := Finset.card_biUnion_le_card_mul _ _ _ fun a _ => Finset.card_image_le.trans (card' a)
    _ ≤ 2 ^ (ℓ + ℓ') := by rw [pow_add]; gcongr

theorem pair (hf : HasBits f ℓ) (hg : HasBits g ℓ') : HasBits (fun ω => (f ω, g ω)) (ℓ + ℓ') :=
  hf.append (g := fun _ => g) fun _ => hg

theorem pi [Fintype κ] {α : κ → Type*} {f : Ω → ∀ k, α k} (h : ∀ k, HasBits (f · k) ℓ) :
    HasBits f (Fintype.card κ * ℓ) := by
  classical
  choose values card mem using h
  refine ⟨Fintype.piFinset values, ?_, fun ω => Fintype.mem_piFinset.2 fun k => mem k ω⟩
  rw [Fintype.card_piFinset, pow_mul']
  exact Finset.prod_le_pow_card _ _ _ fun k _ => card k

protected theorem tabulate {A : Finset κ} {n : ℕ} {f : Ω → κ → α} (card : A.card ≤ n)
    (h : ∀ k ∈ A, HasBits (f · k) ℓ) : HasBits (fun ω => tabulate A (f ω)) (n * ℓ) := by
  have all : HasBits (fun ω (k : A) => f ω k) (Fintype.card A * ℓ) := pi fun k => h k k.2
  rw [Fintype.card_coe] at all
  exact (all.mono (by gcongr)).of_factorsThrough fun ω ω' e => tabulate_eq_iff.2 fun k hk => congrFun e ⟨k, hk⟩

/-- A set of at most n elements is sent as a list. -/
theorem finset [Fintype α] {n : ℕ} {f : Ω → Finset α} (h : Fintype.card α < 2 ^ ℓ) (card : ∀ ω, (f ω).card ≤ n) :
    HasBits f (n * ℓ) := by
  have list : HasBits (fun ω (k : Fin n) => (f ω).toList[k.val]?) (Fintype.card (Fin n) * ℓ) :=
    pi fun _ => of_card _ (by rwa [Fintype.card_option])
  have mem (ω a) : a ∈ f ω ↔ ∃ k : Fin n, (f ω).toList[k.val]? = some a := by
    rw [← Finset.mem_toList]
    refine ⟨fun h => ?_, fun ⟨k, h⟩ => List.mem_of_getElem? h⟩
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem h
    exact ⟨⟨k, lt.trans_le ((Finset.length_toList _).trans_le (card ω))⟩, List.getElem?_eq_getElem lt⟩
  rw [Fintype.card_fin] at list
  refine list.of_factorsThrough fun ω ω' e => Finset.ext fun a => ?_
  rw [mem, mem]
  exact exists_congr fun k => Eq.congr_left (congrFun e k)

end HasBits
end Superquadratic
