import SymmetricActions.FalseSymmetry

/-! # Matching points class by class

The solver often has a relation between the points of two objects that pairs off whole classes, and wants a permutation
inside it. Greedy exchanges find one whenever there is one. -/

noncomputable section
namespace SymmetricActions.Solver
open Equiv Finset Complexity

/-! ## Searching and repeating -/

section
variable {α : Type}

/-- A process that lowers some measure whenever it moves comes to rest. -/
theorem iterate_rests {f : α → α} (μ : α → ℕ) (lowers : ∀ a, f a ≠ a → μ (f a) < μ a) {N : ℕ} {a : α} (le : μ a ≤ N) :
    f (f^[N] a) = f^[N] a := by
  induction N generalizing a with
  | zero => exact by_contra fun moves => by have := lowers a moves; omega
  | succ N ih =>
    by_cases fixed : f a = a
    · rw [Function.iterate_fixed fixed, fixed]
    · exact ih (a := f a) (by have := lowers a fixed; omega)

/-- So does one that only deletes elements of a finite set. -/
theorem iterate_rests_of_subset {f : Finset α → Finset α} (deletes : ∀ s, f s ⊆ s) (s : Finset α) :
    f (f^[#s] s) = f^[#s] s :=
  iterate_rests card (fun s ne => card_lt_card (lt_of_le_of_ne (deletes s) ne)) le_rfl

variable [Finite α] [Coded α]

open Classical in
/-- The first element with a given property, if there is one. -/
def first (P : α → Prop) : Option α := (allOf α).find? fun a => decide (P a)

theorem first_cases (P : α → Prop) : (first P = none ∧ ∀ a, ¬P a) ∨ ∃ a, first P = some a ∧ P a := by
  cases h : first P with
  | none => exact .inl ⟨rfl, by simpa [first] using h⟩
  | some a => exact .inr ⟨a, rfl, by simpa using List.find?_some h⟩

end

/-! ## The matching -/

variable {n : ℕ} {E : Claim n}

/-- The relation pairs off whole classes: two points with one partner in common have all their partners in common. -/
def PairsClasses (E : Claim n) : Prop := ∀ p p' q q', (p, q) ∈ E → (p', q) ∈ E → (p', q') ∈ E → (p, q') ∈ E

/-- Neither point is matched, and the first could take the partner of the second. -/
def Improves (E : Claim n) (ψ : Perm (Fin n)) (z : Fin n × Fin n) : Prop :=
  (z.1, ψ z.1) ∉ E ∧ (z.2, ψ z.2) ∉ E ∧ (z.1, ψ z.2) ∈ E

/-- Makes such an exchange if it can. -/
def improve (E : Claim n) (ψ : Perm (Fin n)) : Perm (Fin n) := (first (Improves E ψ)).elim ψ fun z => ψ * swap z.1 z.2

/-- The greedy matching. -/
def matching (E : Claim n) : Perm (Fin n) := (improve E)^[n] 1

theorem Improves.card_lt {ψ : Perm (Fin n)} {z : Fin n × Fin n} (h : Improves E ψ z) :
    #{p | (p, (ψ * swap z.1 z.2) p) ∉ E} < #{p | (p, ψ p) ∉ E} := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine card_lt_card ⟨fun p => ?_, fun sub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and, Perm.mul_apply, swap_apply_def]
    grind
  · exact (mem_filter.1 (sub (mem_filter.2 ⟨mem_univ z.1, h₁⟩))).2 (by simpa using h₃)

theorem not_improves_matching (z : Fin n × Fin n) : ¬Improves E (matching E) z := by
  have rests : improve E (matching E) = matching E := by
    refine iterate_rests (fun ψ : Perm (Fin n) => #{p | (p, ψ p) ∉ E}) (fun ψ moves => ?_) (card_finset_fin_le _)
    rcases first_cases (Improves E ψ) with ⟨eq, -⟩ | ⟨z, eq, h⟩
    · simp [improve, eq] at moves
    · simpa only [improve, eq, Option.elim] using h.card_lt
  rcases first_cases (Improves E (matching E)) with ⟨-, none⟩ | ⟨y, eq, h⟩
  · exact none z
  · have lt := h.card_lt
    simp only [improve, eq, Option.elim] at rests
    simp only [rests, lt_irrefl] at lt

/-- If a relation that pairs off classes contains any permutation, then it contains the greedy matching. -/
theorem PairsClasses.matching_mem (hE : PairsClasses E) (m : Perm (Fin n)) (hm : ∀ p, (p, m p) ∈ E) (p : Fin n) :
    (p, matching E p) ∈ E := by
  by_contra unmatched
  -- All the partners of `p` would be taken by the other points of its class, of which there are too few.
  let partners : Finset (Fin n) := {q | (p, q) ∈ E}
  have taken : partners.image ⇑(m * (matching E)⁻¹) ⊆ partners.erase (m p) := by
    refine image_subset_iff.2 fun q hq => ?_
    obtain ⟨p', rfl⟩ := (matching E).surjective q
    have partner : (p, matching E p') ∈ E := (mem_filter.1 hq).2
    have matched : (p', matching E p') ∈ E := by_contra fun h => not_improves_matching (p, p') ⟨unmatched, h, partner⟩
    have ne : p' ≠ p := fun eq => unmatched (eq ▸ matched)
    simpa [partners, ne] using hE _ _ _ _ partner matched (hm p')
  have le := card_le_card taken
  rw [card_image_of_injective _ (Equiv.injective _)] at le
  exact absurd le (not_le.2 (card_erase_lt_of_mem (by simpa [partners] using hm p)))

end SymmetricActions.Solver
