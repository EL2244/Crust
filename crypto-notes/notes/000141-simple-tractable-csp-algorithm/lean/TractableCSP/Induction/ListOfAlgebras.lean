import TractableCSP.TaylorAlgebras.Quotients

/-!
# The list of algebras (Section 5.3)

The induction runs through the algebras on at most d elements in order of size. We need not choose an order among those of
the same size. The *height* of some domains counts the operation tables that are smaller than one of them or describe a
quotient of one. It drops when all copies of a largest domain are replaced by proper subalgebras.
-/

noncomputable section
namespace TractableCSP
open Function

variable {ℓ d : ℕ}

section
variable {A B : Type} [Alg ℓ A] [Alg ℓ B] [Finite A]

/-- An operation table on the elements 0, …, n, for some n < d. -/
abbrev OperationTable (ℓ d : ℕ) := Σ n : Fin d, (Fin ℓ → Fin (n + 1)) → Fin (n + 1)

/-- The tables that are smaller than A or describe a quotient of it. -/
def tablesUpTo (d : ℕ) (A : Type) [Alg ℓ A] : Set (OperationTable ℓ d) :=
  {E | E.1 + 1 < Nat.card A ∨ ∃ π : A → Fin (E.1 + 1), Surjective π ∧ ∀ x, π (w x) = E.2 fun i => π (x i)}

/-- B does not come after A in the list: it is smaller, or is a quotient of A. -/
def NoLater (B A : Type) [Alg ℓ B] [Alg ℓ A] : Prop := Nat.card B < Nat.card A ∨ HasQuotient A B

theorem NoLater.card_le (h : NoLater B A) : Nat.card B ≤ Nat.card A := h.elim le_of_lt HasQuotient.card_le

theorem NoLater.tablesUpTo [Finite B] (h : NoLater B A) : tablesUpTo d B ⊆ tablesUpTo d A := by
  rintro E (smaller | ⟨π, onto, hom⟩)
  · exact .inl (smaller.trans_le h.card_le)
  obtain smaller | ⟨ρ, hom', onto'⟩ := h
  · exact .inl (lt_of_le_of_lt (by simpa using Nat.card_le_card_of_surjective π onto) smaller)
  · exact .inr ⟨π ∘ ρ, onto.comp onto', fun x => by simp [hom' x, hom]⟩

theorem Subalg.card_lt {C : Subalg A} (proper : C ≠ ⊤) : Nat.card C < Nat.card A :=
  let ⟨_, _, outside⟩ := SetLike.exists_of_lt proper.lt_top
  Finite.card_subtype_lt outside

theorem Subalg.noLater (C : Subalg A) : NoLater C A := by
  obtain rfl | proper := eq_or_ne C ⊤
  · exact .inr ⟨fun a => ⟨a, trivial⟩, fun _ => rfl, fun a => ⟨a, rfl⟩⟩
  · exact .inl (Subalg.card_lt proper)

end

variable {V V' : Type} {A : V → Type} [∀ v, Alg ℓ (A v)]

/-- How far the domains A v reach into the list. -/
def height (d : ℕ) (A : V → Type) [∀ v, Alg ℓ (A v)] : ℕ := {E | ∃ v, E ∈ tablesUpTo d (A v)}.ncard

/-- The bound of Remark 5.3 on the paper's M, the length of the list. -/
def listLength (d ℓ : ℕ) : ℕ := 2 ^ d * d ^ d ^ ℓ

theorem height_lt_listLength (positive : 0 < d) : height d A < listLength d ℓ :=
  calc height d A ≤ Nat.card (OperationTable ℓ d) := Set.ncard_le_card _
    _ = ∑ n : Fin d, (n.1 + 1) ^ (n.1 + 1) ^ ℓ := by simp
    _ ≤ ∑ _ : Fin d, d ^ d ^ ℓ := Finset.sum_le_sum fun n _ =>
      (Nat.pow_le_pow_left n.2 _).trans (Nat.pow_le_pow_right positive (Nat.pow_le_pow_left n.2 _))
    _ = d * d ^ d ^ ℓ := by simp
    _ < 2 ^ d * d ^ d ^ ℓ := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos positive)

variable [∀ v, Finite (A v)]

theorem height_le {B : V → Type} [∀ v, Alg ℓ (B v)] [∀ v, Finite (B v)] (h : ∀ v, NoLater (B v) (A v)) :
    height d B ≤ height d A :=
  Set.ncard_le_ncard fun _ ⟨v, mem⟩ => ⟨v, (h v).tablesUpTo mem⟩

/-- Subalgebras of the domains have a smaller height if none of them is a copy of the largest domain. -/
theorem height_lt {top : V} [Nonempty (A top)] (largest : ∀ v, Nat.card (A v) ≤ Nat.card (A top))
    (small : Nat.card (A top) ≤ d) (σ : V' → V) (C : ∀ u, Subalg (A (σ u)))
    (proper : ∀ u, HasQuotient (A (σ u)) (A top) → C u ≠ ⊤) : height d (fun u => C u) < height d A := by
  obtain ⟨n, size⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := A top))
  let e : A top ≃ Fin (n + 1) := Finite.equivFinOfCardEq size
  -- The table of the largest domain is counted for the domains, but not for the subalgebras.
  let E : OperationTable ℓ d := ⟨⟨n, by omega⟩, fun x => e (w fun i => e.symm (x i))⟩
  have counted : E ∈ tablesUpTo d (A top) := .inr ⟨e, e.surjective, by simp [E]⟩
  refine Set.ncard_lt_ncard ⟨fun _ ⟨u, mem⟩ => ⟨σ u, (C u).noLater.tablesUpTo mem⟩, fun sub => ?_⟩
  obtain ⟨u, (smaller : n + 1 < Nat.card (C u)) | ⟨π, onto, hom⟩⟩ := sub ⟨top, counted⟩
  · have := (C u).noLater.card_le.trans (largest _)
    omega
  · have copy : HasQuotient (C u) (A top) := ⟨e.symm ∘ π, fun x => by simp [hom x, E], e.symm.surjective.comp onto⟩
    have not_smaller := not_lt.2 ((largest (σ u)).trans copy.card_le)
    exact not_smaller (Subalg.card_lt (proper u (((C u).noLater.resolve_left not_smaller).trans copy)))

end TractableCSP
