import TwoRelators.Higman.Tests

/-!
# From tests to relations

Let `S` be a testable set that contains `1`. For `γ ∈ S`, the letter `k` commutes with `t⁻¹ t^γ = (γ^t)⁻¹ γ`. This
multiplies out to `γ = γ^t (γ^(tk))⁻¹ γ^k`, as in Section 2.2 of the paper, which is a relation between four conjugate
copies of `Γ`. The relations between these copies are imposable, and so are their images when three of the copies are sent
to `1`. That leaves `γ = 1`. It leaves nothing more, because the tests hold in a wreath product in which the first copy
has a coordinate to itself.
-/

namespace TwoRelators.Higman

open Function Subgroup Monoid Monoid.Coprod

variable {Γ P : Type} [Group Γ] [Group P]

/-- A homomorphism together with its conjugate by `s`. -/
def twoCopies (φ : Γ →* P) (s : P) : Γ ∗ Γ →* P := Coprod.lift φ ((conjHom s).comp φ)

/-- The copies `Γ`, `Γ^t`, `Γ^k` and `Γ^(tk)`. -/
def fourCopies : (Γ ∗ Γ) ∗ (Γ ∗ Γ) →* WithLetters Γ := twoCopies (twoCopies inl t) k

/-- Sends all copies but the first to `1`. -/
def firstCopy : (Γ ∗ Γ) ∗ (Γ ∗ Γ) →* Γ := Coprod.lift (Coprod.lift (.id Γ) 1) 1

/-- Each member of `S` is what is left of some relation between the four copies. -/
theorem exists_relation_of_copies {S : Set Γ} (one : 1 ∈ S) {γ : Γ} (hγ : γ ∈ S) :
    ∃ x, fourCopies x ∈ tests S ∧ firstCopy x = γ := by
  refine ⟨(inr ((inr γ)⁻¹ * inl γ))⁻¹ * inl ((inr γ)⁻¹ * inl γ), ?_, by simp [firstCopy]⟩
  let π := QuotientGroup.mk' (tests S)
  have commute (γ) (hγ : γ ∈ S) : Commute (π (t ^ᶜ inl γ)) (π k) :=
    comm_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (test_mem hγ))
  have : comm ((t ^ᶜ inl 1)⁻¹ * t ^ᶜ inl γ) k ∈ tests S :=
    (QuotientGroup.eq_one_iff _).1 (comm_eq_one.2 ((commute 1 one).inv_left.mul_left (commute γ hγ)))
  simpa [fourCopies, twoCopies, comm, conj, mul_assoc] using inv_mem this

/-- What is left of a relation between the four copies is a consequence of `S`. -/
theorem firstCopy_mem {S : Set Γ} {x} (hx : fourCopies x ∈ tests S) : firstCopy x ∈ normalClosure S := by
  let π := QuotientGroup.mk' (normalClosure S)
  have hπ (γ) : π γ = 1 ↔ γ ∈ normalClosure S := QuotientGroup.eq_one_iff γ
  clear_value π
  let μ : WithLetters Γ →* WreathProduct (Γ ⧸ normalClosure S) (Multiplicative ℤ) (Multiplicative ℤ) :=
    assign (SemidirectProduct.inl.comp ((MonoidHom.mulSingle _ 1).comp π)) (.inr (.ofAdd 1)) (.inr (.ofAdd 1))
  have model : tests S ≤ μ.ker := tests_le fun γ hγ => by
    simp [μ, test, (hπ γ).2 (subset_normalClosure hγ), comm_eq_one]
  have coordinate (x) : (μ (fourCopies x)).right = 1 ∧ (μ (fourCopies x)).left 1 = π (firstCopy x) := by
    induction x using Coprod.induction_on with
    | mul x y hx hy => simp [hx, hy]
    | inl x | inr x =>
      induction x using Coprod.induction_on with
      | mul x y hx hy => simp [hx, hy]
      | inl γ | inr γ => simp [μ, fourCopies, twoCopies, firstCopy, ↓conjHom_apply, ← ofAdd_add]
  rw [← hπ, ← (coordinate x).2, MonoidHom.mem_ker.1 (model hx)]
  rfl

/-- **The members of a testable set can be imposed as relators.** -/
theorem Testable.imposable [Group.IsFinitelyPresented Γ] {S : Set Γ} (h : Testable S) (one : 1 ∈ S) :
    Imposable (normalClosure S) := by
  have : normalClosure (firstCopy '' ((tests S).comap fourCopies : Set ((Γ ∗ Γ) ∗ (Γ ∗ Γ)))) = normalClosure S :=
    le_antisymm (normalClosure_le_normal (Set.image_subset_iff.2 fun _ => firstCopy_mem))
      (normalClosure_mono fun _ => exists_relation_of_copies one)
  exact this ▸ (Imposable.comap h fourCopies).map firstCopy

end TwoRelators.Higman
