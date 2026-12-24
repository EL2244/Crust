import RigidMatrices.AlmostLinear.Applicable

/-!
# Trace queries

The pairing of `F₁ F₂` with `F₃ F₄` is the trace of a product of four described matrices. It expands into one term with
four sparse factors, and four terms that can be rotated so as to end in a thin factor. In the first we multiply the
factors in pairs and match up the two lists. In the others, working from right to left keeps every result thin.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

/-- A product of two decompositions, paired with any matrix `X`. -/
theorem pairing_expand {n r : Type} [Fintype n] [Fintype r] (S S' X : Matrix n n ℕ) (A B A' B' : Matrix n r ℕ) :
    pairing ((S + A * Bᵀ) * (S' + A' * B'ᵀ)) X =
      pairing (S * S') X + (pairing A (X * (S' + A' * B'ᵀ)ᵀ * B) + pairing A' (Sᵀ * X * B')) := by
  have split : (S + A * Bᵀ) * (S' + A' * B'ᵀ) = S * S' + (A * ((S' + A' * B'ᵀ)ᵀ * B)ᵀ + S * A' * B'ᵀ) := by
    rw [transpose_mul, transpose_transpose]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have rotate (U V : Matrix n r ℕ) : ((U * Vᵀ)ᵀ * X).trace = (Uᵀ * X * V).trace := by
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm]
  rw [split]
  generalize S' + A' * B'ᵀ = F'
  simp only [pairing_eq_trace, transpose_add, Matrix.add_mul, trace_add, rotate]
  simp only [transpose_mul, Matrix.mul_assoc]

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Context Γ] {a : Γ → ℕ}

variable (p a) in
/-- The values of a batch of numbers are verifiable modulo `p ^ a`. -/
def Answerable (f : ∀ γ : Γ, Batch (logOrder γ) → ℕ) : Prop :=
  Verifiable p fun z : Σ γ, Batch (logOrder γ) → Fin (p ^ a γ) => ∀ x, (z.2 x).val = f z.1 x % p ^ a z.1

variable {f g : ∀ γ : Γ, Batch (logOrder γ) → ℕ} {X : ∀ γ : Γ, Batch (logOrder γ) → Square (2 ^ logOrder γ) ℕ}
  {F₁ F₂ F₃ F₄ : ∀ γ : Γ, Batch (logOrder γ) → Description p (logOrder γ)} (ha : Accessible a) (few : Polylog a)
include ha few

namespace Answerable

theorem add (h : Answerable p a f) (h' : Answerable p a g) : Answerable p a fun γ x => f γ x + g γ x := by
  refine .by_way_of
    (fun z (y : Batch (logOrder z.1) → Fin (p ^ a z.1) × Fin (p ^ a z.1)) =>
      (∀ x, (y x).1.val = f z.1 x % p ^ a z.1) ∧ ∀ x, (y x).2.val = g z.1 x % p ^ a z.1)
    (fun z y => ∀ x, (z.2 x).val = ((y x).1.val + (y x).2) % p ^ a z.1)
    (.and (.comp h fun z => ⟨z.1.1, fun x => (z.2 x).1⟩) (.comp h' fun z => ⟨z.1.1, fun x => (z.2 x).2⟩))
    (.of_checkable (by checkable [parameters_on Γ]))
    (fun z => ⟨fun x => (.ofNat _ (f z.1 x), .ofNat _ (g z.1 x)), fun _ => rfl, fun _ => rfl⟩)
    fun z y ⟨first, second⟩ => ?_
  simp only [first, second, ← Nat.add_mod]

/-- A trace that ends in a thin factor. -/
theorem thin (h : Applicable p a X) {A B : ∀ γ : Γ, Batch (logOrder γ) → Thin (logOrder γ) ℕ}
    (hA : Accessible A := by checkable) (hB : Accessible B := by checkable) :
    Answerable p a fun γ x => pairing (A γ x) (X γ x * B γ x) := by
  refine .by_way_of
    (fun z (V : Thins (logOrder z.1) (p ^ a z.1)) =>
      ∀ x, Agrees (V x) (X z.1 x * naturals (reduced (p ^ a z.1) (B z.1 x))))
    (fun z V => ∀ x, (z.2 x).val = pairing (A z.1 x) (naturals (V x)) % p ^ a z.1)
    (.comp h fun z => ⟨z.1.1, fun x => reduced _ (B z.1.1 x), z.2⟩) (.of_checkable (by checkable [parameters_on Γ]))
    (fun _ => ⟨_, fun _ => agrees_reduced _⟩) fun z V product => forall_congr' fun x => Eq.congr_right ?_
  simp only [← ZMod.natCast_eq_natCast_iff', cast_pairing, (product x).eq, residues_mul, residues_reduced]

/-- A trace of four sparse matrices. -/
theorem sparse (h₁ : Accessible F₁) (h₂ : Accessible F₂) (h₃ : Accessible F₃) (h₄ : Accessible F₄) :
    Answerable p a fun γ x =>
      pairing ((F₁ γ x).sparse.value * (F₂ γ x).sparse.value) ((F₃ γ x).sparse.value * (F₄ γ x).sparse.value) := by
  have terms {ν} (S S' : Listing p ν (2 ^ ν)) : S.value * S'.value = (Terms.product S false S').value :=
    (Terms.value_product S false S').symm
  simp only [terms]
  exact .of_checkable (by checkable [Terms.checkable_pairing, parameters_on Γ])

/-- Against an applicable matrix, only the sparse parts of a product of two descriptions need further work. -/
theorem of_sparse_parts (h₁ : Accessible F₁) (h₂ : Accessible F₂) (hX : Applicable p a X)
    (h : Answerable p a fun γ x => pairing ((F₁ γ x).sparse.value * (F₂ γ x).sparse.value) (X γ x)) :
    Answerable p a fun γ x => pairing (X γ x) ((F₁ γ x).value * (F₂ γ x).value) := by
  have first := hX.mul ha few (.described_transpose ha few h₂)
  have second := (Applicable.sparse (S := fun γ x => (F₁ γ x).sparse) ha few true).mul ha few hX
  simp only [pairing_comm (X _ _), Description.value, pairing_expand]
  exact add ha few h (add ha few (thin ha few first) (thin ha few second))

end Answerable

/-- **Trace queries.** A batch of `K` queries is answered with polylog(N) gates. -/
theorem trace_queries (h₁ : Accessible F₁ := by checkable) (h₂ : Accessible F₂ := by checkable)
    (h₃ : Accessible F₃ := by checkable) (h₄ : Accessible F₄ := by checkable) :
    Answerable p a fun γ x => pairing ((F₁ γ x).value * (F₂ γ x).value) ((F₃ γ x).value * (F₄ γ x).value) := by
  have whole : Applicable p a fun γ x => (F₁ γ x).value * (F₂ γ x).value :=
    .mul ha few (.described ha few h₁) (.described ha few h₂)
  have sparse : Applicable p a fun γ x => (F₃ γ x).sparse.value * (F₄ γ x).sparse.value :=
    .mul ha few (.sparse (S := fun γ x => (F₃ γ x).sparse) ha few false)
      (.sparse (S := fun γ x => (F₄ γ x).sparse) ha few false)
  exact .of_sparse_parts ha few h₃ h₄ whole (.of_sparse_parts ha few h₁ h₂ sparse (.sparse ha few h₁ h₂ h₃ h₄))

end RigidMatrices.AlmostLinear
