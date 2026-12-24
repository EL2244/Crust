import RigidMatrices.AlmostLinear.Dictionary
import RigidMatrices.AlmostLinear.Products

/-!
# Multiplying thin matrices by described ones

A batch of square matrices is *applicable* if its products with any batch of thin matrices are verifiable. This holds
for matrices of low rank, by two products in bulk, and it is preserved by sums and products.

The difficulty is the cross term, a sparse matrix `S` times a thin matrix `U`. It costs too much to compute from the
list, and a gate cannot be shared because `S` changes within the batch. So the prover supplies a dictionary `U = D W`,
and the verifier computes `(S D) W`.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

/-- A batch of thin matrices modulo `P`. -/
abbrev Thins (ν P : ℕ) : Type := Batch ν → Thin ν (Fin P)

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Context Γ] {a : Γ → ℕ}
  {S : ∀ γ : Γ, Batch (logOrder γ) → Listing p (logOrder γ) (2 ^ logOrder γ)} {V : ∀ γ, Thins (logOrder γ) (p ^ a γ)}

/-! ## A sparse matrix times a dictionary -/

/-- `S (D W) = (S D) W` takes a product of sparse matrices and a thin product. -/
theorem verifiable_sparse_mul_level {transposed : Bool} {L : ∀ γ : Γ, Batch (logOrder γ) → Level p (logOrder γ)}
    (hS : Accessible S := by checkable) (hL : Accessible L := by checkable) (hV : Accessible V := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    Verifiable p fun γ => ∀ x, Agrees (V γ x) ((S γ x).oriented transposed * (L γ x).value) := by
  refine .by_way_of
    (fun γ (E : Thins (logOrder γ) (p ^ a γ)) =>
      ∀ x, Agrees (E x) (Terms.product (S γ x) transposed (L γ x).sparse).value)
    (fun γ E => ∀ x, Agrees (V γ x) (naturals (E x) * naturals (L γ x).words))
    (.of_checkable (by checkable [Terms.checkable_agrees, parameters_on Γ])) verifiable_thin_products
    (fun _ => ⟨_, fun _ => agrees_reduced _⟩) fun γ E sparse => ?_
  simp only [agrees_iff, residues_mul, (sparse _).eq, Terms.value_product, Level.value, Matrix.mul_assoc]

/-- The verifier adds up these products, over all digits and all levels. -/
theorem verifiable_sparse_mul_total {transposed : Bool}
    {d : ∀ γ : Γ, Batch (logOrder γ) → ℕ → Dictionary p (logOrder γ)}
    (hS : Accessible S := by checkable) (hd : Accessible d := by checkable) (hV : Accessible V := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) :
    Verifiable p fun γ => ∀ x, Agrees (V γ x) ((S γ x).oriented transposed * Dictionary.total (a γ) (d γ x)) := by
  refine .by_way_of
    (fun γ (Z : Fin (a γ) → Fin (logOrder γ + 1) → Thins (logOrder γ) (p ^ a γ)) =>
      ∀ i t x, Agrees (Z i t x) ((S γ x).oriented transposed * (d γ x i t).value))
    (fun γ Z => ∀ x, Agrees (V γ x) (∑ i : Fin (a γ), p ^ i.val • ∑ t, naturals (Z i t x)))
    (.all (.all verifiable_sparse_mul_level)) (.of_checkable (by checkable [parameters_on Γ]))
    (fun _ => ⟨_, fun _ _ _ => agrees_reduced _⟩) fun γ Z parts => ?_
  simp only [agrees_iff, Dictionary.total, expansion, Dictionary.value, sum_range, residues_sum, residues_smul,
    residues_mul, (parts _ _ _).eq, Matrix.mul_sum, Matrix.mul_smul]

/-! ## Applicable matrices -/

variable (p a) in
/-- The products of the matrices `M` with any batch of thin matrices are verifiable modulo `p ^ a`. -/
def Applicable (M : ∀ γ : Γ, Batch (logOrder γ) → Square (2 ^ logOrder γ) ℕ) : Prop :=
  Verifiable p fun z : Σ γ, Thins (logOrder γ) (p ^ a γ) × Thins (logOrder γ) (p ^ a γ) =>
    ∀ x, Agrees (z.2.2 x) (M z.1 x * naturals (z.2.1 x))

namespace Applicable

variable {M M' : ∀ γ : Γ, Batch (logOrder γ) → Square (2 ^ logOrder γ) ℕ}
  {F : ∀ γ : Γ, Batch (logOrder γ) → Description p (logOrder γ)} (ha : Accessible a) (few : Polylog a)
include ha few

/-- **The cross terms.** The prover gives a dictionary, and shows that it yields both `U` and the product. -/
theorem sparse (transposed : Bool) (hS : Accessible S := by checkable) :
    Applicable p a fun γ x => (S γ x).oriented transposed := by
  have finds : OrAborts (Hard p) fun z : Σ γ, Thins (logOrder γ) (p ^ a γ) × Thins (logOrder γ) (p ^ a γ) =>
      ∀ x, ∃ d : ℕ → Dictionary p (logOrder z.1), Agrees (z.2.1 x) (Dictionary.total (a z.1) d) :=
    .forall (finds_dictionaries (Γ := Σ z : Σ γ, Thins _ (p ^ a γ) × Thins _ (p ^ a γ), Batch (logOrder z.1)) _)
  refine .of_stronger (fun z => ∃ d : Batch (logOrder z.1) → ℕ → Dictionary p (logOrder z.1),
      (∀ x, Agrees (z.2.1 x) ((Listing.identity p (logOrder z.1)).oriented false * Dictionary.total (a z.1) (d x))) ∧
      ∀ x, Agrees (z.2.2 x) ((S z.1 x).oriented transposed * Dictionary.total (a z.1) (d x)))
    (.guess (.and verifiable_sparse_mul_total verifiable_sparse_mul_total)) ?_ (finds.mono ?_) <;>
    simp only [show ∀ ν, (Listing.identity p ν).oriented false = 1 from fun _ => Listing.value_identity,
      Matrix.one_mul, agrees_iff, residues_mul]
  · intro z ⟨d, factor, product⟩ x
    rw [product, factor]
  · intro z finds product
    choose d factor using finds
    exact ⟨d, factor, fun x => by rw [product, factor]⟩

/-- `(A Bᵀ) U = A (Bᵀ U)` takes one product of each format. -/
theorem lowRank {A B : ∀ γ : Γ, Batch (logOrder γ) → Thin (logOrder γ) ℕ} (hA : Accessible A := by checkable)
    (hB : Accessible B := by checkable) : Applicable p a fun γ x => A γ x * (B γ x)ᵀ := by
  refine .by_way_of
    (fun z (W : Batch (logOrder z.1) → Square (2 ^ logRank (logOrder z.1)) (Fin (p ^ a z.1))) =>
      ∀ x, Agrees (W x) ((B z.1 x)ᵀ * naturals (z.2.1 x)))
    (fun z W => ∀ x, Agrees (z.2.2 x) (A z.1 x * naturals (W x)))
    verifiable_small_products verifiable_thin_products (fun _ => ⟨_, fun _ => agrees_reduced _⟩) fun z W first => ?_
  simp only [agrees_iff, residues_mul, (first _).eq, Matrix.mul_assoc]

theorem mul (h : Applicable p a M) (h' : Applicable p a M') : Applicable p a fun γ x => M γ x * M' γ x := by
  refine .by_way_of
    (fun z (W : Thins (logOrder z.1) (p ^ a z.1)) => ∀ x, Agrees (W x) (M' z.1 x * naturals (z.2.1 x)))
    (fun z W => ∀ x, Agrees (z.2.2 x) (M z.1 x * naturals (W x)))
    (.comp h' fun z => ⟨z.1.1, z.1.2.1, z.2⟩) (.comp h fun z => ⟨z.1.1, z.2, z.1.2.2⟩)
    (fun _ => ⟨_, fun _ => agrees_reduced _⟩) fun z W first => ?_
  simp only [agrees_iff, residues_mul, (first _).eq, Matrix.mul_assoc]

theorem add (h : Applicable p a M) (h' : Applicable p a M') : Applicable p a fun γ x => M γ x + M' γ x := by
  refine .by_way_of
    (fun z (W : Thins (logOrder z.1) (p ^ a z.1) × Thins (logOrder z.1) (p ^ a z.1)) =>
      (∀ x, Agrees (W.1 x) (M z.1 x * naturals (z.2.1 x))) ∧ ∀ x, Agrees (W.2 x) (M' z.1 x * naturals (z.2.1 x)))
    (fun z W => ∀ x, Agrees (z.2.2 x) (naturals (W.1 x) + naturals (W.2 x)))
    (.and (.comp h fun z => ⟨z.1.1, z.1.2.1, z.2.1⟩) (.comp h' fun z => ⟨z.1.1, z.1.2.1, z.2.2⟩))
    (.of_checkable (by checkable [parameters_on Γ]))
    (fun _ => ⟨(_, _), fun _ => agrees_reduced _, fun _ => agrees_reduced _⟩) fun z W ⟨first, second⟩ => ?_
  simp only [agrees_iff, residues_add, (first _).eq, (second _).eq, Matrix.add_mul]

/-- So described matrices are applicable. -/
theorem described (hF : Accessible F) : Applicable p a fun γ x => (F γ x).value :=
  add ha few (sparse (S := fun γ x => (F γ x).sparse) ha few false) (lowRank ha few)

theorem described_transpose (hF : Accessible F) : Applicable p a fun γ x => (F γ x).valueᵀ := by
  simp only [Description.value, transpose_add, transpose_mul, transpose_transpose]
  exact add ha few (sparse (S := fun γ x => (F γ x).sparse) ha few true) (lowRank ha few)

end Applicable

end RigidMatrices.AlmostLinear
