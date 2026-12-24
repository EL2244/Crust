import RigidMatrices.Claims.Choice
import RigidMatrices.Claims.Search
import RigidMatrices.Claims.Statement

/-!
# From many equations to a few claims

This is the algebra of a round: the paper's first two steps, over a field of constant size. The verifier can add
decomposed matrices, and can multiply them up to an error of low rank. It can afford only a few *claims*, each of which
says that the entries of some matrices lie in a code. We show that a fixed number of claims checks any number of
equations. Each equation reduces to some claims (`reduces_product`), and any list of claims reduces to a short one
(`Reduces.bounded`).

In order of reading:

* `Program`, `Statement`: what the verifier can do cheaply, what a claim is, and what is proved here.
* `Jets`, `Matrices`, `Setting`: a matrix over the large field is stored as a matrix of functions on the curve.
* `Runs`, `Reduces`: reductions to lists of claims. (`Terms`, `Compile` and `Batching` turn them into programs.)
* `Precision`, `Membership`: shortening and the Frobenius map. A long batch of short claims costs a few claims.
* `Values`, `Blocks`: computing over the large field, up to low rank, and running the tests of `RankCode`.
* `Products`: a product equation reduces to claims, by the product test.
* `Fewer`: any number of claims reduces to a fixed number, by the membership test and the norm test.
* `Existence`, `Choice`: the precomputed tables exist.
* `CheckLaws`, `Search`: the oracle can find them.
-/

noncomputable section

namespace RigidMatrices

open Claims

/-- **Any number of sums, products and membership equations reduce to a fixed number of claims.** -/
theorem few_claims {K : Type} [Field K] [Fintype K] (curves : HasCurves K) : Nonempty (FewClaims K) := by
  obtain ⟨κ, digits, contracts, c, C, tables⟩ := exists_constants curves (digits := 33) (by omega)
  rw [Constants.HasTables, digits] at tables
  exact ⟨{
    φ := κ.format, Valid := Valid κ C, c, claims := κ.claims
    exists_valid := tables
    valid_inNP := fun _ _ _ => by checkable [valid_inNP]
    lifts := Valid.lifts
    sum := ⟨_, _, batching_sum contracts, fun _ _ _ _ => by checkable⟩
    product := ⟨_, _, batching_product contracts, fun _ _ _ _ => by checkable [helpedProduct_inNP]⟩
    member := fun code => ⟨_, _, batching_member contracts code, fun _ _ _ _ => by checkable⟩ }⟩

end RigidMatrices
