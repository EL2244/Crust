import RigidMatrices.Decomposition.Counting
import RigidMatrices.Universal.Margin
import RigidMatrices.Universal.Size

/-!
# Checking one decomposition

Each step of the chain checks that its counter has a decomposition. It guesses the sparse part and the thin factors,
pads the factors to square matrices, and multiplies them out.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

variable {F : Type} [Field F]

/-- A matrix of rank at most `r` is a product of square matrices, the first of which has only `r` nonzero columns. -/
theorem rank_le_iff_padded {n r : ℕ} {M : Square n F} :
    M.rank ≤ r ↔ ∃ A B : Square n F, (∀ u v : Fin n, r ≤ v → A u v = 0) ∧ A * B = M := by
  rcases le_total n r with le | le
  · exact iff_of_true ((rank_le_width M).trans le) ⟨M, 1, fun _ _ _ => by omega, Matrix.mul_one M⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [rank_le_iff_exists_mul]
  constructor
  · rintro ⟨A, B, rfl⟩
    refine ⟨of fun u => Fin.addCases (A u) 0, of fun t v => Fin.addCases (B · v) 0 t,
      fun u => Fin.addCases (fun t h => absurd t.2 (not_lt.2 h)) (by simp), ?_⟩
    ext u v
    simp [Matrix.mul_apply, Fin.sum_univ_add]
  · rintro ⟨A, B, zero, rfl⟩
    refine ⟨of fun u t => A u (t.castAdd k), of fun t => B (t.castAdd k), ?_⟩
    ext u v
    simp [Matrix.mul_apply, Fin.sum_univ_add, fun t => zero u (Fin.natAdd r t) (by simp)]

/-- Checking a decomposition takes a constant number of gates. -/
theorem hasSize_decomposable [Fintype F] {q : ℕ} (char : (q : F) = 0) {r s : ℕ → ℕ} (hr : Accessible r)
    (hs : Accessible s) :
    HasSize q (fun _ => 0) fun x : Σ ν, BitMatrix ν => Decomposable (r x.1) (s x.1) (zeroOne F x.2) := by
  classical
  have count {n s} (S : Square n F) : Sparse s S ↔
      (∀ u, (∑ v, if S u v ≠ 0 then 1 else 0) ≤ s) ∧ ∀ v, (∑ u, if S u v ≠ 0 then 1 else 0) ≤ s := by
    simp only [← card_filter]
    exact ⟨fun h => ⟨RowSparse.iff_card.1 h.1, RowSparse.iff_card.1 h.2⟩,
      fun h => ⟨RowSparse.iff_card.2 h.1, RowSparse.iff_card.2 h.2⟩⟩
  simp only [Decomposable, rank_le_iff_padded, count]
  exact .guess (by checkable) <| .and (.of_checkable (by checkable)) <|
    .guess (by checkable) <| .guess (by checkable) <|
    .and (.of_checkable (by checkable)) (.product char (by checkable) (by checkable) (by checkable))

/-- At a small linear rank and the sparsity `N ^ (1/33)`, some matrix has no decomposition. -/
theorem eventually_not_decomposable [Fintype F] {c : ℕ} (large : 4 * Fintype.card F ≤ c) :
    ∀ᶠ ν in Filter.atTop, ∃ M : BitMatrix ν, ¬Decomposable (2 ^ ν / c) (2 ^ (ν / 33)) (zeroOne F M) := by
  filter_upwards [eventually_le_margin (n := fun ν => 2 * (ν + Fintype.card F)) (by checkable),
    Filter.eventually_ge_atTop 1] with ν short pos
  refine exists_not_decomposable Nat.lt_two_pow_self.le ?_
  have factors : 2 ^ ν / c * (4 * Fintype.card F) ≤ 2 ^ ν :=
    (Nat.mul_le_mul_left _ large).trans (Nat.div_mul_le_self ..)
  have sparse : 2 ^ (ν / 33) * (2 * (ν + Fintype.card F)) < 2 ^ ν := (Nat.mul_le_mul_left _ short).trans_lt <|
    Nat.pow_add .. ▸ Nat.pow_lt_pow_right (by omega) (by have := ν.sqrt_le_self; unfold margin; omega)
  linarith

end RigidMatrices
