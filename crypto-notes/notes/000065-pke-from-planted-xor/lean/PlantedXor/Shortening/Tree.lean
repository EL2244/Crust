import PlantedXor.Shortening.Iterated

/-!
# Multiplying along a tree (Lemma 13.3)

A multiplication squares the length of the coefficient vector, and shortening undoes this growth, as relinearization does in
homomorphic encryption. All the nodes on one level of a binary tree use the same spare digits. So the number of digits that
have to be lent grows only with the logarithm of the number of factors.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter
open scoped Kronecker

variable {D : ℕ} {α : Type} [Setting D α] {P S J X : α → Type} [∀ a, Coded (P a)] [∀ a, Coded (S a)] [∀ a, Coded (J a)]
  [∀ a, Fintype (J a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] {m σ w g e : ℕ}

/-- A product of `2 ^ η` decomposable families is decomposable, with the same length and the same relative error, once it is
lent `σ` spare digits for each level of the tree. -/
theorem product_along_tree {T : Type} {F : T → ∀ a, P a → S a → J a → Matrix (X a) (X a) F2}
    (factors : ∀ i, Decomposable (F i) w e) (hJ : Listed code J) (hX : Sized X m) (long : shorteningCost D * (g + 1) ≤ w)
    (spare : 8 * D * (w + w + 1 + w) ≤ σ) (error : m ≤ e + g) (admissible : 4 * w + 3 ≤ longest α) (η : ℕ)
    (l : List T) (length : l.length = 2 ^ η) :
    Decomposable (fun a p s j => (l.map fun i => F i a p s j).prod ⊗ₖ (1 : Square (q a ^ (σ * η)))) w (e + σ * η) := by
  induction η generalizing l with
  | zero =>
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.1 length
    exact ((factors i).add_spare hJ hX.listed hX.listed (.digits (σ * 0)) le_rfl).congr
      (.of_forall fun _ _ _ _ => by rw [List.map_singleton, List.prod_singleton])
  | succ η ih =>
    have left := ih (l.take (2 ^ η)) (by rw [List.length_take]; omega)
    have right := ih (l.drop (2 ^ η)) (by rw [List.length_drop]; omega)
    have side := hX.prod (.digits (σ * η))
    have product : Decomposable (fun a p s j => (l.map fun i => F i a p s j).prod ⊗ₖ (1 : Square (q a ^ (σ * η))))
        (w + w) (e + σ * η) :=
      (left.mul right hJ side.listed side.listed).congr <| .of_forall fun _ _ _ _ => by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← List.prod_append, ← List.map_append, List.take_append_drop]
    have shortened := product.shorten hJ side side (.digits σ) long spare (by omega) (by omega)
    rw [add_assoc] at shortened
    exact shortened.merge_spare hJ hX.listed hX.listed (.digits (σ * (η + 1)))

end PlantedXor
