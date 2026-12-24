import Shared.Complexity.Bits.Basic
import Shared.Probability.Basic
import Shared.Probability.RandomLinear
import Shared.Probability.Triangular

/-!
# Random parities

Both ciphers are attacked through random parities of ciphertexts. If a uniform bit chooses between two different
ciphertexts, then half of all parities depend on that bit. So almost every parity of many such ciphertexts is a uniform
bit.
-/

namespace RandomWiring
open Complexity

/-- Maps that preserve uniformity can be composed. -/
theorem law_trans {A B C : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {f : A → B} {g : B → C} {ν : Law C}
    (first : law f = unif B) (second : law g = ν) : (law fun x => g (f x)) = ν :=
  (law_comp first g).trans second

/-- Nonzero parities of disjoint sets of uniform bits are independent and uniform. -/
theorem law_disjoint_parities {P A B : Type} [Finite P] [Finite A] [Fintype B] {point : A × B → P}
    (distinct : Function.Injective point) {parity : A → B → F2} (nonzero : ∀ s, parity s ≠ 0) :
    (law fun (ψ : P → F2) s => parity s ⬝ᵥ fun t => ψ (point (s, t))) = unif (A → F2) := by
  have separate := law_trans (law_restrict (Ω := F2) distinct) (law_bijective (Equiv.curry A B F2).bijective)
  have each (s : A) := law_dotProduct (nonzero s)
  exact (law_trans separate (law_pi_unif each :) :)

/-- Independent random parities of nonzero strings rarely all vanish. -/
theorem pr_parities_eq_zero {R I : Type} [Fintype R] [Fintype I] {v : R → I → F2} (nonzero : ∀ l, v l ≠ 0) :
    ((unif (R → I → F2)).pr fun u => (fun l => u l ⬝ᵥ v l) = 0) = 1 / 2 ^ Fintype.card R := by
  classical
  have each (l : R) := law_dotProduct_left (nonzero l)
  exact (pr_unif_comp (law_pi_unif each) (· = 0)).trans (by simp [pr_unif_eq])

/-- Let each entry of a table be a random parity of several strings, each of which is one of two different strings, as a
fresh uniform bit decides. For most parities the table is uniform. -/
theorem pr_parities_not_uniform {P R X : Type} [Fintype P] [Fintype R] [Bits X] [Faithful X] (y : P → R → F2 → X)
    (differ : ∀ p l, y p l 0 ≠ y p l 1) :
    ((unif (R → Idx X → F2)).pr fun u =>
      (law fun (β : P → R → F2) p => ∑ l, u l ⬝ᵥ bits (y p l (β p l))) ≠ unif _) ≤
      Fintype.card P * (1 / 2 ^ Fintype.card R) := by
  have nonzero (p l) : bits (y p l 0) + bits (y p l 1) ≠ 0 := fun zero =>
    differ p l (Faithful.inj (LinearBits.add_eq_zero.1 zero))
  refine le_trans (Law.pr_mono _ fun u biased => ?_)
    (Law.pr_exists_le_card_mul_const _ fun p => (pr_parities_eq_zero (nonzero p)).le)
  by_contra notices
  refine biased (law_pi_unif (X := fun p (β : R → F2) => ∑ l, u l ⬝ᵥ bits (y p l (β l))) fun p => ?_)
  refine (law_congr fun β => ?_).trans
    (law_trans (law_dotProduct (not_exists.1 notices p)) (law_add_left (∑ l, u l ⬝ᵥ bits (y p l 0))))
  refine (Finset.sum_congr rfl fun l _ => ?_).trans Finset.sum_add_distrib
  simpa only [dotProduct_add] using F2.apply_eq (fun b => u l ⬝ᵥ bits (y p l b)) (β l)

end RandomWiring
