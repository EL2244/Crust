import ThreeXors.Background.Translation.SumsProgramsAndCircuits

/-! # Sums, affine forms and branching programs of the working definitions

The working statement of the general construction (Theorem 29.11) has its own sums, products, affine forms and branching
programs. This file rewrites them as Mathlib's sums and products over F₂. The formal proof of the main theorem does not
pass through it. -/

open scoped Classical

noncomputable section
namespace ThreeXors.Split
open ThreeXors ThreeXors.Bridge Filter Pke Pke.Keys

/-- The sum of the working definitions is Mathlib's. -/
theorem sum_eq : ∀ (N : Nat) (g : Fin N → F2), @Eq F2 (ThreeXors.sum N g) (∑ j, g j)
  | 0, g => by rw [Fin.sum_univ_zero]; exact Fin.foldl_zero ..
  | N + 1, g => by rw [Fin.sum_univ_castSucc, ← sum_eq N]; exact Fin.foldl_succ_last ..

/-- So is the product. -/
theorem prod_eq : ∀ (N : Nat) (g : Fin N → F2), @Eq F2 (ThreeXors.prod N g) (∏ j, g j)
  | 0, g => by rw [Fin.prod_univ_zero]; exact Fin.foldl_zero ..
  | N + 1, g => by rw [Fin.prod_univ_castSucc, ← prod_eq N]; exact Fin.foldl_succ_last ..

/-- The affine form with the coefficients c, the last of which is the constant term, as a function with values in
`F2`. -/
def aff {m : Nat} (c : V (m + 1)) (x : V m) : F2 := affine c x

/-- The affine form, written out as a sum. -/
theorem aff_eq {m : Nat} (c : V (m + 1)) (x : V m) : aff c x = ∑ j : Fin m, c j.castSucc * x j + c (Fin.last m) := by
  refine (sum_eq _ fun j => c j * snc x j).trans ?_
  rw [Fin.sum_univ_castSucc]
  simp only [snc_cast, snc_last, mul_one]

/-- The value at x of the node u of a branching program with s + 1 nodes. The edge from u to v + 1 is labeled by the
affine form `A u v`. -/
def nod {m : Nat} (A : Nat → Nat → V (m + 1)) (s : Nat) (u : Fin (s + 1)) (x : V m) : F2 := nodes A x s u

/-- A new node is the sum of the earlier nodes, each multiplied by the label of its edge. -/
theorem nod_last {m : Nat} (A : Nat → Nat → V (m + 1)) (s : Nat) (x : V m) :
    nod A (s + 1) (Fin.last _) x = ∑ u, nod A s u x * aff (A u s) x :=
  (snoc_last ..).trans (sum_eq _ fun u => nod A s u x * aff (A u s) x)

/-- Adding a node does not change the earlier ones. -/
theorem nod_cast {m : Nat} (A : Nat → Nat → V (m + 1)) (s : Nat) (u : Fin (s + 1)) :
    nod A (s + 1) u.castSucc = nod A s u := funext fun _ => snoc_cast ..

end ThreeXors.Split
