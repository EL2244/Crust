import PlantedXor.Factoring.Words
import PlantedXor.Noise

/-!
# A product is linear in its factors, up to fresh noise (Step 3 of Lemma 15.1)

Let `A` be public, and let `M` and `B` be secret. For public uniform matrices `R` and `R'`,

    (A M - R) R' + R B = A M B + (A M - R) (R' - B).

The last term is fresh noise. On the left, the first term is linear in `M`, and the second is a product with one factor
fewer. Repeating this does what the paper does with the inverse of a block matrix.
-/

noncomputable section
namespace PlantedXor.TopUp
open Complexity Factoring Finset Matrix
open scoped Kronecker

variable {X R I : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I] {n Λ : ℕ}

/-- The matrices `R` and `R'` for each factor. -/
abbrev Masks (n : ℕ) (X : Type) (Λ : ℕ) : Type := Fin Λ → Matrix (Fin n) X F2 × Matrix X (Fin n) F2

/-- The public matrix on the left after `i` factors have been removed. -/
def leftEnd (A : Matrix (Fin n) X F2) (ρ : Masks n X Λ) : Fin (Λ + 1) → Matrix (Fin n) X F2 := Fin.cons A fun i => (ρ i).1

/-- The expression that stands in for the product. -/
def linearized (w : Word (Fin n) (Fin n) X Λ) (ρ : Masks n X Λ) : Square n :=
  leftEnd w.1 ρ (Fin.last Λ) * w.2.2 + ∑ i : Fin Λ, (leftEnd w.1 ρ i.castSucc * w.2.1 i - (ρ i).1) * (ρ i).2

omit [DecidableEq X] in
theorem linearized_cons (w : Word (Fin n) (Fin n) X (Λ + 1)) (x) (ρ : Masks n X Λ) :
    linearized w (Fin.cons x ρ) = (w.1 * w.2.1 0 - x.1) * x.2 + linearized (x.1, fun i => w.2.1 i.succ, w.2.2) ρ := by
  have later (i : Fin (Λ + 1)) : leftEnd w.1 (Fin.cons x ρ) i.succ = leftEnd x.1 ρ i := by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp only [leftEnd, Fin.cons_zero, Fin.cons_succ]
  rw [linearized, linearized, Fin.sum_univ_succ, add_left_comm]
  simp only [← later, Fin.cons_succ]
  rfl

/-- **The linearized expression is the product plus fresh noise.** -/
theorem law_linearized (w : Word (Fin n) (Fin n) X Λ) :
    law (linearized w) = (noise n (Λ * Fintype.card X)).map fun N => Factoring.product w + N := by
  induction Λ with
  | zero =>
    rw [Nat.zero_mul, noise_zero]
    exact (law_congr fun ρ => by simp [linearized, leftEnd, Factoring.product]).trans (law_const (Factoring.product w + 0))
  | succ Λ ih =>
    let B := (List.ofFn fun i : Fin Λ => w.2.1 i.succ).prod * w.2.2
    have fresh : noise n (Fintype.card X) =
        law fun x : Matrix (Fin n) X F2 × Matrix X (Fin n) F2 => (w.1 * w.2.1 0 - x.1) * (x.2 - B) := by
      rw [← law_mul_eq_noise n X, ← law_equiv ((Equiv.subLeft (w.1 * w.2.1 0)).prodCongr (Equiv.subRight B))]
      exact law_congr fun _ => rfl
    rw [law_finCons, Nat.succ_mul, Nat.add_comm (Λ * _), noise_add, fresh, law_bind, Law.bind_map]
    refine Law.bind_congr _ fun x => ?_
    simp only [linearized_cons]
    rw [← law_map (linearized (x.1, fun i : Fin Λ => w.2.1 i.succ, w.2.2)) fun G => (w.1 * w.2.1 0 - x.1) * x.2 + G, ih,
      Law.map_map, Law.map_map]
    refine Law.map_congr _ fun N => ?_
    simp only [Factoring.product, B, List.ofFn_succ, List.prod_cons, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

/-! ## The linearized expression is spanned by the entries of the secrets -/

/-- The coefficient vector: the bit 1, and all the entries of the secrets. -/
def entries (Z : Fin Λ → Matrix R R F2) (k : Option (Fin Λ × R × R)) : F2 := k.elim 1 fun k => Z k.1 k.2.1 k.2.2

/-- The public matrices that go with these coefficients. A further public matrix `N` is added to the constant term. -/
def generators (w : Word (Fin n) (Fin n) (R × I) Λ) (ρ : Masks n (R × I) Λ) (N : Square n) (k : Option (Fin Λ × R × R)) :
    Square n :=
  k.elim (linearized w ρ + N) fun k =>
    leftEnd w.1 ρ k.1.castSucc * (single k.2.1 k.2.2 1 ⊗ₖ (1 : Matrix I I F2)) * (ρ k.1).2

theorem sum_generators (w : Word (Fin n) (Fin n) (R × I) Λ) (ρ : Masks n (R × I) Λ) (N : Square n)
    (Z : Fin Λ → Matrix R R F2) : ∑ k, entries Z k • generators w ρ N k = linearized (withSecrets w Z) ρ + N := by
  have expand (i : Fin Λ) :
      Z i ⊗ₖ (1 : Matrix I I F2) = ∑ k : R × R, Z i k.1 k.2 • (single k.1 k.2 1 ⊗ₖ (1 : Matrix I I F2)) := by
    ext x y
    simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [entries, generators, Option.elim, one_smul, linearized, withSecrets, expand, Matrix.mul_add, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, sum_sub_distrib, sum_add_distrib]
  abel

/-- The public matrices, for uniform masks and further noise of inner dimension `r`. -/
def drawGenerators (r : ℕ) (w : Word (Fin n) (Fin n) (R × I) Λ) : Law (Option (Fin Λ × R × R) → Square n) :=
  (unif (Masks n (R × I) Λ)).bind fun ρ => (noise n r).map fun N k => generators w ρ N k

/-- Their combination by the entries of the secrets is the product plus fresh noise. -/
theorem drawGenerators_map (r : ℕ) (w : Word (Fin n) (Fin n) (R × I) Λ) (Z : Fin Λ → Matrix R R F2) :
    ((drawGenerators r w).map fun Γ => ∑ k, entries Z k • Γ k) =
      (noise n (Λ * Fintype.card (R × I) + r)).map fun N => wordValue w Z + N :=
  calc _ = (law (linearized (withSecrets w Z))).bind fun G => (noise n r).map fun N => G + N := by
        simp only [drawGenerators, Law.bind_map, Law.map_map, sum_generators, law_bind]
    _ = _ := by simp only [law_linearized, noise_add, Law.map_bind, Law.bind_map, Law.map_map, wordValue_eq, add_assoc]

end PlantedXor.TopUp
