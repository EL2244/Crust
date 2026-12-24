import WalkingOut.Codes.Moves
import Shared.Algebra.Counting.RandomMatrix

/-!
# From uniform codes to base codes

The assumption is about a uniform code, and the walk starts from a *systematic* one, with a matrix `[I | A]`. At least
half of all codes are systematic, and a circuit can tell which. So an assumption about uniform codes holds for base
codes too, with twice the advantage.
-/

noncomputable section
namespace WalkingOut.Security
open Complexity Cryptography Matrix
open Fintype (card)

variable {F : Type} [Field F] {n k : ℕ} [le : Fact (k ≤ n)]

/-- The first `k` columns of the matrix of `x` are the identity. -/
abbrev Systematic (x : Code F n k) : Prop := x.matrix.submatrix id (Fin.castLE le.out) = 1

/-- The systematic codes are exactly the base codes. -/
def baseCodeEquiv : Matrix (Fin k) (Fin (n - k)) F ≃ {x : Code F n k // Systematic x} where
  toFun A := ⟨baseCode A, by rw [Systematic, matrix_baseCode, baseMatrix_submatrix]⟩
  invFun x := x.val.rightPart
  left_inv := rightPart_baseCode
  right_inv := fun ⟨x, systematic⟩ => Subtype.ext <| Code.matrix_injective <| by
    ext r l
    rw [matrix_baseCode]
    obtain left | right := lt_or_ge l.val k
    · simpa [baseMatrix_left _ r left, one_apply, Fin.ext_iff] using (congrFun₂ systematic r ⟨l, left⟩).symm
    · simp [baseMatrix, Code.rightPart, right]

variable [Fintype F]

/-- **At least half of all codes are systematic.** By the formula for the number of subspaces, their share is at least
the product of `1 - q^(-i)` over `1 ≤ i ≤ k`, which the library calls `independentFraction q k k`. -/
theorem half_are_systematic (field : 3 ≤ card F) : 1 / 2 ≤ (unif (Code F n k)).pr Systematic := by
  have all : Nat.card (Code F n k) = gaussBinom (card F) n k := by
    rw [Nat.card_congr Code.equivSubspaces, card_submodule_finrank_eq, Module.finrank_fin_fun]
  have systematic : Nat.card {x : Code F n k // Systematic x} = card F ^ (k * (n - k)) := by
    simp [← Nat.card_congr baseCodeEquiv, Matrix, pow_mul']
  calc (1 / 2 : ℝ) = 1 - 1 / (3 - 1) := by norm_num
    _ ≤ 1 - 1 / (card F - 1 : ℝ) := by gcongr; exact_mod_cast field
    _ ≤ independentFraction (card F) k k := by
      have singular := pr_not_isUnit_le (K := F) (n := Fin k)
      rwa [Law.pr_not, pr_isUnit, Fintype.card_fin, sub_le_comm] at singular
    _ ≤ (unif (Code F n k)).pr Systematic := by
      rw [pr_unif', le_div_iff₀' (Nat.cast_pos.2 Nat.card_pos), all, systematic, Nat.cast_pow,
        gaussBinom_mul_independentFraction (by omega) le.out]
      exact mul_le_of_le_one_right (by positivity) (independentFraction_le_one (two_le_cast_card F))

/-- A uniform code that happens to be systematic is a uniform base code. -/
theorem cond_systematic : (unif (Code F n k)).cond Systematic = law baseCode :=
  have : Nonempty {x : Code F n k // Systematic x} := ⟨baseCodeEquiv 0⟩
  (unif_cond_eq_law _).trans (law_equiv baseCodeEquiv _).symm

/-- If `(x, f x ξ) ≈ (x, g x ξ)` for a uniform code `x` and uniform coins `ξ`, then the same holds for a base code, with
twice the advantage. The reduction `R` rejects every code that is not systematic. -/
theorem indist_on_base_codes [Bits F] [Faithful F] {Ξ Y : Type} [Finite Ξ] [Nonempty Ξ] [Bits Y] {S : ℕ} {ε : ℝ}
    (field : 3 ≤ card F) (f g : Code F n k → Ξ → Y)
    (fooled : (law fun c : _ × Ξ => (c.1, f c.1 c.2)) ≈[S + (k * (k * len F) + 1), ε]
      law fun c : _ × Ξ => (c.1, g c.1 c.2)) :
    (law fun c : _ × Ξ => (baseCode c.1, f (baseCode c.1) c.2)) ≈[S, 2 * ε]
      law fun c : _ × Ξ => (baseCode c.1, g (baseCode c.1) c.2) := by
  classical
  intro D size
  let R (p : Code F n k × Y) : F2 := (if Systematic p.1 then 1 else 0) * D p
  have test : HasCirc (fun p : Code F n k × Y => if Systematic p.1 then (1 : F2) else 0) (k * (k * len F)) := by
    simpa [Systematic] using (hasCirc_eq_const (1 : Matrix (Fin k) (Fin k) F)).comp_proj
      (f := fun p : Code F n k × Y => p.1.matrix.submatrix id (Fin.castLE le.out)) (by fun_prop)
  have accepts (f : Code F n k → Ξ → Y) : (law fun c : _ × Ξ => (c.1, f c.1 c.2)).pr (R · = 1) =
      (unif (Code F n k)).pr Systematic * (law fun c : _ × Ξ => (baseCode c.1, f (baseCode c.1) c.2)).pr (D · = 1) :=
    calc _ = (unif _).ex fun x => if Systematic x then (unif Ξ).pr fun ξ => D (x, f x ξ) = 1 else 0 := by
          rw [pr_law, pr_unif_prod]
          exact Law.ex_congr _ fun x => by dsimp only [R]; split_ifs <;> simp
      _ = _ := by rw [← Law.pr_mul_ex_cond, cond_systematic, pr_law, pr_unif_prod, ex_law]
  have gap := fooled R ((test.mul size).mono (by omega))
  rw [accepts, accepts, ← mul_sub, abs_mul, abs_of_nonneg (Law.pr_nonneg ..)] at gap
  grw [← half_are_systematic field] at gap
  linarith

end WalkingOut.Security
