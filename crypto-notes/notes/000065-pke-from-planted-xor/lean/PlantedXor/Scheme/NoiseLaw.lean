import PlantedXor.Statements
import Shared.Cryptography.Noise.UniformMatrices
import Shared.LinearAlgebra.RankNormalForm

/-!
# A noise matrix is nearly a uniform matrix of low rank

The product nearly always has rank exactly `r`, and no matrix of rank at most `r` has fewer factorizations than such a one.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset Matrix

/-- A law is close to the uniform law on `S` if its typical outcomes are among the least likely members of `S`. -/
theorem close_unif_of_least_likely {X : Type} [Fintype X] [Nonempty X] (μ : Law X) {S typical : X → Prop} {x₀ : X}
    (nonempty : S x₀) (least : ∀ x, typical x → S x ∧ ∀ y, S y → μ.mass x ≤ μ.mass y) :
    Close (μ.pr (¬typical ·)) μ ((unif X).cond S) := by
  classical
  have inhabited : (univ.filter S).Nonempty := ⟨x₀, mem_filter.2 ⟨mem_univ _, nonempty⟩⟩
  have below (x : X) (h : typical x) : μ.mass x ≤ ((unif X).cond S).mass x := by
    rw [unif_cond S inhabited, mass_unifOn, ite_eq_left (mem_filter.2 ⟨mem_univ _, (least x h).1⟩),
      le_div_iff₀ (Nat.cast_pos.2 inhabited.card_pos), mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun y mem => (least x h).2 y (mem_filter.1 mem).2).trans ((μ.pr_eq_sum S).ge.trans (μ.pr_le_one S))
  refine close_of_pr_le fun E => (μ.pr_le_add (F := fun x => E x ∧ typical x) fun x => by tauto).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (Law.pr_mono _ fun x (h : E x ∧ typical x) => h.1)
  rw [Law.pr_eq_sum, Law.pr_eq_sum]
  exact sum_le_sum fun x mem => below x (mem_filter.1 mem).2.2

variable {n r : ℕ}

/-- A matrix of lower rank is reached by multiplying on both sides, and the factor on the left can be invertible. -/
theorem exists_unit_mul_mul {E E' : Square n} (le : E'.rank ≤ E.rank) :
    ∃ (P : (Square n)ˣ) (Q : Square n), E' = P * E * Q := by
  obtain ⟨P₀, Q₀, eq⟩ := rank_le_rank_iff.1 le
  obtain ⟨G, inverse⟩ := exists_mul_mul_eq_self E'
  have back : E' = P₀ * (E * Q₀ * G * E') := by simp only [← Matrix.mul_assoc, ← eq, inverse]
  obtain ⟨P, Q, eq⟩ := (rank_eq_rank_iff (A := E * Q₀ * G * E') (B := E')).1
    ((rank_mul_le_right _ _).antisymm ((congrArg rank back).trans_le (rank_mul_le_right _ _)))
  exact ⟨P, Q₀ * G * E' * Q, eq.trans (by simp only [Matrix.mul_assoc])⟩

/-- So each factorization `A B` of a matrix of rank `r` gives its own factorization `(P A) (B Q)` of the other matrix. -/
theorem mass_noise_le {E E' : Square n} (full : E.rank = r) (low : E'.rank ≤ r) :
    (noise n r).mass E ≤ (noise n r).mass E' := by
  classical
  obtain ⟨P, Q, rfl⟩ := exists_unit_mul_mul (low.trans full.ge)
  simp only [Law.mass, noise, pr_law, pr_unif]
  gcongr (?_ : ℕ) / _
  refine card_le_card_of_injOn (fun x => (P.val * x.1, x.2 * Q)) (fun x mem => ?_) ?_
  · exact mem_filter.2 ⟨mem_univ _, by simp only [← (mem_filter.1 mem).2, Matrix.mul_assoc]⟩
  · rintro ⟨A, B⟩ mem ⟨A', B'⟩ mem' same
    obtain rfl : A = A' := mul_right_injective_of_inv _ _ P.inv_mul (Prod.mk.inj same).1
    obtain rfl : A * B = E := (mem_filter.1 mem).2
    obtain ⟨L, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1
      ((rank_le_card_width A).antisymm (by simpa [full] using rank_mul_le_left A B))
    rw [mul_right_injective_of_inv L A left (a₁ := B') (a₂ := B) (mem_filter.1 mem').2]

/-- The product has rank `r` unless one of its factors has lower rank. -/
theorem pr_noise_rank_ne : ((noise n r).pr fun E => E.rank ≠ r) ≤ 2 * 2 ^ r / 2 ^ n := by
  have left := Noise.pr_dependent_columns (F := F2) (ι := Fin n) (κ := Fin r)
  have right := Noise.pr_dependent_rows (F := F2) (ι := Fin r) (κ := Fin n)
  rw [← pr_unif_fst (Ξ := Matrix (Fin r) (Fin n) F2)] at left
  rw [← pr_unif_snd (Ξ := Matrix (Fin n) (Fin r) F2)] at right
  rw [noise, pr_law]
  refine (Law.pr_le_add _ fun x deficient => not_and_or.1 fun ⟨columns, rows⟩ => deficient ?_).trans
    ((add_le_add left right).trans_eq (by simp [two_mul, add_div]))
  have first : x.1.rank = r := by simpa using rank_eq_card_width_iff.2 columns
  have second : x.2.rank = r := by simpa using rank_eq_card_width_iff.2 rows
  exact ((rank_mul_le_left _ _).trans first.le).antisymm
    (by simpa [first, second] using rank_add_rank_le_rank_mul_add_card x.1 x.2)

/-- **The remark after Theorem 10.3.** -/
theorem noise_is_nearly_uniform : NoiseIsNearlyUniform := fun n r =>
  (close_unif_of_least_likely (noise n r) (typical := (·.rank = r)) (x₀ := 0) (by simp)
    fun _ full => ⟨full.le, fun _ low => mass_noise_le full low⟩).mono pr_noise_rank_ne

end PlantedXor
