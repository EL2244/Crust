import OneHardCode.Blocks.Hard

/-!
# Separating the values at the secret points from the noise

After the masking, a polynomial is uniform except that its value at the secret point is `A * Mᵢ` plus noise. Here `A` is uniform,
and `Mᵢ` is a uniform matrix tensored with the identity, plus a fixed one. The columns of all `Mᵢ` are almost surely independent.
Then the polynomials are uniform, and the syndrome is a linear function of their values, plus independent noise.

This is Step 5 in the proof of Lemma 17.4. Left inverses of the `Mᵢ` take the place of the paper's choice of a basis.
-/

namespace OneHardCode.Decorrelation
open Complexity Matrix Fintype Function
open scoped Kronecker

variable {R A V Γ B M J Q U : Type} [Fintype R] [Fintype A] [Fintype V] [Fintype Γ] [Fintype B] [Fintype M] [Fintype J]
  [Fintype Q] {g : ℕ}

/-- There are few matrices `y` of small rank, and those of large rank impose many equations on `Λ`. -/
theorem pr_solution_of_rank (target : Matrix A V F2 → Matrix R V F2) (room : card A + card V + g ≤ card R) {k : ℕ} (pos : 0 < k) :
    ((unif (Matrix R A F2)).pr fun Λ => ∃ y : Matrix A V F2, y.rank = k ∧ Λ * y = target y) ≤ 1 / 2 ^ g := by
  classical
  have count (m n : Type) [Fintype m] [Fintype n] [Fintype (Matrix m n F2)] : card (Matrix m n F2) = 2 ^ (card n * card m) :=
    (card_congr Matrix.of.symm).trans (by simp [pow_mul])
  let Full (p : Matrix A (Fin k) F2 × Matrix (Fin k) V F2) := OneToOne p.1 ∧ ∃ Z : Matrix V (Fin k) F2, p.2 * Z = 1
  have each (p) : ((unif (Matrix R A F2)).pr fun Λ => Full p ∧ Λ * (p.1 * p.2) = target (p.1 * p.2)) ≤ 1 / 2 ^ (k * card R) := by
    by_cases full : Full p
    · obtain ⟨one, Z, hZ⟩ := full
      refine (Law.pr_mono _ fun Λ h => ?_).trans_eq
        ((pr_eq_of_unif one.law (target (p.1 * p.2) * Z)).trans (by rw [count]; simp))
      simp only [← h.2, Matrix.mul_assoc, hZ, Matrix.mul_one]
    · exact (Law.pr_eq_zero _ fun _ h => full h.1).trans_le (by positivity)
  refine le_trans (Law.pr_mono _ fun Λ h => ?_) ((Law.pr_exists_le_card_mul_const _ each).trans ?_)
  · obtain ⟨y, rank, solves⟩ := h
    obtain ⟨X, Y, rfl, hX, hY⟩ := exists_rank_factorization rank
    exact ⟨(X, Y), ⟨oneToOne_iff_rank.2 (by simpa using hX),
      rank_eq_card_height_iff_exists_right_inverse.1 (by simpa using hY)⟩, solves⟩
  · rw [card_prod, count, count, card_fin, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    rw [one_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by linarith [Nat.mul_le_mul_left k room, Nat.le_mul_of_pos_left g pos])

theorem pr_exists_solution (target : Matrix A V F2 → Matrix R V F2) (room : card A + card V + g ≤ card R) :
    ((unif (Matrix R A F2)).pr fun Λ => ∃ y, y ≠ 0 ∧ Λ * y = target y) ≤ card V * (1 / 2 ^ g) := by
  refine le_trans (Law.pr_mono _ fun Λ h => ?_) ((Law.pr_exists_mem_le_card_mul _ (Finset.range (card V))
    fun k _ => pr_solution_of_rank target room k.succ_pos).trans_eq (by simp))
  obtain ⟨y, ne, solves⟩ := h
  obtain ⟨k, rank⟩ := Nat.exists_eq_succ_of_ne_zero (mt rank_eq_zero_iff.1 ne)
  exact ⟨k, Finset.mem_range.2 (rank.ge.trans (rank_le_card_width y)), y, rank, solves⟩

/-- The columns of all the matrices `Λ i ⊗ 1 + G i` together are almost surely independent. -/
theorem pr_no_left_inverses [DecidableEq Γ] [DecidableEq B] [DecidableEq V] (G : Γ → Matrix (R × V) (B × V) F2)
    (room : card Γ * card B + card V + g ≤ card R) :
    ((unif (Γ → Matrix R B F2)).pr fun Λ => ¬∃ L : Γ → Matrix (B × V) (R × V) F2,
      ∀ i i', L i * (Λ i' ⊗ₖ 1 + G i') = if i = i' then 1 else 0) ≤ card V * (1 / 2 ^ g) := by
  let side (G : Γ → Matrix (R × V) (B × V) F2) : Matrix (R × V) (Γ × B × V) F2 := .of fun x y => G y.1 x y.2
  refine le_trans ?_ (pr_exists_solution (A := Γ × B) (fun y => .of fun r v => -(side G *ᵥ fun z => y (z.1, z.2.1) z.2.2) (r, v))
    (by simpa using room))
  rw [← pr_unif_comp (law_onto (f := fun Λ : Γ → Matrix R B F2 => Matrix.of fun r (y : Γ × B) => Λ y.1 r y.2)
    fun Λ => ⟨fun i => .of fun r β => Λ r (i, β), rfl⟩)]
  refine Law.pr_mono _ fun Λ => not_imp_comm.1 fun none => ?_
  have full := (rank_eq_card_width_iff (A := side fun i => Λ i ⊗ₖ 1 + G i)).2 fun y zero => by_contra fun ne =>
    none ⟨.of fun a v => y (a.1, a.2, v), fun e => ne (funext fun z => congrFun₂ e (z.1, z.2.1) z.2.2), by
      ext r v
      refine eq_neg_of_add_eq_zero_left (Eq.trans ?_ (congrFun zero (r, v)))
      simp [side, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib, Matrix.one_apply]⟩
  obtain ⟨L, inverse⟩ := rank_eq_card_width_iff_exists_left_inverse.1 full
  refine ⟨fun i => L.submatrix (i, ·) id, fun i i' => Matrix.ext fun x y => (congrFun₂ inverse (i, x) (i', y)).trans ?_⟩
  split_ifs with e <;> simp [Matrix.one_apply, e]

section
variable [DecidableEq Γ] [DecidableEq B] [AddCommGroup U] [Finite U] {ψ : Γ → J → F2} (C : Γ → J → Matrix A B F2)
  (D : Γ → J → Matrix M B F2) {K : U → Γ → J → Matrix M B F2} (linear : Affine K)
  (range : ∀ H, (∃ u, K u = H) ↔ ∀ i, codeword (H i) (ψ i) = 0) {L : Γ → Matrix B A F2}
  (inverse : ∀ i i', ψ i' ≠ 0 → L i * codeword (C i') (ψ i') = if i = i' then 1 else 0)
include linear range inverse

/-- The polynomials `A * C i + D i + K U i` are uniform if `K U i` is uniform among those that vanish at `ψ i`, and the values
of the `C i` have independent columns. What else depends on `A` is a function of their values and of a fresh uniform matrix. -/
theorem decorrelate (C₀ : Matrix A Q F2) :
    (law fun p : Matrix M A F2 × U => (fun x : Γ × J => p.1 * C x.1 x.2 + D x.1 x.2 + K p.2 x.1 x.2, p.1 * C₀)) =
      law fun p : Matrix M A F2 × (Γ × J → Matrix M B F2) => (p.2, (p.1 +
        ∑ i, (codeword (fun j => p.2 (i, j)) (ψ i) - (p.1 * codeword (C i) (ψ i) + codeword (D i) (ψ i))) * L i) * C₀) := by
  have value (X : Matrix M A F2) (i) (k : J → Matrix M B F2) : codeword (fun j => X * C i j + D i j + k j) (ψ i) =
      X * codeword (C i) (ψ i) + codeword (D i) (ψ i) + codeword k (ψ i) := by
    simp only [codeword_def, smul_add, Finset.sum_add_distrib, Matrix.mul_sum, Matrix.mul_smul]
  refine law_eq_of_same_range (by affine) (by affine) (fun p => ⟨(p.1, _), Prod.ext rfl ?_⟩) fun ⟨F, H⟩ => ?_
  · simp only [value, (range _).1 ⟨p.2, rfl⟩, add_zero, sub_self, Matrix.zero_mul, Finset.sum_const_zero]
  dsimp only
  generalize hX : F + ∑ i, (codeword (fun j => H (i, j)) (ψ i) - (F * codeword (C i) (ψ i) + codeword (D i) (ψ i))) * L i = X
  obtain ⟨u, hu⟩ := (range fun i j => H (i, j) - (X * C i j + D i j)).2 fun i => by
    by_cases zero : ψ i = 0
    · rw [zero, codeword_zero]
    refine add_left_cancel ((value X i _).symm.trans ?_)
    have others (i') (ne : i' ≠ i) (E : Matrix M B F2) : E * L i' * codeword (C i) (ψ i) = 0 := by
      rw [Matrix.mul_assoc, inverse _ _ zero, ite_eq_right ne, Matrix.mul_zero]
    simp only [add_sub_cancel]
    rw [← hX, Matrix.add_mul, Matrix.sum_mul, Finset.sum_eq_single i (fun i' _ ne => others i' ne _) (by simp),
      Matrix.mul_assoc, inverse _ _ zero, ite_eq_left rfl, Matrix.mul_one]
    abel
  exact ⟨(X, u), by simp only [hu, add_sub_cancel]⟩

/-- Let the secret matrix be a combination of the values with coefficients `T i`, up to a defect `Δ`. Then the uniform
polynomials come with the syndrome of the error `T i + L i * Δ`, plus noise that does not depend on them. -/
theorem syndrome_with_noise {T : Γ → Matrix B Q F2} (unused : ∀ i, ψ i = 0 → T i = 0) (Δ : Matrix A Q F2) :
    (law fun p : Matrix M A F2 × U =>
      (fun x : Γ × J => p.1 * C x.1 x.2 + D x.1 x.2 + K p.2 x.1 x.2, p.1 * (∑ i, codeword (C i) (ψ i) * T i + Δ))) =
    (unif (Matrix M A F2)).bind fun F => law fun H : Γ × J → Matrix M B F2 =>
      (H, dot H (fun x => ψ x.1 x.2 • (T x.1 + L x.1 * Δ)) +
        ((F - ∑ i, F * codeword (C i) (ψ i) * L i) * Δ - ∑ i, codeword (D i) (ψ i) * (T i + L i * Δ))) := by
  have term (i i') : L i * (codeword (C i') (ψ i') * T i') = if i = i' then T i' else 0 := by
    by_cases zero : ψ i' = 0
    · simp [unused i' zero]
    · rw [← Matrix.mul_assoc, inverse i i' zero]
      split_ifs <;> simp
  have error (i) : L i * (∑ i', codeword (C i') (ψ i') * T i' + Δ) = T i + L i * Δ := by
    simp only [Matrix.mul_add, Matrix.mul_sum, term, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (decorrelate C D linear range inverse _).trans
    ((law_prod _).trans (Law.bind_congr _ fun F => law_congr fun H => congrArg (Prod.mk H) ?_))
  have syndrome (T' : Γ → Matrix B Q F2) :
      dot H (fun x => ψ x.1 x.2 • T' x.1) = ∑ i, codeword (fun j => H (i, j)) (ψ i) * T' i := by
    simp only [dot, Fintype.sum_prod_type, codeword_def, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul]
  dsimp only
  rw [syndrome fun i => T i + L i * Δ, Matrix.add_mul, Matrix.sum_mul]
  simp only [Matrix.mul_assoc, error]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_add, Matrix.mul_assoc,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

end
end OneHardCode.Decorrelation
