import DeterminantPCP.Minors.Determinant

/-!
# The extension by minors

A function on the Boolean cube is a unique combination of monomials. Replacing each monomial by its principal minor extends the
function to all matrices (Definition 6.5). A point of the cube is given by the set of its coordinates that are 1.
-/

noncomputable section

namespace DeterminantPCP

open Matrix

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n]

/-- A point of the cube, as a diagonal matrix. -/
def cube (S : Finset n) : Matrix n n F := diagonal fun i => if i ∈ S then 1 else 0

/-- The linear combination of the principal minors with coefficients `c`. -/
def combination (c : Finset n → F) (M : Matrix n n F) : F := ∑ I, c I * principalMinor I M

/-- The coefficient of the monomial `∏ i ∈ I, xᵢ` in the multilinear extension of `a`. We get it by expanding the indicator
`∏ i ∈ S, xᵢ · ∏ i ∉ S, (1 - xᵢ)` of each point `S`. -/
def multilinearCoeff (a : Finset n → F) (I : Finset n) : F :=
  ∑ S, a S * ((∏ i ∈ I, if i ∈ S then 1 else -1) * ∏ i ∈ Finset.univ \ I, if i ∈ S then 0 else 1)

/-- **The extension by minors** of a function on the cube. -/
def extension (a : Finset n → F) (M : Matrix n n F) : F := combination (multilinearCoeff a) M

/-- The extension still contains the original function. -/
theorem extension_cube (a : Finset n → F) (T : Finset n) : extension a (cube T) = a T := by
  have indicator (S : Finset n) :
      ∏ i, ((if i ∈ S then 1 else -1) * (if i ∈ T then 1 else 0) + if i ∈ S then 0 else 1) = if S = T then (1 : F) else 0 := by
    split_ifs with same
    · exact Finset.prod_eq_one fun i _ => by by_cases hi : i ∈ T <;> simp [same, hi]
    · obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.ext same)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by by_cases i ∈ S <;> simp_all)
  have expanded : a T = ∑ S, a S * if S = T then 1 else 0 := by simp
  simp only [← indicator, Finset.prod_add, Finset.powerset_univ, Finset.prod_mul_distrib, Finset.mul_sum] at expanded
  simp only [extension, combination, multilinearCoeff, cube, principalMinor_diagonal, Finset.sum_mul]
  rw [expanded, Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun I _ => by ring

/-- The extension is unique: the principal minors are linearly independent on the cube. -/
theorem eq_zero_of_combination_cube {c : Finset n → F} (vanishes : ∀ S, combination c (cube S) = 0) (S : Finset n) :
    c S = 0 := by
  induction S using Finset.strongInduction with
  | H S smaller =>
    have at_S := vanishes S
    simp only [combination, cube, principalMinor_diagonal] at at_S
    rwa [Finset.sum_eq_single_of_mem S (Finset.mem_univ S), Finset.prod_eq_one fun i hi => ite_eq_left hi, mul_one] at at_S
    intro I _ ne
    by_cases sub : I ⊆ S
    · rw [smaller I (Finset.ssubset_iff_subset_ne.2 ⟨sub, ne⟩), zero_mul]
    · obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 sub
      rw [Finset.prod_eq_zero hi (ite_eq_right hiS), mul_zero]

theorem degreeAlong_extension (a : Finset n → F) {d : ℕ} {h : Matrix n n F}
    (minors : ∀ I C, DegreeAlong F (minor I C) d h) : DegreeAlong F (extension a) d h :=
  DegreeAlong.sum _ fun I _ => (minors I 1).const_mul _

theorem extensionByMinors : ExtensionByMinors := fun F _ s => by
  simp only [← principalMinor_eq_det]
  refine ⟨fun witness => ⟨multilinearCoeff witness, extension_cube witness, fun c fits => ?_⟩, fun c h rankOne => ?_⟩
  · refine sub_eq_zero.1 (funext (eq_zero_of_combination_cube fun S => ?_))
    simp only [combination, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 ((fits S).trans (extension_cube witness S).symm)
  · exact DegreeAlong.sum _ fun I _ => (degreeAlong_minor I 1 rankOne).const_mul _

/-- A product of extensions, read at different blocks, is a combination of principal minors of the whole matrix. -/
theorem exists_combination_blockDiagonal {β : Type} [Fintype β] [DecidableEq β] (a : Finset n → F) (T : Finset β) :
    ∃ c, ∀ M : β → Matrix n n F, ∏ b ∈ T, extension a (M b) = combination c (blockDiagonal M) := by
  let c (b : β) (I : Finset n) : F := if b ∈ T then multilinearCoeff a I else if I = ∅ then 1 else 0
  let split := Equiv.ofBijective _ (blocks_bijective (n := n) (β := β))
  refine ⟨fun I => ∏ b, c b (split.symm I b), fun M => ?_⟩
  have factor (b : β) : ∑ I, c b I * principalMinor I (M b) = if b ∈ T then extension a (M b) else 1 := by
    by_cases hb : b ∈ T <;> simp [c, hb, extension, combination]
  calc ∏ b ∈ T, extension a (M b)
      = ∏ b, ∑ I, c b I * principalMinor I (M b) := by simp [factor]
    _ = ∑ I : β → Finset n, (∏ b, c b (I b)) * principalMinor (blocks I) (blockDiagonal M) := by
      simp only [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, principalMinor_blockDiagonal]
    _ = _ := Fintype.sum_equiv split _ _ fun I => by simp only [Equiv.symm_apply_apply]; rfl

end DeterminantPCP
