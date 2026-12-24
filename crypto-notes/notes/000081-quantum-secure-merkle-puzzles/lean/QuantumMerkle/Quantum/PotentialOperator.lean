import QuantumMerkle.Quantum.OneRegister
import QuantumMerkle.Quantum.Povm

/-! # A potential as an operator (Section 5.3)

A quantum attacker has no partial table. So we keep the table in superposition, with one register for each position, and
imagine inspecting every register. The outcome is a partial table `D`, and the operator `W` of a potential `w` is the one
whose expectation is the mean of `w D`. This file proves Lemma 5.5 for any potential: `W` starts near `1`, moves little in
a query, and nearly vanishes on the tables that extend a partial table of potential `0`. -/

noncomputable section
namespace QuantumMerkle
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder MatrixOrder
variable {P Y : Type} [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y] {w : (P → Option Y) → ℝ}

/-- **Equation (5.6).** The operator `W` of a function `w` on partial tables. -/
def operatorOf (w : (P → Option Y) → ℝ) : Op (P → Y) := ∑ D, (w D : ℂ) • tensorPi fun p => inspect (D p)

theorem operatorOf_apply (w : (P → Option Y) → ℝ) (F F' : P → Y) :
    operatorOf w F F' = ∑ D, w D * ∏ p, inspect (D p) (F p) (F' p) := by
  simp only [operatorOf, Matrix.sum_apply, Matrix.smul_apply, tensorPi_apply, smul_eq_mul]

theorem operatorOf_sub (w w' : (P → Option Y) → ℝ) : (operatorOf fun D => w D - w' D) = operatorOf w - operatorOf w' := by
  simp only [operatorOf, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

variable [Nonempty Y]

theorem operatorOf_one : (operatorOf fun _ : P → Option Y => 1) = 1 := by
  simpa only [operatorOf, Complex.ofReal_one, one_smul] using
    (isPOVM_tensorPi fun _ : P => isPOVM_inspect (Y := Y)).sum_eq_one

theorem posSemidef_operatorOf (nonneg : ∀ D, 0 ≤ w D) : (operatorOf w).PosSemidef :=
  posSemidef_sum _ fun D _ =>
    ((isPOVM_tensorPi fun _ => isPOVM_inspect).posSemidef D).smul (Complex.zero_le_real.2 (nonneg D))

theorem isEffect_operatorOf (nonneg : ∀ D, 0 ≤ w D) (le_one : ∀ D, w D ≤ 1) : IsEffect (operatorOf w) := by
  refine ⟨posSemidef_operatorOf nonneg, ?_⟩
  rw [← operatorOf_one, ← operatorOf_sub]
  exact posSemidef_operatorOf fun D => sub_nonneg.2 (le_one D)

/-! ## It starts near 1 -/

/-- In a uniform table no register is disturbed. -/
theorem operatorOf_mulVec_uniform (empty : w (fun _ => none) = 1) :
    operatorOf w *ᵥ lawKet (unif (P → Y)) = lawKet (unif (P → Y)) := by
  rw [unif_pi, lawKet_pi, lawKet_unif, operatorOf, sum_mulVec, Fintype.sum_eq_single fun _ => none]
  · simp only [smul_mulVec, tensorPi_mulVec_prod (ψ := fun _ => uniformKet Y), inspect_mulVec_uniform, empty, ite_true,
      Complex.ofReal_one, one_smul]
  · intro D nonempty
    obtain ⟨p, read⟩ := Function.ne_iff.1 nonempty
    rw [smul_mulVec, tensorPi_mulVec_prod (ψ := fun _ => uniformKet Y)]
    exact smul_eq_zero_of_right _ <| funext fun F =>
      Finset.prod_eq_zero (Finset.mem_univ p) (by rw [inspect_mulVec_uniform, ite_eq_right read, Pi.zero_apply])

/-- **Lemma 5.5(a)**, for any potential and any law of the table. -/
theorem le_meanIn_operatorOf (effect : IsEffect (operatorOf w)) (empty : w (fun _ => none) = 1) (μ : Law (P → Y)) :
    1 - chiSq μ (unif (P → Y)) ≤ meanIn (lawKet μ) (operatorOf w) := by
  have kernel : (1 - operatorOf w) *ᵥ lawKet (unif (P → Y)) = 0 := by
    rw [sub_mulVec, one_mulVec, operatorOf_mulVec_uniform empty, sub_self]
  refine sub_le_comm.1 ?_
  calc 1 - meanIn (lawKet μ) (operatorOf w)
      = meanIn (lawKet μ) (1 - operatorOf w) := by rw [meanIn_sub, meanIn_one, (isState_lawKet μ).normSq_eq]
    _ = meanIn (lawKet μ - lawKet (unif (P → Y))) (1 - operatorOf w) := by
      rw [meanIn, meanIn, mulVec_sub, kernel, sub_zero, braket_sub_left,
        braket_mulVec_right _ (lawKet (unif (P → Y))), effect.le_one.isHermitian.eq, kernel,
        braket_zero_left, sub_zero]
    _ ≤ normSq (lawKet μ - lawKet (unif (P → Y))) := meanIn_le_normSq _ effect.one_sub
    _ ≤ chiSq μ (unif (P → Y)) := normSq_lawKet_sub_le μ fun F => by
      rw [mass_unif]
      exact one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)

/-! ## It moves little in a query -/

/-- **Lemma 5.5(b)**, for any potential. Inspecting the other registers first leaves a question about one register. -/
theorem movesAtMost_operatorOf (p : P) {r : ℝ} (nonneg : 0 ≤ r)
    (drop : ∀ D, D p = none → ((unif Y).ex fun σ => (w D - w (Function.update D p (some σ))) ^ 2) ≤ r ^ 2) :
    MovesAtMost (fun F => F p) (operatorOf w) (2 * r) := by
  intro phase bounded
  let join (D : {q // q ≠ p} → Option Y) (o : Option Y) : P → Option Y := (Equiv.funSplitAt p _).symm (o, D)
  have join_self (D o) : join D o p = o := by simp [join]
  have join_other (D o) (q : {q // q ≠ p}) : join D o q = D q := by simp [join, q.2]
  have update (D σ) : Function.update (join D none) p (some σ) = join D (some σ) :=
    Function.update_eq_iff.2 ⟨(join_self ..).symm, fun q ne => by rw [join_other D _ ⟨q, ne⟩, join_other D _ ⟨q, ne⟩]⟩
  have split : ⁅operatorOf w, diagonal fun F : P → Y => phase (F p)⁆ =
      (∑ D, ⁅∑ o, (w (join D o) : ℂ) • inspect o, diagonal phase⁆ ⊗ₖ tensorPi fun q => inspect (D q)).submatrix
        (Equiv.funSplitAt p Y) (Equiv.funSplitAt p Y) := by
    ext F F'
    rw [lie_diagonal_apply, operatorOf_apply, ← (Equiv.funSplitAt p _).symm.sum_comp, Fintype.sum_prod_type_right]
    simp only [submatrix_apply, Matrix.sum_apply, kroneckerMap_apply, lie_diagonal_apply, Matrix.smul_apply, smul_eq_mul,
      tensorPi_apply, Finset.sum_mul, Equiv.funSplitAt_apply]
    refine Fintype.sum_congr _ _ fun D => Fintype.sum_congr _ _ fun o => ?_
    change (w (join D o) * ∏ q, inspect (join D o q) (F q) (F' q)) * _ = _
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ p]
    simp only [join_self, join_other]
    ring
  rw [split]
  refine (opNorm_submatrix_equiv _ _ _).trans_le <|
    opNorm_sum_kronecker_le (isPOVM_tensorPi fun _ => isPOVM_inspect) (by positivity) fun D =>
      movesAtMost_inspect (fun o => w (join D o)) nonneg ?_ phase bounded
  simpa only [update] using drop (join D none) (join_self ..)

/-! ## It nearly vanishes where the potential does -/

/-- The operator of the event that the inspection finds the values `G` at the positions `T`. -/
theorem operatorOf_finds (T : Finset P) (G : P → Y) :
    (operatorOf fun D => if ∀ p ∈ T, D p = some (G p) then 1 else 0) =
      tensorPi fun p => if p ∈ T then inspect (some (G p)) else 1 := by
  have each (p) : (if p ∈ T then inspect (some (G p)) else 1) = ∑ o, if p ∈ T → o = some (G p) then inspect o else 0 := by
    by_cases mem : p ∈ T
    · simp only [mem, true_imp_iff, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [mem, false_imp_iff, ite_true, ite_false, isPOVM_inspect.sum_eq_one]
  simp only [each, ← sum_tensorPi, operatorOf]
  refine Fintype.sum_congr _ _ fun D => ?_
  ext F F'
  have entry (c : Prop) [Decidable c] (A : Op Y) (y y') : (if c then A else 0) y y' = if c then A y y' else 0 := by
    split_ifs <;> rfl
  simp only [Matrix.smul_apply, tensorPi_apply, entry, Fintype.prod_ite_zero]
  split_ifs <;> simp

/-- If a table has the values `G` at the positions `T`, the inspection finds each with probability `(1 - 1 / |Y|)²`. -/
theorem proj_mul_finds_mul_proj (T : Finset P) (G : P → Y) :
    let E : Op (P → Y) := proj fun F => ∀ p ∈ T, F p = G p
    E * (operatorOf fun D => if ∀ p ∈ T, D p = some (G p) then 1 else 0) * E =
      (((1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * T.card) : ℝ) : ℂ) • E := by
  rw [operatorOf_finds]
  ext F F'
  simp only [proj, mul_diagonal, diagonal_mul, tensorPi_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
  by_cases hF : ∀ p ∈ T, F p = G p
  swap; · simp only [ite_eq_right hF, zero_mul, ite_self, mul_zero]
  by_cases hF' : ∀ p ∈ T, F' p = G p
  swap; · rw [ite_eq_right hF', ite_eq_right fun same : F = F' => hF' (same ▸ hF), mul_zero, mul_zero]
  have each (p) : (if p ∈ T then inspect (some (G p)) else 1) (F p) (F' p) =
      (if p ∈ T then (((1 - (Fintype.card Y : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) else 1) * if F p = F' p then 1 else 0 := by
    by_cases mem : p ∈ T
    · simp only [mem, ite_true, hF p mem, hF' p mem, inspect_some_apply_self, mul_one]
    · simp only [mem, ite_false, Matrix.one_apply, one_mul]
  simp only [ite_eq_left hF, ite_eq_left hF', each, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const,
    one_mul, mul_one, Fintype.prod_ite_zero, one_pow, funext_iff, pow_mul, Complex.ofReal_pow]

/-- **Lemma 5.5(c)**, for any potential that is `0` once the values `G` have been read at the positions `T`. -/
theorem opNorm_operatorOf_mul_proj_sq_le (nonneg : ∀ D, 0 ≤ w D) (le_one : ∀ D, w D ≤ 1) (T : Finset P) (G : P → Y)
    (vanishes : ∀ D, (∀ p ∈ T, D p = some (G p)) → w D = 0) :
    (operatorOf w * proj fun F : P → Y => ∀ p ∈ T, F p = G p).opNorm ^ 2 ≤ 2 * T.card / Fintype.card Y := by
  have effect := isEffect_operatorOf nonneg le_one
  have found := proj_mul_finds_mul_proj T G
  have projection := isProjection_proj fun F : P → Y => ∀ p ∈ T, F p = G p
  have hermitian := conjTranspose_proj fun F : P → Y => ∀ p ∈ T, F p = G p
  generalize (proj fun F : P → Y => ∀ p ∈ T, F p = G p) = E at found projection hermitian ⊢
  have missed : operatorOf w ≤ 1 - operatorOf fun D => if ∀ p ∈ T, D p = some (G p) then 1 else 0 := by
    rw [Matrix.le_iff, ← operatorOf_one, ← operatorOf_sub, ← operatorOf_sub]
    refine posSemidef_operatorOf fun D => ?_
    split_ifs with finds
    · simp [vanishes D finds]
    · simpa using le_one D
  have square := conjTranspose_mul_mul_le ((effect.posSemidef.mul_self_le effect.le_one).trans missed) E
  have bernoulli : |1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * T.card)| ≤ 2 * T.card / Fintype.card Y := by
    have le_one : (Fintype.card Y : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _
    have nonneg : 0 ≤ (Fintype.card Y : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    have := one_add_mul_le_pow (a := -(Fintype.card Y : ℝ)⁻¹) (by linarith) (2 * T.card)
    rw [abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))), div_eq_mul_inv]
    rw [← sub_eq_add_neg, Nat.cast_mul, Nat.cast_two] at this
    linarith
  have gram : (operatorOf w * E)ᴴ * (operatorOf w * E) ≤
      ((1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ (2 * T.card) : ℝ) : ℂ) • E := by
    rw [hermitian, Matrix.mul_sub, Matrix.sub_mul, found, Matrix.mul_one, projection.mul_self] at square
    simpa only [conjTranspose_mul, hermitian, effect.posSemidef.isHermitian.eq, Matrix.mul_assoc, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul] using square
  rw [← opNorm_conjTranspose_mul_self]
  refine ((posSemidef_conjTranspose_mul_self _).opNorm_le_opNorm gram).trans ?_
  rw [opNorm_smul, Complex.norm_real]
  exact (mul_le_of_le_one_right (norm_nonneg _) projection.opNorm_le_one).trans bernoulli

end QuantumMerkle
