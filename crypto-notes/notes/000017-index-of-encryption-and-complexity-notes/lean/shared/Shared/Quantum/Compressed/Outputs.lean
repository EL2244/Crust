import Shared.Quantum.Compressed.Transition

/-! # What the algorithm knows is in the database

If the output of the algorithm is true of the random function, then, up to a small amplitude, it is true of the database. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset Function
open scoped Kronecker

/-- If every vector in the range of `P` has the weight `c` in the range of `Q`, then `P` is within √(1 − c) of `PQ`. -/
theorem norm₂_projection_sub_le_of_overlap {ι : Type} [Fintype ι] {P Q : Op ι} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    {c k : ℝ} (h : P * Q * P = (c : ℂ) • P) (hk : 1 - c ≤ k) (ψ : Ket ι) : ‖P *ᵥ (ψ - Q *ᵥ ψ)‖₂ ≤ √k * ‖ψ‖₂ := by
  have inside (χ : Ket ι) : normSq (Q *ᵥ P *ᵥ χ) = c * normSq (P *ᵥ χ) := by
    rw [normSq_projection_mulVec hQ, normSq_projection_mulVec hP, braket_mulVec_left, hP.isHermitian.eq, mulVec_mulVec,
      mulVec_mulVec, h, smul_mulVec, braket_smul_right, Complex.re_ofReal_mul]
  have outside (χ : Ket ι) : ‖P *ᵥ χ - Q *ᵥ P *ᵥ χ‖₂ ≤ √k * ‖P *ᵥ χ‖₂ := norm₂_le_sqrt_mul (by
    linarith [normSq_projection_add hQ (P *ᵥ χ), inside χ, mul_le_mul_of_nonneg_right hk (normSq_nonneg (P *ᵥ χ))])
  have square : ‖P *ᵥ (ψ - Q *ᵥ ψ)‖₂ ^ 2 ≤ ‖ψ‖₂ * (√k * ‖P *ᵥ (ψ - Q *ᵥ ψ)‖₂) := by
    rw [norm₂_sq, normSq_projection_mulVec hP, braket_sub_left, braket_mulVec_left, hQ.isHermitian.eq, ← braket_sub_right]
    exact (re_braket_le _ _).trans (mul_le_mul_of_nonneg_left (outside _) (norm₂_nonneg ψ))
  by_contra! lt
  nlinarith [mul_nonneg (Real.sqrt_nonneg k) (norm₂_nonneg ψ)]

variable {X Y Out : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-! ## One superposition of functions -/

/-- The function agrees with `k` given entries, or the compressed database contains them: the amplitudes of these two events differ
by at most √(k/|Y|). -/
theorem sqrt_outcomeProb_agrees_le [Nonempty Y] (K : Database X Y) (ψ : Ket (X → Y)) :
    √(outcomeProb ψ fun H => ∀ x y, K x = some y → H x = y) ≤
      √(outcomeProb (compressTable X Y *ᵥ ψ) fun D => ∀ x y, K x = some y → D x = some y) +
        √(K.size / Fintype.card Y) * ‖ψ‖₂ := by
  have product {C : Type} [DecidableEq C] (E : X → C → Prop) :
      proj (fun H : X → C => ∀ x, E x (H x)) = tensorPi fun x => proj (E x) := by
    ext G H
    by_cases h : G = H ∧ ∀ x, E x (H x)
    · obtain ⟨rfl, h⟩ := h
      simp [proj, tensorPi_apply, h]
    · obtain ⟨x, hx⟩ : ∃ x, ¬(G x = H x ∧ E x (H x)) :=
        not_forall.1 fun all => h ⟨funext fun x => (all x).1, fun x => (all x).2⟩
      have zero {ι : Type} [DecidableEq ι] (E : ι → Prop) {i j : ι} (h : ¬(i = j ∧ E j)) : proj E i j = 0 := by
        by_cases e : i = j
        · subst e; exact (diagonal_apply_eq _ _).trans (ite_eq_right fun hE => h ⟨rfl, hE⟩)
        · exact diagonal_apply_ne _ e
      rw [zero (fun H : X → C => ∀ x, E x (H x)) h, tensorPi_apply, eq_comm]
      exact prod_eq_zero (mem_univ x) (zero (E x) hx)
  -- `P x` checks cell `x`, and `Q x` removes the uniform superposition from it if it is one of the given entries.
  let P (x : X) : Op Y := proj fun v => ∀ y, K x = some y → v = y
  let Q (x : X) : Op Y := if (K x).isSome then 1 - ketbra (uniformKet Y) (uniformKet Y) else 1
  let V (x : X) : Matrix (Option Y) Y ℂ := if (K x).isSome then basisMap some else compressValue Y
  have hV (x : X) : IsIsometry (V x) := by
    simp only [V]; split_ifs
    exacts [isIsometry_basisMap (Option.some_injective Y), isIsometry_compressValue]
  have hQ : IsStarProjection (tensorPi Q) := by
    refine .of_isHermitian ((conjTranspose_tensorPi Q).trans (congrArg tensorPi (funext fun x => ?_)))
      ((tensorPi_mul Q Q).trans (congrArg tensorPi (funext fun x => ?_))) <;> simp only [Q] <;> split_ifs <;>
      simp [Matrix.mul_sub, mul_ketbra, sub_mulVec, ketbra_mulVec, isState_uniformKet.braket_self]
    ext; simp [ketbra_apply]
  have cell (x : X) : proj (fun c : Option Y => ∀ y, K x = some y → c = some y) * compressValue Y = V x * (P x * Q x) := by
    cases hx : K x with
    | none => simp [P, Q, V, hx, proj]
    | some y =>
      refine ext_ket fun v => ?_
      generalize ket v = ξ
      simp only [P, Q, V, hx, Option.isSome_some, ite_true, ← mulVec_mulVec, sub_mulVec, one_mulVec, ketbra_mulVec,
        compressValue_mulVec, Option.some.injEq, forall_eq']
      ext (_ | w)
      · rw [proj_mulVec]; simp [mulVec, dotProduct, basisMap_apply]
      · rw [basisMap_mulVec_image (Option.some_injective Y), proj_mulVec, proj_mulVec]; simp
  have overlap (x : X) : P x * Q x * P x = (if (K x).isSome then 1 - (Fintype.card Y : ℂ)⁻¹ else 1) • P x := by
    cases hx : K x with
    | none => simp [P, Q, hx, proj]
    | some y =>
      have entry : ketbra (uniformKet Y) (uniformKet Y) y y = (Fintype.card Y : ℂ)⁻¹ := by
        rw [ketbra_apply, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, norm_uniformKet_sq]; simp
      ext a b
      by_cases ha : a = y <;> by_cases hb : b = y <;>
        simp [P, Q, hx, proj, mul_diagonal, diagonal_mul, diagonal_apply, ha, hb, entry, eq_comm (a := y)]
  have overlaps : tensorPi P * tensorPi Q * tensorPi P = (((1 - (Fintype.card Y : ℝ)⁻¹) ^ K.size : ℝ) : ℂ) • tensorPi P := by
    rw [tensorPi_mul, tensorPi_mul]
    ext G H
    simp only [overlap, tensorPi_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, ← prod_filter, prod_const]
    simp [Database.size]
  have bernoulli : 1 - (1 - (Fintype.card Y : ℝ)⁻¹) ^ K.size ≤ K.size / Fintype.card Y := by
    have le : (Fintype.card Y : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.2 Fintype.card_pos)
    have := one_add_mul_le_pow (a := -(Fintype.card Y : ℝ)⁻¹) (by linarith) K.size
    rw [← sub_eq_add_neg] at this
    rw [div_eq_mul_inv]; linarith
  have hP : proj (fun H : X → Y => ∀ x y, K x = some y → H x = y) = tensorPi P := product fun x v => ∀ y, K x = some y → v = y
  have close := norm₂_projection_sub_le_of_overlap (hP ▸ isProjection_proj _) hQ overlaps bernoulli ψ
  rw [sqrt_outcomeProb, sqrt_outcomeProb, hP, product fun x c => ∀ y, K x = some y → c = some y, mulVec_mulVec, compressTable,
    tensorPi_mul, funext cell, ← tensorPi_mul, ← tensorPi_mul, ← mulVec_mulVec, (isIsometry_tensorPi hV).norm₂_mulVec,
    ← mulVec_mulVec]
  rw [mulVec_sub] at close
  linarith [(abs_le.1 (abs_norm₂_sub_le (tensorPi P *ᵥ ψ) (tensorPi P *ᵥ tensorPi Q *ᵥ ψ))).2]

/-- A property holds of the function, or of the compressed database: the amplitudes differ by at most Σ √(2 p x), where `p x` bounds
the sensitivity of the property to cell `x`. -/
theorem abs_sqrt_outcomeProb_compressTable_sub_le [Nonempty Y] {P : Database X Y → Prop} {p : X → ℝ}
    (h : ∀ x D, cellSensitivity P x D ≤ p x) (ψ : Ket (X → Y)) :
    |√(outcomeProb (compressTable X Y *ᵥ ψ) P) - √(outcomeProb ψ fun H => P (some ∘ H))| ≤ (∑ x, √(2 * p x)) * ‖ψ‖₂ := by
  classical
  -- Compress the cells one at a time.
  let T (s : Finset X) : Op (Database X Y) := tensorPi fun x => if x ∈ s then compression Y else 1
  have cells (s : Finset X) : ∀ χ, |‖proj P *ᵥ T s *ᵥ χ‖₂ - ‖proj P *ᵥ χ‖₂| ≤ (∑ x ∈ s, √(2 * p x)) * ‖χ‖₂ := by
    induction s using Finset.induction_on with
    | empty => simp [T]
    | insert x s hx ih =>
      intro χ
      have split : T (insert x s) = T s * onCell x (compression Y) := by
        rw [onCell_eq_tensorPi, tensorPi_mul]
        exact congrArg tensorPi (funext fun z => by by_cases hz : z = x <;> simp [hz, hx])
      have one := (abs_norm₂_sub_le _ _).trans (norm₂_le_sqrt_mul (normSq_commutator_onCell_le (ψ := χ) fun D _ => h x D))
      have rest := ih (onCell x (compression Y) *ᵥ χ)
      rw [(isUnitary_compression.onCell x).norm₂_mulVec] at one rest
      rw [split, ← mulVec_mulVec, sum_insert hx]
      exact ((abs_sub_le _ _ _).trans (add_le_add rest one)).trans_eq (by ring)
  have write : IsIsometry (basisMap fun H : X → Y => (some ∘ H : Database X Y)) :=
    isIsometry_basisMap fun G H e => funext fun x => Option.some.inj (congrFun e x)
  have table : compressTable X Y = T univ * basisMap fun H : X → Y => (some ∘ H : Database X Y) := by
    ext D H; simp [T, mul_basisMap, compressTable, compressValue, tensorPi_apply]
  have commute : proj P * basisMap (fun H : X → Y => (some ∘ H : Database X Y)) =
      basisMap (fun H : X → Y => (some ∘ H : Database X Y)) * proj fun H : X → Y => P (some ∘ H) := by
    ext D H
    by_cases e : D = some ∘ H <;> simp [proj, diagonal_mul, mul_diagonal, basisMap_apply, e]
  have := cells univ (basisMap (fun H : X → Y => (some ∘ H : Database X Y)) *ᵥ ψ)
  rwa [mulVec_mulVec ψ (T univ), ← table, mulVec_mulVec ψ (proj P) (basisMap _), commute, ← mulVec_mulVec ψ (basisMap _),
    write.norm₂_mulVec, write.norm₂_mulVec, ← sqrt_outcomeProb, ← sqrt_outcomeProb] at this

/-! ## The output of an algorithm -/

namespace QueryAlgorithm
variable [AddCommGroup Y] (A : QueryAlgorithm (X × Y) Out)

/-- The probability that the output and the database, measured at the end, satisfy `R`. -/
def databaseProb (R : Out → Database X Y → Prop) : ℝ :=
  outcomeProb (A.jointState (compressedOracle X Y) A.queries) fun z => R (A.output z.1) z.2

theorem databaseProb_le_memoryProb {R : Out → Database X Y → Prop} {P : Database X Y → Prop} (h : ∀ o D, R o D → P D) :
    A.databaseProb R ≤ A.memoryProb (compressedOracle X Y) A.queries P := outcomeProb_mono _ fun _ => h _ _

/-- A comparison that holds for each output and each superposition of functions holds for the algorithm. -/
theorem sqrt_prob_le_of_compressTable {R : Out → (X → Y) → Prop} {R' : Out → Database X Y → Prop} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ o ψ, √(outcomeProb ψ (R o)) ≤ √(outcomeProb (compressTable X Y *ᵥ ψ) (R' o)) + δ * ‖ψ‖₂) :
    √((unif (X → Y)).ex fun H => A.prob (standardOracle H) (R · H)) ≤ √(A.databaseProb R') + δ := by
  have minkowski {ι : Type} [Fintype ι] {a b c : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
      (h : ∀ i, √(a i) ≤ √(b i) + δ * √(c i)) : √(∑ i, a i) ≤ √(∑ i, b i) + δ * √(∑ i, c i) := by
    have length {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : √(∑ i, a i) = ‖fun i => ((√(a i) : ℝ) : ℂ)‖₂ := by
      simp [norm₂_eq_sqrt, normSq, Real.sq_sqrt (ha _)]
    rw [length ha, length hb, length hc, show δ = ‖(δ : ℂ)‖ by simp [abs_of_nonneg hδ], ← norm₂_smul]
    refine (norm₂_le_norm₂.2 (normSq_le_of_norm_le fun i => ?_)).trans (norm₂_add_le _ _)
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Complex.norm_real]
    exact abs_le_abs_of_nonneg (Real.sqrt_nonneg _) (h i)
  have state := A.jointState_isState
    (isValid_purifiedOracle (isState_lawKet (unif (X → Y))) isUnitary_standardOracle) A.queries
  have purified := A.outcomeProb_purified (unif (X → Y)) standardOracle A.queries fun H r => R (A.output r) H
  simp only [prob]
  rw [← purified, databaseProb, jointState_compressed]
  generalize A.jointState (purifiedOracle (lawKet (unif (X → Y))) standardOracle) A.queries = Ψ at state
  simp only [norm₂_eq_sqrt] at h
  have := minkowski (fun _ => outcomeProb_nonneg _ _) (fun _ => outcomeProb_nonneg _ _) (fun _ => normSq_nonneg _)
    fun r => h (A.output r) fun H => Ψ (r, H)
  rw [← normSq_eq_sum_fst, state.normSq_eq, Real.sqrt_one, mul_one] at this
  rw [outcomeProb_eq_sum_fst Ψ, outcomeProb_eq_sum_fst (_ *ᵥ Ψ)]
  simpa only [one_kronecker_mulVec] using this

/-- **Zhandry's lemma.** Let the output claim at most `k` values of the function. If the claims are all true with probability `p`, and
all in the database with probability `p'`, then √p ≤ √p' + √(k/|Y|). -/
theorem sqrt_prob_claims_le (claims : Out → Database X Y) (E : Out → Prop) {k : ℕ} (hk : ∀ o, E o → (claims o).size ≤ k) :
    √((unif (X → Y)).ex fun H => A.prob (standardOracle H) fun o => E o ∧ ∀ x y, claims o x = some y → H x = y) ≤
      √(A.databaseProb fun o D => E o ∧ ∀ x y, claims o x = some y → D x = some y) + √(k / Fintype.card Y) := by
  refine A.sqrt_prob_le_of_compressTable (Real.sqrt_nonneg _) fun o ψ => ?_
  by_cases hE : E o
  · simp only [hE, true_and]
    exact (sqrt_outcomeProb_agrees_le (claims o) ψ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (Nat.cast_le.2 (hk o hE)) (Nat.cast_nonneg _))) (norm₂_nonneg ψ)))
  · simp only [hE, false_and, outcomeProb_false, Real.sqrt_zero, zero_add]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm₂_nonneg ψ)

/-- The same when the output names `k` cells but not their values, and wins if the values satisfy a relation whose sensitivity to
each cell is at most `p`. -/
theorem sqrt_prob_relation_le (R : Out → Database X Y → Prop) (cells : Out → Finset X) {k : ℕ} {p : ℝ}
    (hk : ∀ o, (cells o).card ≤ k) (inside : ∀ o, ∀ x ∈ cells o, ∀ D, cellSensitivity (R o) x D ≤ p)
    (outside : ∀ o, ∀ x ∉ cells o, ∀ D c, R o (update D x c) ↔ R o D) :
    √((unif (X → Y)).ex fun H => A.prob (standardOracle H) (R · (some ∘ H))) ≤ √(A.databaseProb R) + k * √(2 * p) := by
  refine A.sqrt_prob_le_of_compressTable (by positivity) fun o ψ => ?_
  have close := abs_sqrt_outcomeProb_compressTable_sub_le (P := R o) (p := fun x => if x ∈ cells o then p else 0)
    (fun x D => by
      split_ifs with hx
      exacts [inside o x hx D, by simp [cellSensitivity, outside o x hx]]) ψ
  have total : ∑ x, √(2 * if x ∈ cells o then p else 0) ≤ k * √(2 * p) := by
    rw [← sum_subset (subset_univ (cells o)) fun x _ hx => by simp [hx],
      sum_congr rfl fun x hx => by rw [ite_eq_left hx], sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hk o)) (Real.sqrt_nonneg _)
  linarith [(abs_le.1 close).1, mul_le_mul_of_nonneg_right total (norm₂_nonneg ψ)]

end QueryAlgorithm

end Shared.Quantum
