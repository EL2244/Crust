import ShiftConjugacy.Equivalences
/-!
# The dimension module as a direct limit

D_A is the direct limit of ℤ^n under v ↦ vA: every element is t^s v for a row v of integers (`exists_atLevel`), and
t^s v = 0 only if some power of A kills v (`eventually_zero_of_atLevel`). The positive cone comes from the rows v ≥ 0.
-/
namespace ShiftConjugacy
open Matrix Polynomial Filter
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℕ} {s : ℕ} {v w : ι → ℤ}

/-- The element t^s v of D_A, for a row `v` of integers. -/
def atLevel (A : Matrix ι ι ℕ) (s : ℕ) : (ι → ℤ) →+ DimensionModule A :=
  AddMonoidHom.mk' (fun v => Submodule.Quotient.mk fun i => X ^ s * (v i : ℤ[X])) fun v w => by
    rw [← Submodule.Quotient.mk_add]; congr 1; funext i; simp [mul_add]

theorem atLevel_apply : atLevel A s v = Submodule.Quotient.mk fun i => X ^ s * (v i : ℤ[X]) := rfl

theorem generator_eq (A : Matrix ι ι ℕ) (s : ℕ) (i : ι) : generator A s i = atLevel A s (Pi.single i 1) := by
  rw [generator, atLevel_apply]; congr 1; funext j; simp [Pi.single_apply]

theorem atLevel_eq_sum (A : Matrix ι ι ℕ) (s : ℕ) (v : ι → ℤ) : atLevel A s v = ∑ i, v i • generator A s i := by
  simp only [generator_eq, ← map_zsmul, ← map_sum]
  congr 1; funext j; simp [Pi.single_apply]

theorem atLevel_vecMul (A : Matrix ι ι ℕ) (s : ℕ) (v : κ → ℤ) (R : Matrix κ ι ℤ) :
    atLevel A s (v ᵥ* R) = ∑ i, v i • atLevel A s (R i) := by
  simp only [vecMul_eq_sum, map_sum, map_zsmul]

theorem X_pow_smul_atLevel (k : ℕ) : (X ^ k : ℤ[X]) • atLevel A s v = atLevel A (k + s) v := by
  rw [atLevel_apply, atLevel_apply, ← Submodule.Quotient.mk_smul]; congr 1; funext i; simp [pow_add, mul_assoc]

theorem mem_relations {p : ι → ℤ[X]} : p ∈ Submodule.span ℤ[X] (Set.range (presentation A).row) ↔
    ∃ c : ι → ℤ[X], ∀ j, p j = c j - X * ∑ i, c i * (A i j : ℤ[X]) := by
  refine (Submodule.mem_span_range_iff_exists_fun _).trans
    (exists_congr fun c => funext_iff.trans (forall_congr' fun j => ?_))
  rw [eq_comm]
  simp [presentation, Matrix.one_apply, mul_sub, Finset.mul_sum, mul_left_comm]

theorem atLevel_succ (A : Matrix ι ι ℕ) (s : ℕ) (v : ι → ℤ) : atLevel A s v = atLevel A (s + 1) (v ᵥ* toInt A) := by
  refine (Submodule.Quotient.eq _).2 (mem_relations.2 ⟨fun i => X ^ s * (v i : ℤ[X]), fun j => ?_⟩)
  simp [vecMul, dotProduct, Finset.mul_sum, pow_succ', mul_assoc]

/-- Division by t is multiplication by A. -/
theorem atLevel_add (A : Matrix ι ι ℕ) (s k : ℕ) (v : ι → ℤ) :
    atLevel A s v = atLevel A (s + k) (v ᵥ* toInt A ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ih, atLevel_succ, vecMul_vecMul, pow_succ, add_assoc]

/-- The defining relation e_i = t ∑ A_ij e_j. -/
theorem generator_succ (A : Matrix ι ι ℕ) (s : ℕ) (i : ι) : generator A s i = ∑ j, A i j • generator A (s + 1) j := by
  rw [generator_eq, atLevel_succ, atLevel_eq_sum]; simp

theorem atLevel_add_atLevel (s s' : ℕ) (v w : ι → ℤ) :
    atLevel A s v + atLevel A s' w = atLevel A (s + s') (v ᵥ* toInt A ^ s' + w ᵥ* toInt A ^ s) := by
  rw [map_add, ← atLevel_add, add_comm s, ← atLevel_add]

theorem exists_atLevel (d : DimensionModule A) : ∃ s v, d = atLevel A s v := by
  have add (d d' : DimensionModule A) :
      (∃ s v, d = atLevel A s v) → (∃ s v, d' = atLevel A s v) → ∃ s v, d + d' = atLevel A s v := by
    rintro ⟨s, v, rfl⟩ ⟨s', w, rfl⟩; exact ⟨_, _, atLevel_add_atLevel ..⟩
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ d
  rw [← Finset.univ_sum_single p, map_sum]
  refine Finset.sum_induction _ (fun d => ∃ s v, d = atLevel A s v) add ⟨0, 0, (map_zero _).symm⟩ fun i _ => ?_
  induction p i using Polynomial.induction_on' with
  | add p q hp hq => rw [Pi.single_add, map_add]; exact add _ _ hp hq
  | monomial s a =>
    refine ⟨s, Pi.single i a, congrArg Submodule.Quotient.mk (funext fun j => ?_)⟩
    simp [Pi.single_apply, ← C_mul_X_pow_eq_monomial, mul_comm]

theorem eventually_atLevel (d : DimensionModule A) : ∀ᶠ s in atTop, ∃ v, d = atLevel A s v := by
  obtain ⟨s, v, rfl⟩ := exists_atLevel d
  filter_upwards [eventually_ge_atTop s] with s' h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, atLevel_add ..⟩

/-- If t^s v = c (I - tA), then the coefficient of t^(s+k) in c is vA^k, which must vanish for large k. -/
theorem eventually_zero_of_atLevel (h : atLevel A s v = 0) : ∀ᶠ k : ℕ in atTop, v ᵥ* toInt A ^ k = 0 := by
  obtain ⟨c, hc⟩ := mem_relations.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
  have recursion (j : ι) : c j = C (v j) * X ^ s + X * ∑ i, c i * (A i j : ℤ[X]) := by
    rw [← sub_eq_iff_eq_add, ← hc, mul_comm]; simp
  have coeffs (n : ℕ) (j : ι) : (c j).coeff n = if s ≤ n then (v ᵥ* toInt A ^ (n - s)) j else 0 := by
    induction n generalizing j with
    | zero => rw [recursion, coeff_add, coeff_C_mul_X_pow, coeff_X_mul_zero]; simp [eq_comm]
    | succ n ih =>
      rw [recursion, coeff_add, coeff_C_mul_X_pow, coeff_X_mul, finsetSum_coeff]
      simp only [coeff_mul_natCast, ih]
      obtain lt | rfl | gt := lt_trichotomy s (n + 1)
      · rw [ite_eq_right lt.ne', ite_eq_left lt.le, Nat.sub_add_comm (by omega), pow_succ, ← vecMul_vecMul, zero_add]
        simp only [ite_eq_left (show s ≤ n by omega)]; rfl
      · simp
      · simp [gt.ne, gt.not_ge, show ¬ s ≤ n by omega]
  filter_upwards [eventually_all.2 fun j => eventually_gt_atTop (c j).natDegree] with k hk
  funext j
  simpa [coeffs] using coeff_eq_zero_of_natDegree_lt ((hk j).trans_le (k.le_add_left s))

theorem eventually_eq_of_atLevel {R R' : Matrix κ ι ℤ} (h : ∀ i, atLevel A s (R i) = atLevel A s (R' i)) :
    ∀ᶠ k : ℕ in atTop, R * toInt A ^ k = R' * toInt A ^ k := by
  filter_upwards [eventually_all.2 fun i => eventually_zero_of_atLevel (A := A) (s := s) (v := R i - R' i)
    (by rw [map_sub, h, sub_self])] with k hk
  funext i
  exact sub_eq_zero.1 ((sub_vecMul ..).symm.trans (hk i))

/-! ## The positive cone -/

theorem generator_mem_positiveCone (A : Matrix ι ι ℕ) (s : ℕ) (i : ι) : generator A s i ∈ positiveCone A :=
  AddSubmonoid.subset_closure ⟨s, i, rfl⟩

theorem atLevel_mem_positiveCone (h : ∀ i, 0 ≤ v i) : atLevel A s v ∈ positiveCone A := by
  rw [atLevel_eq_sum]
  refine sum_mem fun i _ => ?_
  rw [← Int.toNat_of_nonneg (h i), natCast_zsmul]
  exact nsmul_mem (generator_mem_positiveCone A s i) _

/-- A positive element is t^s v with v ≥ 0, for every large s. -/
theorem eventually_nonneg_of_mem_positiveCone {d : DimensionModule A} (h : d ∈ positiveCone A) :
    ∀ᶠ s in atTop, ∃ v, d = atLevel A s v ∧ ∀ i, 0 ≤ v i := by
  induction h using AddSubmonoid.closure_induction with
  | mem d h =>
    obtain ⟨s, i, rfl⟩ := h
    filter_upwards [eventually_ge_atTop s] with s' h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨(toInt A ^ k) i, by rw [generator_eq, atLevel_add A s k, single_one_vecMul]; rfl, (nonneg_toInt A).pow k i⟩
  | zero => exact .of_forall fun s => ⟨0, (map_zero _).symm, fun _ => le_rfl⟩
  | add d d' _ _ ih ih' =>
    filter_upwards [ih, ih'] with s ⟨v, e, hv⟩ ⟨w, e', hw⟩
    exact ⟨v + w, by rw [map_add, e, e'], fun i => add_nonneg (hv i) (hw i)⟩

end
end ShiftConjugacy
