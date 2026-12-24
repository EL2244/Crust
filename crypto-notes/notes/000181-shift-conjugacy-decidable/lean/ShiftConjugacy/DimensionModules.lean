import ShiftConjugacy.DimensionModules.Vectors
/-!
# Isomorphisms of dimension modules and their matrices

Every homomorphism D_A → D_B is v ↦ t^a vR for an integer matrix R. It is an isomorphism when R can be taken to be part
of a shift equivalence over ℤ, and an order isomorphism when this shift equivalence can be taken non-negative.
-/
namespace ShiftConjugacy
open Matrix Polynomial Filter
variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
variable {A : Matrix ι ι ℕ} {B : Matrix κ κ ℕ} {C : Matrix μ μ ℕ} {R R₁ : Matrix ι κ ℤ} {R' : Matrix κ μ ℤ}
  {S : Matrix κ ι ℤ} {a b l : ℕ} {f f' : DimensionModule A → DimensionModule B}
  {g : DimensionModule B → DimensionModule C} {φ : ModuleIso A B}

/-- The map `f` is v ↦ t^a vR. -/
def HasMatrix (f : DimensionModule A → DimensionModule B) (R : Matrix ι κ ℤ) (a : ℕ) : Prop :=
  ∀ s v, f (atLevel A s v) = atLevel B (s + a) (v ᵥ* R)

/-! ## Homomorphisms -/

theorem hasMatrix_id : HasMatrix (id : DimensionModule A → _) 1 0 := fun s v => by simp

theorem HasMatrix.generator (h : HasMatrix f R a) (s : ℕ) (i : ι) : f (generator A s i) = atLevel B (s + a) (R i) := by
  rw [generator_eq, h, single_one_vecMul]; rfl

theorem hasMatrix_of_generators (f : DimensionModule A →ₗ[ℤ[X]] DimensionModule B)
    (h : ∀ i, f (generator A 0 i) = atLevel B a (R i)) : HasMatrix f R a := fun s v => by
  rw [← X_pow_smul_atLevel, ← add_zero s, ← X_pow_smul_atLevel, map_smul, atLevel_eq_sum A, atLevel_vecMul]
  simp only [map_sum, map_zsmul, h, add_zero]

theorem HasMatrix.comp (h : HasMatrix f R a) (h' : HasMatrix g R' b) : HasMatrix (g ∘ f) (R * R') (a + b) :=
  fun s v => by rw [Function.comp_apply, h, h', vecMul_vecMul, add_assoc]

theorem HasMatrix.trans {ψ : ModuleIso B C} (h : HasMatrix φ R a) (h' : HasMatrix ψ R' b) :
    HasMatrix (φ.trans ψ) (R * R') (a + b) := h.comp h'

theorem HasMatrix.delay (h : HasMatrix f R a) (k : ℕ) : HasMatrix f (R * toInt B ^ k) (a + k) := fun s v => by
  rw [h, atLevel_add B _ k, vecMul_vecMul, add_assoc]

theorem HasMatrix.ext (h : HasMatrix f R a) (h' : HasMatrix f' R a) : f = f' := funext fun d => by
  obtain ⟨s, v, rfl⟩ := exists_atLevel d
  rw [h, h']

/-- A map determines its matrix up to multiplication by a power. -/
theorem HasMatrix.eventually_eq (h : HasMatrix f R a) (h' : HasMatrix f R₁ a) :
    ∀ᶠ k : ℕ in atTop, R * toInt B ^ k = R₁ * toInt B ^ k :=
  eventually_eq_of_atLevel fun i => (h.generator 0 i).symm.trans (h'.generator 0 i)

theorem HasMatrix.eq_up_to_powers (h : HasMatrix f R a) (h' : HasMatrix f R₁ b) (hR : toInt A * R = R * toInt B)
    (hR₁ : toInt A * R₁ = R₁ * toInt B) : ∃ i j : ℕ, toInt A ^ i * R = toInt A ^ j * R₁ := by
  obtain ⟨k, same⟩ := ((h.delay b).eventually_eq (add_comm a b ▸ h'.delay a)).exists
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← pow_add, ← pow_add, ← pow_intertwine hR, ← pow_intertwine hR₁] at same
  exact ⟨_, _, same⟩

/-- After multiplication by a power of B, the matrix of a map satisfies AR = RB. -/
theorem HasMatrix.eventually_intertwines (h : HasMatrix f R a) :
    ∀ᶠ k : ℕ in atTop, toInt A * (R * toInt B ^ k) = R * toInt B ^ k * toInt B := by
  have left : HasMatrix f (toInt A * R) (a + 1) := fun s v => by
    rw [atLevel_succ A, h, vecMul_vecMul, add_right_comm, add_assoc]
  filter_upwards [left.eventually_eq (h.delay 1)] with k e
  rw [← Matrix.mul_assoc, e, pow_one, Matrix.mul_assoc, Matrix.mul_assoc, pow_mul_comm']

/-- Conversely, if AR = RB then v ↦ t^a vR kills the rows of I - tA, so it is defined on D_A. -/
theorem exists_hom (h : toInt A * R = R * toInt B) (a : ℕ) :
    ∃ f : DimensionModule A →ₗ[ℤ[X]] DimensionModule B, HasMatrix f R a := by
  let F := Fintype.linearCombination ℤ[X] fun i => atLevel B a (R i)
  refine ⟨Submodule.liftQ _ F (Submodule.span_le.2 ?_), hasMatrix_of_generators _ fun i => ?_⟩
  · rintro _ ⟨i, rfl⟩
    have : atLevel B a (R i) = (X ^ 1 : ℤ[X]) • atLevel B a (toInt A i ᵥ* R) := by
      rw [X_pow_smul_atLevel, atLevel_succ B a, add_comm]; exact congrArg _ (congrFun h i).symm
    change ∑ j, presentation A i j • atLevel B a (R j) = 0
    simp only [presentation, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [this, atLevel_vecMul, sub_eq_zero]
    simp [Finset.smul_sum, mul_smul, Nat.cast_smul_eq_nsmul]
  · change ∑ j, (Pi.single i (X ^ 0) : ι → ℤ[X]) j • atLevel B a (R j) = _
    simp [Pi.single_apply]

/-! ## Isomorphisms -/

/-- A shift equivalence over ℤ gives an isomorphism. -/
theorem IsShiftEquivalence.exists_iso (h : IsShiftEquivalence (toInt A) (toInt B) R S l) (a : ℕ) :
    ∃ φ : ModuleIso A B, HasMatrix φ R a ∧ HasMatrix φ.symm (S * toInt A ^ a) l := by
  replace h := (IsShiftEquivalence.pow (toInt A) 0 a).trans h
  rw [pow_zero, Matrix.one_mul, zero_add] at h
  obtain ⟨f, hf⟩ := exists_hom h.AR a
  obtain ⟨g, hg⟩ := exists_hom h.BS l
  have gf : g ∘ f = id := (hf.comp hg).ext (by simpa [h.RS] using (hasMatrix_id (A := A)).delay (a + l))
  have fg : f ∘ g = id := (hg.comp hf).ext (by simpa [h.SR, add_comm l] using (hasMatrix_id (A := B)).delay (a + l))
  exact ⟨{ f with invFun := g, left_inv := congrFun gf, right_inv := congrFun fg }, hf, hg⟩

theorem HasMatrix.eventually_inverse (h : HasMatrix φ R a) (h' : HasMatrix φ.symm S b) :
    ∀ᶠ k : ℕ in atTop, R * toInt B ^ k * (S * toInt A ^ k) = toInt A ^ (a + b + k + k) := by
  have one : HasMatrix id (R * S) (a + b) := fun s v => by simpa using h.comp h' s v
  filter_upwards [one.eventually_eq (R₁ := toInt A ^ (a + b)) (by simpa using (hasMatrix_id (A := A)).delay (a + b)),
    h'.eventually_intertwines] with k e e'
  rw [Matrix.mul_assoc, pow_intertwine e', ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← pow_add, ← pow_add]

/-- Matrices for an isomorphism and its inverse become a shift equivalence when they are multiplied by a power. -/
theorem HasMatrix.exists_shiftEquivalence (h : HasMatrix φ R a) (h' : HasMatrix φ.symm S b) :
    ∃ k l : ℕ, IsShiftEquivalence (toInt A) (toInt B) (R * toInt B ^ k) (S * toInt A ^ k) l := by
  obtain ⟨k, AR, BS, RS, SR⟩ := (h.eventually_intertwines.and (h'.eventually_intertwines.and
    ((h.eventually_inverse h').and (h'.eventually_inverse (φ := φ.symm) h)))).exists
  exact ⟨k, _, AR, BS, RS, add_comm a b ▸ SR⟩

theorem exists_hasMatrix (φ : ModuleIso A B) : ∃ R a, HasMatrix φ R a := by
  obtain ⟨a, h⟩ := (eventually_all.2 fun i => eventually_atLevel (φ (generator A 0 i))).exists
  choose R h using h
  exact ⟨R, a, hasMatrix_of_generators φ.toLinearMap h⟩

theorem HasMatrix.exists_equivalence (h : HasMatrix φ R a) :
    ∃ k : ℕ, IsEquivalence (toInt A) (toInt B) (R * toInt B ^ k) := by
  obtain ⟨S, b, h'⟩ := exists_hasMatrix φ.symm
  obtain ⟨k, l, e⟩ := h.exists_shiftEquivalence h'
  exact ⟨k, _, l, e⟩

/-- **An isomorphism comes from a shift equivalence over ℤ.** -/
theorem exists_matrix_of_iso (φ : ModuleIso A B) : ∃ R a, HasMatrix φ R a ∧ IsEquivalence (toInt A) (toInt B) R :=
  let ⟨_, _, h⟩ := exists_hasMatrix φ
  let ⟨k, e⟩ := h.exists_equivalence
  ⟨_, _, h.delay k, e⟩

/-! ## Order isomorphisms -/

theorem IsOrderIso.symm (h : IsOrderIso φ) : IsOrderIso φ.symm := fun v => by simpa using (h (φ.symm v)).symm

theorem IsOrderIso.trans {ψ : ModuleIso B C} (h : IsOrderIso φ) (h' : IsOrderIso ψ) : IsOrderIso (φ.trans ψ) :=
  fun v => (h' (φ v)).trans (h v)

theorem HasMatrix.mem_positiveCone (h : HasMatrix f R a) (hR : Nonneg R) {d : DimensionModule A}
    (hd : d ∈ positiveCone A) : f d ∈ positiveCone B := by
  obtain ⟨s, v, rfl, hv⟩ := (eventually_nonneg_of_mem_positiveCone hd).exists
  rw [h]
  exact atLevel_mem_positiveCone fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hR i j)

theorem IsOrderIso.exists_nonneg (h : IsOrderIso φ) : ∃ R a, HasMatrix φ R a ∧ Nonneg R := by
  obtain ⟨a, h⟩ := (eventually_all.2 fun i =>
    eventually_nonneg_of_mem_positiveCone ((h _).2 (generator_mem_positiveCone A 0 i))).exists
  choose R h nonneg using h
  exact ⟨R, a, hasMatrix_of_generators φ.toLinearMap h, nonneg⟩

/-- **An order isomorphism comes from a shift equivalence.** -/
theorem IsOrderIso.exists_matrix (h : IsOrderIso φ) :
    ∃ R a, HasMatrix φ R a ∧ IsPositiveEquivalence (toInt A) (toInt B) R := by
  obtain ⟨R, a, hR, R_nonneg⟩ := h.exists_nonneg
  obtain ⟨S, b, hS, S_nonneg⟩ := h.symm.exists_nonneg
  obtain ⟨k, l, e⟩ := hR.exists_shiftEquivalence hS
  exact ⟨_, _, hR.delay k, _, l, e, R_nonneg.mul ((nonneg_toInt B).pow k), S_nonneg.mul ((nonneg_toInt A).pow k)⟩

/-- **A shift equivalence gives an order isomorphism**, for any power of t. -/
theorem IsPositiveEquivalence.exists_orderIso (h : IsPositiveEquivalence (toInt A) (toInt B) R) (a : ℕ) :
    ∃ φ : ModuleIso A B, IsOrderIso φ ∧ HasMatrix φ R a := by
  obtain ⟨S, l, e, hR, hS⟩ := h
  obtain ⟨φ, hφ, hψ⟩ := e.exists_iso a
  exact ⟨φ, fun v => ⟨fun h => by simpa using hψ.mem_positiveCone (hS.mul ((nonneg_toInt A).pow a)) h,
    hφ.mem_positiveCone hR⟩, hφ⟩

/-! ## Polynomial matrices -/

/-- In D_B, division by t is multiplication by B. So a polynomial matrix is a power of t times an integer matrix. -/
def integerForm (B : Matrix κ κ ℤ) (R : List (Matrix ι κ ℤ)) : Matrix ι κ ℤ :=
  ∑ s ∈ Finset.range R.length, R.getD s 0 * B ^ (R.length - s)

open Finset in
theorem Represents.hasMatrix {R : List (Matrix ι κ ℤ)} (h : Represents R φ) :
    HasMatrix φ (integerForm (toInt B) R) R.length := by
  refine hasMatrix_of_generators φ.toLinearMap fun i => (h i).trans ?_
  have row (f : ℕ → Matrix ι κ ℤ) : (∑ s ∈ range R.length, f s) i = ∑ s ∈ range R.length, f s i :=
    Finset.sum_apply i _ f
  rw [integerForm, row, map_sum, sum_range]
  refine sum_congr rfl fun s _ => ?_
  rw [← atLevel_eq_sum, atLevel_add B s (R.length - s), Nat.add_sub_cancel' s.2.le, mul_apply_eq_vecMul]
  simp

/-- Some polynomial matrix represents every isomorphism, so the algorithm of Theorem 3.1(a) applies to all of them. -/
theorem exists_represents (φ : ModuleIso A B) : ∃ R, Represents R φ := by
  obtain ⟨R, a, h⟩ := exists_hasMatrix φ
  refine ⟨(List.range (a + 1)).map fun s => if s = a then R else 0, fun i => ?_⟩
  rw [Fintype.sum_eq_single ⟨a, by simp⟩ fun s ne => by simp [Fin.val_ne_of_ne ne]]
  simp [h.generator, atLevel_eq_sum]

end ShiftConjugacy
