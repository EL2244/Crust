import Mathlib
import Shared.Algebra.Codes.Dual

/-! # Reed–Solomon codes

Their dimension, distance, dual distance and products, and the key equation of the Berlekamp–Welch decoder. -/

open Finset Matrix Polynomial

namespace LinearCode

variable {F ι : Type*} [Field F] {α : ι → F} {k l : ℕ}

theorem pow_mem_reedSolomon {j : ℕ} (h : j < k) : (fun i => α i ^ j) ∈ reedSolomon α k :=
  row_mem_ofGenerator _ (⟨j, h⟩ : Fin k)

theorem reedSolomon_le {C : LinearCode F ι} : reedSolomon α k ≤ C ↔ ∀ j < k, (fun i => α i ^ j) ∈ C :=
  ofGenerator_le.trans ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩

theorem reedSolomon_mono (h : k ≤ l) : reedSolomon α k ≤ reedSolomon α l :=
  reedSolomon_le.2 fun _ hj => pow_mem_reedSolomon (hj.trans_le h)

@[simp] theorem reedSolomon_zero : reedSolomon α 0 = ⊥ := bot_unique (reedSolomon_le.2 fun _ h => absurd h (Nat.not_lt_zero _))

theorem eval_mem_reedSolomon {p : F[X]} (hp : p.natDegree < k) : (fun i => p.eval (α i)) ∈ reedSolomon α k := by
  have : (fun i => p.eval (α i)) = ∑ j ∈ range k, p.coeff j • fun i => α i ^ j := by
    ext i; simp [eval_eq_sum_range' hp]
  rw [this]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (pow_mem_reedSolomon (mem_range.1 hj))

/-- The codewords are the values of the polynomials of degree at most `k`. -/
theorem mem_reedSolomon_succ {c : ι → F} :
    c ∈ reedSolomon α (k + 1) ↔ ∃ p : F[X], p.natDegree ≤ k ∧ c = fun i => p.eval (α i) := by
  refine ⟨fun h => ?_, fun ⟨p, hp, e⟩ => e ▸ eval_mem_reedSolomon (Nat.lt_succ_of_le hp)⟩
  obtain ⟨x, rfl⟩ := mem_ofGenerator.1 h
  refine ⟨∑ j : Fin (k + 1), monomial j (x j),
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.2), ?_⟩
  ext i
  rw [← coe_evalRingHom, map_sum]
  simp [vecMul, dotProduct]

/-- The codewords are the values of the polynomials of degree less than `k`. -/
theorem mem_reedSolomon {c : ι → F} : c ∈ reedSolomon α k ↔ ∃ p : F[X], p.degree < k ∧ c = fun i => p.eval (α i) := by
  constructor
  · intro h
    cases k with
    | zero => exact ⟨0, by simp, by rw [reedSolomon_zero, Submodule.mem_bot] at h; ext i; simp [h]⟩
    | succ k =>
      obtain ⟨p, hp, e⟩ := mem_reedSolomon_succ.1 h
      exact ⟨p, degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le hp)), e⟩
  · rintro ⟨p, hp, rfl⟩
    by_cases h0 : p = 0
    · simp only [h0, eval_zero]; exact Submodule.zero_mem _
    · exact eval_mem_reedSolomon ((natDegree_lt_iff_degree_lt h0).2 hp)

/-- Degrees add under coordinatewise products. -/
theorem mul_mem_reedSolomon {c d : ι → F} (hc : c ∈ reedSolomon α (k + 1)) (hd : d ∈ reedSolomon α l) :
    c * d ∈ reedSolomon α (k + l) := by
  cases l with
  | zero => rw [reedSolomon_zero, Submodule.mem_bot] at hd; rw [hd, mul_zero]; exact Submodule.zero_mem _
  | succ l =>
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon_succ.1 hc
    obtain ⟨q, hq, rfl⟩ := mem_reedSolomon_succ.1 hd
    exact (mem_reedSolomon_succ (k := k + l)).2 ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), by ext i; simp⟩

theorem schur_reedSolomon : (reedSolomon α (k + 1)).schur (reedSolomon α (l + 1)) = reedSolomon α (k + l + 1) := by
  refine le_antisymm (Submodule.mul_le.2 fun c hc d hd => mul_mem_reedSolomon (k := k) (l := l + 1) hc hd)
    (reedSolomon_le.2 fun j hj => ?_)
  have : (fun i => α i ^ j) = (fun i => α i ^ min j k) * fun i => α i ^ (j - k) := by
    ext i; rw [Pi.mul_apply, ← pow_add]; congr 1; omega
  rw [this]
  exact Submodule.mul_mem_mul (pow_mem_reedSolomon (by omega)) (pow_mem_reedSolomon (by omega))

theorem restrict_reedSolomon {κ : Type*} (f : κ → ι) : (reedSolomon α k).restrict f = reedSolomon (α ∘ f) k :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 (reedSolomon_le.2 fun _ hj => pow_mem_reedSolomon (α := α ∘ f) hj))
    (reedSolomon_le.2 fun _ hj => ⟨_, pow_mem_reedSolomon hj, rfl⟩)

/-- A codeword with `k` zeros is zero. -/
theorem eq_zero_of_mem_reedSolomon (hα : Function.Injective α) {c : ι → F} (hc : c ∈ reedSolomon α k) {T : Finset ι}
    (hT : k ≤ #T) (h0 : ∀ i ∈ T, c i = 0) : c = 0 := by
  classical
  cases k with
  | zero => rwa [reedSolomon_zero, Submodule.mem_bot] at hc
  | succ k =>
    obtain ⟨p, hp, rfl⟩ := mem_reedSolomon_succ.1 hc
    have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (T.image α) (forall_mem_image.2 h0)
      (by rw [card_image_of_injective _ hα]; omega)
    ext i; simp [this]

variable [Fintype ι]

/-- The distance of a Reed–Solomon code is `n - k + 1`, the most that Singleton's bound allows. -/
theorem distanceAtLeast_reedSolomon [DecidableEq F] (hα : Function.Injective α) (k : ℕ) :
    (reedSolomon α k).DistanceAtLeast (Fintype.card ι - k + 1) := by
  intro c hc h0
  have h1 : #{i | c i = 0} < k := Nat.lt_of_not_le fun h =>
    h0 (eq_zero_of_mem_reedSolomon hα hc h fun i hi => (mem_filter.1 hi).2)
  have h2 := card_zero_add_hammingNorm c
  have : (Fintype.card ι + 1 : ℝ) ≤ hammingNorm c + k := by exact_mod_cast (by omega : Fintype.card ι + 1 ≤ hammingNorm c + k)
  linarith

theorem dim_reedSolomon (hα : Function.Injective α) (hk : k ≤ Fintype.card ι) : (reedSolomon α k).dim = k := by
  refine (dim_ofGenerator fun x hx => funext fun j => ?_).trans (Fintype.card_fin k)
  have hdeg : (∑ j : Fin k, monomial j (x j)).natDegree ≤ k - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by have := j.2; omega)
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (∑ j : Fin k, monomial j (x j)) hα
    (fun i => by rw [← coe_evalRingHom, map_sum]; simpa [vecMul, dotProduct] using congrFun hx i) (by have := j.2; omega)
  simpa [coeff_monomial, Fin.val_inj] using congrArg (coeff · j) hp

/-- Interpolation: with as many coefficients as points, every word is a codeword. -/
theorem reedSolomon_eq_top (hα : Function.Injective α) (hk : Fintype.card ι ≤ k) : reedSolomon α k = ⊤ :=
  top_unique ((Submodule.eq_top_of_finrank_eq
    ((dim_reedSolomon hα le_rfl).trans (Module.finrank_fintype_fun_eq_card F).symm)).ge.trans (reedSolomon_mono hk))

omit [Fintype ι] in
/-- The codewords take all values on any `k` positions. -/
theorem exists_mem_reedSolomon_agree (hα : Function.Injective α) {T : Finset ι} (hT : #T ≤ k) (y : ι → F) :
    ∃ c ∈ reedSolomon α k, ∀ i ∈ T, c i = y i := by
  have h := (restrict_reedSolomon (α := α) (k := k) (Subtype.val : T → ι)).trans
    (reedSolomon_eq_top (hα.comp Subtype.val_injective) (by rwa [Fintype.card_coe]))
  obtain ⟨c, hc, e⟩ := mem_restrict.1 (h.ge (Submodule.mem_top (x := y ∘ Subtype.val)))
  exact ⟨c, hc, fun i hi => congrFun e ⟨i, hi⟩⟩

theorem distanceAtLeast_dual_reedSolomon [DecidableEq F] (hα : Function.Injective α) (k : ℕ) :
    (reedSolomon α k).dual.DistanceAtLeast (k + 1) :=
  (dual_distanceAtLeast_iff _ k).2 fun _ hT => exists_mem_reedSolomon_agree hα hT

theorem mem_dual_reedSolomon {x : ι → F} : x ∈ (reedSolomon α k).dual ↔ ∀ j < k, ∑ i, α i ^ j * x i = 0 := by
  rw [reedSolomon, dual_ofGenerator, mem_ofParityCheck, funext_iff]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩

/-- Any `k` columns of a Vandermonde matrix with `k` rows are independent. -/
theorem eq_zero_of_power_sums [DecidableEq F] (hα : Function.Injective α) {x : ι → F} (hw : hammingNorm x ≤ k)
    (h : ∀ j < k, ∑ i, α i ^ j * x i = 0) : x = 0 :=
  distanceAtLeast_succ_iff.1 (distanceAtLeast_dual_reedSolomon hα k) x (mem_dual_reedSolomon.2 h) hw

/-! ## The Berlekamp–Welch decoder

Given a word `y` within distance `e` of the values of a polynomial `p` of degree at most `k`, the decoder solves the linear
equations `N(α i) = y i · E(α i)` for polynomials `E ≠ 0` and `N` of degrees at most `e` and `e + k`, and returns `N / E`. -/

variable [DecidableEq F] {e : ℕ} {y : ι → F} {p : F[X]}

/-- The equations have a solution: let `E` vanish at the errors. -/
theorem berlekampWelch_exists (hp : p.natDegree ≤ k) (hy : hammingDist y (fun i => p.eval (α i)) ≤ e) :
    ∃ E N : F[X], E.Monic ∧ E.natDegree ≤ e ∧ N.natDegree ≤ e + k ∧ ∀ i, N.eval (α i) = y i * E.eval (α i) := by
  have hE : (∏ i with y i ≠ p.eval (α i), (X - C (α i))).natDegree ≤ e :=
    (natDegree_prod_le _ _).trans (by simpa [hammingDist] using hy)
  refine ⟨_, _ * p, monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _, hE, natDegree_mul_le.trans (Nat.add_le_add hE hp),
    fun i => ?_⟩
  by_cases h : y i = p.eval (α i)
  · rw [eval_mul, h, mul_comm]
  · rw [eval_mul, eval_prod, prod_eq_zero (i := i) (by simpa using h) (by simp), zero_mul, mul_zero]

/-- If `2 e + k < n`, then every solution has `N = E p`. -/
theorem berlekampWelch_unique (hα : Function.Injective α) (hn : 2 * e + k < Fintype.card ι) (hp : p.natDegree ≤ k)
    (hy : hammingDist y (fun i => p.eval (α i)) ≤ e) {E N : F[X]} (hE : E.natDegree ≤ e) (hN : N.natDegree ≤ e + k)
    (h : ∀ i, N.eval (α i) = y i * E.eval (α i)) : N = E * p := by
  have hcard := card_agree_add_hammingDist y fun i => p.eval (α i)
  have hdeg : (E * p).natDegree ≤ _ := natDegree_mul_le
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (image α {i | y i = p.eval (α i)})
    (forall_mem_image.2 fun i hi => by rw [h, (mem_filter.1 hi).2, eval_mul, mul_comm]) ?_
  rw [card_image_of_injective _ hα]
  omega

end LinearCode
