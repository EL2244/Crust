import PlantedClique.Gaussians.Averages
import PlantedClique.Gaussians.Frames
import Shared.LinearAlgebra.OperatorNormBounds

/-!
# Tame vectors

A reduction can apply any linear map of norm at most 1 to the spike `σ x ⊗ ⋯ ⊗ x` of an instance, without knowing the
secret `x`. A random vector is tame if it can be made in this way. Its *weight* is the signal-to-noise ratio that this
takes, divided by the threshold.

Weights behave like lengths: they add in sums and multiply in tensor products. But a uniform unit vector of dimension
`d` has a weight of only about `d ^ (-1 / 4)`. This is the fourth root of Section 3.4. The paper builds its linear maps
in one piece, in the proofs of Lemmas 14.8(c) and 14.10. Here they are put together by the rules of this file.
-/

noncomputable section

namespace PlantedClique.Pca

open Finset Matrix MeasureTheory
open scoped Kronecker

variable {I J ι α : Type} [MeasurableSpace α] {n j j' : ℕ} {Λ Λ' : ℝ}

/-! ## Tensor powers -/

/-- The tensor power `x ⊗ ⋯ ⊗ x`, as an array with `d` indices or *legs*. -/
def tensorPower (d : ℕ) (x : I → ℝ) (c : Fin d → I) : ℝ := ∏ l, x (c l)

@[fun_prop] theorem measurable_tensorPower (d : ℕ) {x : α → I → ℝ} (hx : Measurable x) :
    Measurable fun a => tensorPower d (x a) := by
  unfold tensorPower; fun_prop

variable [Fintype I] [Fintype J] [Fintype ι]

theorem tensorPower_dotProduct (d : ℕ) (x y : I → ℝ) : tensorPower d x ⬝ᵥ tensorPower d y = (x ⬝ᵥ y) ^ d := by
  simp only [dotProduct, tensorPower, Fintype.sum_pow, prod_mul_distrib]

theorem l2Norm_tensorPower (d : ℕ) (x : I → ℝ) : l2Norm (tensorPower d x) = l2Norm x ^ d := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), pow_right_comm]
  simp only [← dotProduct_self_eq_l2Norm_sq, tensorPower_dotProduct]

theorem l2Norm_tensorPower_unit (d : ℕ) {x : I → ℝ} (hx : x ⬝ᵥ x = 1) : l2Norm (tensorPower d x) = 1 := by
  rw [l2Norm_tensorPower, l2Norm_eq_one_iff.2 hx, one_pow]

/-! ## Linear maps on tensors -/

/-- A linear map on the tensors that have `j` pairs of legs. -/
abbrev OnLegs (I : Type) (n j : ℕ) : Type := Matrix I (Fin (2 * j) → Fin n) ℝ

/-- Two maps can be applied to separate legs. -/
private theorem exists_join (I J : Type) [Fintype I] [Fintype J] (n j j' : ℕ) :
    ∃ join : OnLegs I n j × OnLegs J n j' → OnLegs (I × J) n (j + j'), Measurable join ∧ ∀ a,
      (join a).opNorm ≤ a.1.opNorm * a.2.opNorm ∧
      ∀ x, join a *ᵥ tensorPower _ x = fun i => (a.1 *ᵥ tensorPower _ x) i.1 * (a.2 *ᵥ tensorPower _ x) i.2 := by
  obtain ⟨e, split⟩ : ∃ e : (Fin (2 * j) → Fin n) × (Fin (2 * j') → Fin n) ≃ (Fin (2 * (j + j')) → Fin n),
      ∀ x c, tensorPower _ x (e c) = tensorPower _ x c.1 * tensorPower _ x c.2 := by
    rw [mul_add]
    exact ⟨Fin.appendEquiv _ _, fun x c => by simp [tensorPower, Fin.prod_univ_add]⟩
  refine ⟨fun a => (a.1 ⊗ₖ a.2).submatrix id e.symm, ?_, fun a => ⟨?_, fun x => funext fun i => ?_⟩⟩
  · exact measurable_of_entries fun i c =>
      (measurable_entry measurable_fst i.1 _).fun_mul (measurable_entry measurable_snd i.2 _)
  · exact (opNorm_submatrix_le _ Function.injective_id e.symm.injective).trans_eq (opNorm_kronecker _ _)
  · simp only [mulVec, dotProduct, ← e.sum_comp, submatrix_apply, e.symm_apply_apply, split, Fintype.sum_prod_type,
      sum_mul_sum]
    exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => mul_mul_mul_comm _ _ _ _

/-- One map can be applied to each of `d` groups of legs. -/
private theorem exists_power (I : Type) [Fintype I] (n j d : ℕ) :
    ∃ g : OnLegs I n j → OnLegs (Fin d → I) n (d * j), Measurable g ∧ ∀ a,
      (g a).opNorm ≤ a.opNorm ^ d ∧ ∀ x, g a *ᵥ tensorPower _ x = tensorPower d (a *ᵥ tensorPower _ x) := by
  induction d with
  | zero =>
    rw [zero_mul]
    exact ⟨fun _ => vecMulVec (fun _ => 1) fun _ => 1, measurable_const, fun a =>
      ⟨by simp [opNorm_vecMulVec, l2Norm_const],
        fun x => funext fun c => by simp [Matrix.mulVec, dotProduct, tensorPower, vecMulVec_apply]⟩⟩
  | succ d ih =>
    obtain ⟨g, _, powers⟩ := ih
    obtain ⟨join, _, joins⟩ := exists_join (Fin d → I) I n (d * j) j
    have injective : Function.Injective fun c : Fin (d + 1) → I => (Fin.tail c, c 0) :=
      Prod.swap_injective.comp (Fin.consEquiv fun _ => I).symm.injective
    have measurable : Measurable fun a => join (g a, a) := by fun_prop
    rw [add_one_mul]
    refine ⟨fun a => (join (g a, a)).submatrix (fun c => (Fin.tail c, c 0)) id,
      measurable_of_entries fun _ _ => measurable_entry measurable _ _, fun a => ⟨?_, fun x => ?_⟩⟩
    · grw [opNorm_submatrix_le _ injective Function.injective_id, (joins _).1, (powers a).1, pow_succ]
    · refine funext fun c => (congrFun ((joins (g a, a)).2 x) (Fin.tail c, c 0)).trans ?_
      rw [(powers a).2, mul_comm]
      exact (Fin.prod_univ_succ fun l => (a *ᵥ tensorPower _ x) (c l)).symm

/-- Two legs can be contracted, at the norm `√n`. -/
private theorem exists_contraction (n : ℕ) :
    ∃ a : OnLegs Unit n 1, a.opNorm ≤ √n ∧ ∀ x, (a *ᵥ tensorPower _ x) () = x ⬝ᵥ x := by
  let identity : (Fin 2 → Fin n) → ℝ := ∑ v, tensorPower 2 (Pi.single v 1)
  have contracts (x : Fin n → ℝ) : identity ⬝ᵥ tensorPower 2 x = x ⬝ᵥ x := by
    simp only [identity, sum_dotProduct, tensorPower_dotProduct, single_dotProduct, one_mul, sq]
    rfl
  have length : identity ⬝ᵥ identity = n := (dotProduct_sum _ _ _).trans (by simp [contracts])
  clear_value identity
  refine ⟨.of fun _ => identity, (opNorm_le_frobeniusNorm _).trans_eq ?_, contracts⟩
  simp [frobeniusNorm_def, ← length, dotProduct, sq]

/-- Several matrices, one below the other. -/
private def stack (a : ι → Matrix I J ℝ) : Matrix (ι × I) J ℝ := of fun i => a i.1 i.2

private theorem opNorm_stack_le {a : ι → Matrix I J ℝ} {b : ℝ} (h : ∀ u, (a u).opNorm ≤ b) :
    (stack a).opNorm ≤ Fintype.card ι * b := by
  refine (opNorm_le_bound (sum_nonneg fun u (_ : u ∈ univ) => (a u).opNorm_nonneg) fun v => ?_).trans
    ((sum_le_sum fun u _ => h u).trans (by simp))
  calc _ = l2Norm fun u => l2Norm (a u *ᵥ v) := by
        rw [← sq_eq_sq₀ (by positivity) (by positivity), l2Norm_sq_prod, l2Norm_sq_real]
        rfl
    _ ≤ ∑ u, l2Norm (a u *ᵥ v) := (l2Norm_le_sum_norm _).trans (by simp [abs_of_nonneg])
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun u _ => l2Norm_mulVec_le _ _

/-! ## Tame vectors and their rules -/

/-- **Definition 14.7, with parameters.** A random vector is tame, with weight `Λ` and `P = 2 j` legs, if it is
distributed as `A (x ⊗ ⋯ ⊗ x)` for every unit vector `x` of `ℝⁿ`, where `A` is a random linear map of norm at most
`Λ n ^ (P / 4)`. The paper fixes `P` and asks for a weight of `O(n)`. It takes `x` uniform, which comes to the same
after a uniform rotation. -/
def Tame (n j : ℕ) (Λ : ℝ) (μ : Random (I → ℝ)) : Prop :=
  ∃ A : Random (Matrix I (Fin (2 * j) → Fin n) ℝ), (∀ᵐ a ∂A.toMeasure, a.opNorm ≤ Λ * √n ^ j) ∧
    ∀ x, x ⬝ᵥ x = 1 → μ = A.map (· *ᵥ tensorPower (2 * j) x)

namespace Tame

variable {μ μ' : Random (I → ℝ)} {ν : Random (J → ℝ)}

/-- The random map may be given as a function of some coins. -/
theorem of_coins (coins : Random α) (A : α → OnLegs I n j) (measurable : Measurable A)
    (small : ∀ᵐ ω ∂coins.toMeasure, (A ω).opNorm ≤ Λ * √n ^ j)
    (same : ∀ x, x ⬝ᵥ x = 1 → μ = coins.map (A · *ᵥ tensorPower _ x)) : Tame n j Λ μ :=
  ⟨coins.map A, (Random.ae_map measurable).2 small, fun x hx => by rw [same x hx, coins.map_map measurable]⟩

/-- A known vector needs no legs, and its weight is its length. -/
protected theorem pure (c : I → ℝ) : Tame n 0 (l2Norm c) (.pure c) := by
  refine of_coins (.pure ()) (fun _ => vecMulVec c fun _ => 1) measurable_const (ae_of_all _ fun _ => ?_) fun x _ => ?_
  · simp [opNorm_vecMulVec, l2Norm_const]
  · rw [Random.map, Random.bind_const]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, tensorPower, vecMulVec_apply])

/-- A uniform unit vector of dimension `n ^ (2 j)` or more is the image of `x ⊗ ⋯ ⊗ x` under a uniform isometry. -/
protected theorem sphere (large : n ^ (2 * j) ≤ Fintype.card I) (hn : 0 < n) : Tame n j (1 / √n ^ j) (sphere I) := by
  classical
  have tall : Fintype.card (Fin (2 * j) → Fin n) ≤ Fintype.card I := by simpa using large
  refine ⟨frame _ _, (ae_frame tall).mono fun U isometry => (opNorm_le_one_of_isometry isometry).trans_eq ?_,
    fun x hx => (frame_map_mulVec tall (l2Norm_tensorPower_unit _ hx)).symm⟩
  field_simp

/-- A linear map multiplies the weight by at most its norm. -/
theorem mulVec (h : Tame n j Λ μ) {B : Matrix J I ℝ} {b : ℝ} (hB : B.opNorm ≤ b) :
    Tame n j (b * Λ) (μ.map (B *ᵥ ·)) := by
  obtain ⟨A, small, same⟩ := h
  refine of_coins A (B * ·) (by fun_prop) (small.mono fun a ha => mul_assoc b _ _ ▸ opNorm_mul_le_of_le hB ha)
    fun x hx => ?_
  rw [same x hx, A.map_map]
  simp only [mulVec_mulVec]

/-- Scaling a tame vector scales its weight. -/
theorem smul (h : Tame n j Λ μ) (c : ℝ) : Tame n j (|c| * Λ) (μ.map (c • ·)) := by
  classical
  simpa only [smul_mulVec, one_mulVec] using
    h.mulVec ((opNorm_real_smul c 1).trans_le (mul_le_of_le_one_right (abs_nonneg c) opNorm_one_le))

/-- Some of the entries, in any order. -/
theorem reindex (h : Tame n j Λ μ) {e : J → I} (he : Function.Injective e) :
    Tame n j Λ (μ.map fun v i => v (e i)) := by
  classical
  have select (v : I → ℝ) : (1 : Matrix I I ℝ).submatrix e id *ᵥ v = fun i => v (e i) :=
    funext fun i => congrFun (one_mulVec v) (e i)
  simpa only [select, one_mul] using h.mulVec ((opNorm_submatrix_le 1 he Function.injective_id).trans opNorm_one_le)

/-- Spare legs are contracted in pairs. This costs exactly what the threshold gains from them. -/
theorem mono (h : Tame n j Λ μ) (hj : j ≤ j') (hΛ : Λ ≤ Λ') : Tame n j' Λ' μ := by
  induction j', hj using Nat.le_induction with
  | base => exact h.imp fun A ⟨small, same⟩ => ⟨small.mono fun a ha => ha.trans (by gcongr), same⟩
  | succ j' _ ih =>
    obtain ⟨A, small, same⟩ := ih
    obtain ⟨join, measurable, joins⟩ := exists_join I Unit n j' 1
    obtain ⟨contract, norm, contracts⟩ := exists_contraction n
    -- Apply the old map to the old legs, and contract the two new ones, which gives the factor `⟨x, x⟩ = 1`.
    have padded : Tame n (j' + 1) Λ' (μ.map fun v (i : I × Unit) => v i.1) := by
      refine of_coins A (fun a => join (a, contract)) (by fun_prop) (small.mono fun a ha => ?_) fun x hx => ?_
      · grw [(joins _).1, norm, ha, pow_succ, mul_assoc]
      · rw [same x hx, A.map_map]
        simp only [(joins _).2, contracts, hx, mul_one]
    simpa (disch := fun_prop) only [Random.map_map, Random.map_id] using
      padded.reindex (e := fun i => (i, ())) fun _ _ => congrArg Prod.fst

/-- The sum of independent tame vectors. -/
theorem add (h : Tame n j Λ μ) (h' : Tame n j Λ' μ') : Tame n j (Λ + Λ') (μ.bind fun v => μ'.map (v + ·)) := by
  obtain ⟨A, small, same⟩ := h
  obtain ⟨A', small', same'⟩ := h'
  refine of_coins (A.prod A') (fun a => a.1 + a.2) (by fun_prop)
    ((Random.ae_prod small small').mono fun a ha => by linarith [opNorm_add_le a.1 a.2, ha.1, ha.2]) fun x hx => ?_
  simp only [same x hx, same' x hx, add_mulVec]
  flatten

/-- The tensor product of independent tame vectors. -/
theorem tensor (h : Tame n j Λ μ) (h' : Tame n j' Λ' ν) :
    Tame n (j + j') (Λ * Λ') (μ.bind fun v => ν.map fun w (i : I × J) => v i.1 * w i.2) := by
  obtain ⟨A, small, same⟩ := h
  obtain ⟨A', small', same'⟩ := h'
  obtain ⟨join, measurable, joins⟩ := exists_join I J n j j'
  refine of_coins (A.prod A') join measurable ((Random.ae_prod small small').mono fun a ha => ?_) fun x hx => ?_
  · rw [pow_add, mul_mul_mul_comm]
    exact (joins a).1.trans (mul_le_mul ha.1 ha.2 (opNorm_nonneg _) (a.1.opNorm_nonneg.trans ha.1))
  · simp only [same x hx, same' x hx, (joins _).2]
    flatten

/-- A tensor power of one tame vector. This works because all legs carry the same secret. -/
theorem power (h : Tame n j Λ μ) (d : ℕ) : Tame n (d * j) (Λ ^ d) (μ.map (tensorPower d)) := by
  obtain ⟨A, small, same⟩ := h
  obtain ⟨g, measurable, powers⟩ := exists_power I n j d
  refine of_coins A g measurable (small.mono fun a ha => (powers a).1.trans ?_) fun x hx => ?_
  · rw [pow_mul', ← mul_pow]; gcongr
  · rw [same x hx, A.map_map]
    simp only [(powers _).2]

/-- Independent tame vectors, side by side. -/
theorem pi {μ : ι → Random (I → ℝ)} (h : ∀ u, Tame n j Λ (μ u)) :
    Tame n j (Fintype.card ι * Λ) ((Random.pi μ).map fun v (i : ι × I) => v i.1 i.2) := by
  choose A small same using h
  refine of_coins (.pi A) stack (measurable_of_entries fun i => measurable_entry (measurable_pi_apply i.1) i.2)
    ((Random.ae_pi small).mono fun a ha => mul_assoc _ Λ _ ▸ opNorm_stack_le ha) fun x hx => ?_
  rw [funext fun u => same u x hx, Random.pi_map A (f := fun _ a => a *ᵥ tensorPower _ x), Random.map_map]
  rfl

/-- Several arrays side by side, each of which lists different products of `d` entries of one tame vector. -/
theorem monomials (h : Tame n j Λ μ) {d : ℕ} {factor : ι → J → Fin d → I}
    (distinct : ∀ u, Function.Injective (factor u)) :
    Tame n (d * j) (Fintype.card ι * Λ ^ d) (μ.map fun v (i : ι × J) => ∏ l, v (factor i.1 i.2 l)) := by
  classical
  have selected := (h.power d).mulVec <| opNorm_stack_le fun u =>
    (opNorm_submatrix_le (1 : Matrix _ _ ℝ) (distinct u) Function.injective_id).trans opNorm_one_le
  rw [mul_one, μ.map_map] at selected
  have entry (v : I → ℝ) (i : ι × J) := congrFun (one_mulVec (tensorPower d v)) (factor i.1 i.2)
  exact congrArg μ.map (funext₂ entry) ▸ selected

/-- A tame vector is at most polynomially longer than its weight. -/
theorem ae_l2Norm_le (h : Tame n j Λ μ) (hn : 0 < n) : ∀ᵐ S ∂μ.toMeasure, l2Norm S ≤ Λ * √n ^ j := by
  obtain ⟨A, small, same⟩ := h
  have axis : Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ⬝ᵥ Pi.single ⟨0, hn⟩ 1 = 1 := by simp
  rw [same _ axis, Random.ae_map]
  exact small.mono fun a ha => (l2Norm_mulVec_le _ _).trans (by rwa [l2Norm_tensorPower_unit _ axis, mul_one])

end Tame

end PlantedClique.Pca
